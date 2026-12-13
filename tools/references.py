"""Verify the journal's bibliographic matches and the release files independently.

No sign-in, publishing endpoint, key, PDF upload or acceptance of terms.
Pass --send-public only for material already made public by the author.
"""
from __future__ import annotations

import argparse
import hashlib
import http.client
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.evidence import ROOT, OUT, readj, require, sha, writej
from tools.submission import PAPERS, URL, references


def release(name):
    require(re.fullmatch(r"[a-z0-9-]+",name), "Invalid paper id")
    record = readj(PAPERS/"manifest.json")["papers"][name]
    for suffix,key in [("tex","assembled_tex"),("pdf","pdf"),("bib","bibliography"),("json","metadata")]:
        require(sha(PAPERS/(name+"."+suffix))==record[key+"_sha256"],"Release mismatch")
    data = readj(PAPERS/(name+".json"))
    require(data["source_repo_url"]==URL,"Unexpected repository")
    tex = (PAPERS/(name+".tex")).read_text(encoding="utf-8")
    bib = (PAPERS/(name+".bib")).read_text(encoding="utf-8")
    require(references(tex,bib)==record["references"],"Unexpected reference list")
    return {"manuscript_text":tex,"bibtex_text":bib,"share":False,
            **{k:data[k] for k in ("title","abstract","source_repo_url","requested_tcb")}}


def lookup(payload):
    data = json.dumps(payload,ensure_ascii=False).encode("utf-8")
    require(set(payload)=={"title","abstract","source_repo_url","manuscript_text","bibtex_text",
                          "share","requested_tcb"} and payload["share"] is False,
            "The reference checker accepts only public text and a private result")
    require(len(data)<500000 and not any(s in data for s in (b"sk-ant-",b"ghp_",b"PRIVATE KEY")),
            "Inspect the input before sending it")
    conn = http.client.HTTPSConnection("certxiv.org",timeout=75)
    try:
        conn.request("POST","/api/v1/audit",body=data,headers={
            "Content-Type":"application/json","Accept":"application/json",
            "User-Agent":"OpenResearch-bibliography/1.0 (+https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions)"})
        resp = conn.getresponse()
        require(resp.status==200,"Reference checker HTTP "+str(resp.status))
        raw = resp.read(5000001)
        require(len(raw)<=5000000,"Oversized response")
        return json.loads(raw)
    finally:
        conn.close()


def ids(bib):
    out = {}
    for entry in re.split(r"(?m)^@",bib)[1:]:
        key = entry.split(",",1)[0].split("{",1)[1]
        fields = dict(re.findall(r"(?m)^  (doi|eprint) = \{([^}]+)\}",entry))
        require(key not in out,"Duplicate citation")
        out[key]=fields
    return out


def evaluate(bib, result):
    expected = ids(bib)
    rows = result.get("citations",[])
    require(len(rows)==len(expected) and {r["cite_key"] for r in rows}==expected.keys(),
            "Returned and submitted references differ")
    hits, unknown, manual, errors = [],[],[],[]
    if result.get("passed") is not True or result.get("unparsed_lines")!=[]:
        errors.append("screen")
    for row in rows:
        key = row["cite_key"]
        given = expected[key]
        if row.get("status")=="unresolved":
            (unknown if given else manual).append(key)
        elif row.get("status")!="verified":
            errors.append(key)
        elif not given:
            # Fuzzy searches have attached unrelated papers to software and lab notes.
            # Any inferred identifier for a URL-only record needs manual checking.
            errors.append(key+" (inferred match)")
        # A DOI hit may omit the separate pre-2007 arXiv identifier.
        # Require the DOI in that case and reject any conflicting identifier.
        elif (("doi" in given and (row.get("doi") or "").lower()!=given["doi"].lower())
              or ("eprint" in given and ("doi" not in given or row.get("arxiv_id"))
                  and (row.get("arxiv_id") or "").lower()!=given["eprint"].lower())):
            errors.append(key+" (identifier changed)")
        elif not row.get("resolved_title") or float(row.get("similarity") or 0)<.85:
            errors.append(key+" (compare titles)")
        else:
            hits.append(key)
    return {"matched":hits,"unresolved_identifiers":unknown,"unindexed_sources":manual,
            "needs_attention":errors,"lookup_failures":result["citation_summary"]["lookup_failed"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper",default="all")
    parser.add_argument("--send-public",action="store_true",help="run the free reference check on published text")
    args = parser.parse_args()
    papers = readj(PAPERS/"manifest.json")["papers"]
    chosen = list(papers) if args.paper=="all" else [args.paper]
    require(all(n in papers for n in chosen),"Select a registered work")
    jobs = [(n,release(n)) for n in chosen]
    errors = 0
    for name,payload in jobs:
        print(name,len(ids(payload["bibtex_text"])),"entries",flush=True)
        if not args.send_public:
            continue
        result = lookup(payload)
        audit = evaluate(payload["bibtex_text"],result)
        digest = hashlib.sha256(json.dumps(payload,sort_keys=True,ensure_ascii=False).encode()).hexdigest()
        folder = OUT/"references"
        folder.mkdir(parents=True,exist_ok=True)
        writej(folder/(name+".json"),dict(request_sha256=digest,assessment=audit,
            checks=[{k:r.get(k) for k in ("cite_key","raw_title","resolved_title","doi",
                     "arxiv_id","status","resolver","similarity")} for r in result["citations"]]))
        print(json.dumps(audit,ensure_ascii=True),flush=True)
        errors += bool(audit["needs_attention"] or audit["unresolved_identifiers"] or audit["lookup_failures"])
    if errors:
        raise SystemExit("Inspect the affected source matches in build/references before submission.")
    if not args.send_public:
        print("Local check only. No manuscript was sent.")


if __name__=="__main__":
    main()
