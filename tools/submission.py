"""Produce author-readable submission materials. This module has no network client."""
from __future__ import annotations

import re
from tools.evidence import ROOT, require, readj, writej, sha

URL = "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions"
PAPERS = ROOT/"papers"


def references(tex, bib):
    """Match every reference key and source URL, including nonindexed software."""
    articles = re.split(r"\\bibitem\{([^}]+)\}", tex.split(r"\begin{thebibliography}")[-1])[1:]
    pairs = list(zip(articles[::2], articles[1::2]))
    blocks = re.split(r"(?m)^@[a-z]+\{([A-Za-z0-9_-]+),\s*$", bib)
    require(not blocks[0].strip(), "Unexpected BibTeX preamble")
    actual = list(zip(blocks[1::2],blocks[2::2]))
    keys = [k for k,_ in pairs]
    require(keys and keys==[k for k,_ in actual] and len(keys)==len(set(keys)),
            "BibTeX keys must match the paper in order, without duplicates")
    cited = {k.strip() for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", tex)
             for k in group.split(",")}
    require(cited==set(keys), "In-text citations and references disagree: "+str(cited^set(keys)))
    for (key,paragraph),(_,entry) in zip(pairs,actual):
        urls = re.findall(r"\\href\{(https://[^}]+)\}",paragraph)
        require(urls and "url = {"+urls[0].replace(r"\#","#")+"}" in entry,
                "Unmatched link for "+key)
        require("author = {" in entry and "title = {" in entry and entry.strip().endswith("}"),
                "Malformed entry for "+key)
        url = urls[0]
        if url.startswith("https://arxiv.org/abs/"):
            require("eprint = {"+url.split("/abs/")[-1]+"}" in entry,
                    "Unmatched preprint identifier for "+key)
        if url.startswith("https://doi.org/"):
            require("doi = {"+url.removeprefix("https://doi.org/")+"}" in entry,
                    "Unmatched DOI for "+key)
    return keys


def metadata(item, tex):
    opt = item["submission"]
    require(set(opt)=={"primary_category","requested_tcb","plain_summary","keywords"},
            "Unexpected journal metadata")
    require(opt["requested_tcb"] in ("TCB-0","TCB-2") and
            50<=len(opt["plain_summary"])<=1200, "Invalid evidence request or summary")
    abstract = " ".join(tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].split())
    require(100<len(abstract)<3200 and r"\cite" not in abstract, "Check the abstract")
    models = ["ChatGPT","Codex"]
    credit = ""
    if item.get("claude_contribution"):
        models.append("Claude Fable 5.2")
        credit = " Claude Fable 5.2 " + item["claude_contribution"]
    if item.get("astra_contribution"):
        models.append("GPT-6.3 Astra")
        credit += " GPT-6.3 Astra " + item["astra_contribution"]
    models.append("Lean 4.33.1")
    role = ("Willy Nilsson initiated the project, set the research direction and coordinated the work. "
            "ChatGPT/Codex developed the mathematical arguments, wrote the paper and code, and ran "
            "the checks." + credit +
            " The named contributions are AI assistance. No independent human proof audit is claimed.")
    return dict(authors=["Willy Nilsson"],title=item["title"],abstract=abstract,
                submitter_track="independent_or_student",source_repo_url=URL,
                license_url="https://creativecommons.org/licenses/by/4.0/",
                prior_venue_note="Research manuscript and reproducibility materials posted on GitHub in the linked repository.",
                ai_provenance={"models":models,
                               "human_role":role},**opt)


def track(key, item, source, publish):
    """Only update current release files, never make any author declaration."""
    path = PAPERS/(key+".json")
    bib = PAPERS/(key+".bib")
    full = PAPERS/(key+".tex")
    tex = source.read_text(encoding="utf-8")
    keys = references(tex,bib.read_text(encoding="utf-8"))
    data = metadata(item,tex)
    if publish:
        if not full.exists() or sha(full)!=sha(source):
            full.write_bytes(source.read_bytes())
        if not path.exists() or readj(path)!=data:
            writej(path,data)
    require(sha(full)==sha(source) and readj(path)==data, "Stale public manuscript or metadata")
    require((PAPERS/(key+".pdf")).stat().st_size<25_000_000, "PDF over journal size limit")
    return dict(metadata_sha256=sha(path),bibliography_sha256=sha(bib),references=keys)
