"""Small, anonymous metadata search. Provider output is untrusted data."""
import argparse
import datetime as dt
import html
import http.client
import json
from pathlib import Path
import re
import time
from urllib.parse import urlencode, quote, urlsplit
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build/literature"
UA = "MathExtensions/1.0 (+https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions)"
SITES = ("arxiv", "openalex", "crossref")
MAX_BYTES = 2_000_000
DOI = re.compile(r"10\.\d{4,9}/[a-z0-9._;()/:+-]{1,180}")
ARXIV = re.compile(r"\d{4}\.\d{4,5}(?:v[0-9]+)?")
ATOM = "{http://www.w3.org/2005/Atom}"
AR = "{http://arxiv.org/schemas/atom}"


def queries():
    values = json.loads((ROOT/"research/queries.json").read_text(encoding="utf-8"))
    ids = set()
    if not isinstance(values, list) or not 1 <= len(values) <= 16:
        raise ValueError("Provide up to sixteen public queries")
    for row in values:
        name, term = row["id"], row["query"]
        if not re.fullmatch(r"[a-z][a-z0-9-]{0,30}", name) or name in ids:
            raise ValueError("Invalid topic")
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9 -]{2,65}", term):
            raise ValueError("Use simple public search terms")
        ids.add(name)
    return values


def request(site, query, since):
    if site == "arxiv":
        return "export.arxiv.org", "/api/query?" + urlencode({
            "search_query": f'all:"{query}"', "sortBy":"submittedDate",
            "sortOrder":"descending", "start":0, "max_results":12})
    if site == "openalex":
        return "api.openalex.org", "/works?" + urlencode({
            "search": f'"{query}"', "filter": "from_publication_date:" + since,
            "select":"id,title,doi,publication_date", "per_page":12,
            "sort":"relevance_score:desc"})
    if site == "crossref":
        return "api.crossref.org", "/works?" + urlencode({
            "query.title":query, "filter":"from-pub-date:" + since, "rows":12,
            "select":"title,DOI,published"})
    raise ValueError("Unexpected provider")


def fetch(site, query, since):
    host, path = request(site, query, since)
    c = http.client.HTTPSConnection(host, timeout=32)
    try:
        c.request("GET", path, headers={"User-Agent":UA,
                  "Accept":"application/atom+xml" if site == "arxiv" else "application/json"})
        r = c.getresponse()
        if r.status != 200:
            raise RuntimeError(f"HTTP {r.status}")
        body = r.read(MAX_BYTES + 1)
        if len(body) > MAX_BYTES:
            raise ValueError("Response too long")
        return body
    finally:
        c.close()


def clean(text):
    text = re.sub("<[^>]*>", "", html.unescape(text or ""))
    return " ".join("".join(c if c.isprintable() else " " for c in text).split())[:300]


def normalize_doi(doi):
    value = re.sub(r"^https?://(?:dx\.)?doi.org/", "", (doi or "").strip().lower())
    return value if DOI.fullmatch(value) else ""


def key_title(title):
    return "".join(c for c in title.casefold() if c.isalnum())


def parse(site, raw):
    if site == "arxiv":
        if re.search(rb"<!DOCTYPE|<!ENTITY", raw, re.I):
            raise ValueError("Unexpected XML declarations")
        feed = ET.fromstring(raw)
        if feed.tag != ATOM+"feed":
            raise ValueError("Invalid Atom feed")
        for entry in feed.findall(ATOM+"entry"):
            ident = urlsplit(entry.findtext(ATOM+"id", "")).path.removeprefix("/abs/")
            if ident == "api/errors" or entry.findtext(ATOM+"title") == "Error":
                raise ValueError("arXiv API error")
            if not ARXIV.fullmatch(ident):
                continue
            root = ident.split("v")[0]
            yield (entry.findtext(ATOM+"title"), entry.findtext(ATOM+"published","")[:10],
                   entry.findtext(AR+"doi", "") or "10.48550/arxiv."+root,
                   "https://arxiv.org/abs/"+root)
    elif site == "openalex":
        for paper in json.loads(raw)["results"]:
            uid = (paper.get("id") or "").rsplit("/", 1)[-1]
            link = "https://openalex.org/"+uid if re.fullmatch(r"W[0-9]+",uid) else ""
            yield paper.get("title"), paper.get("publication_date"), paper.get("doi"), link
    elif site == "crossref":
        for paper in json.loads(raw)["message"]["items"]:
            parts = paper.get("published",{}).get("date-parts",[[]])[0]
            date = "-".join(str(int(v)).zfill(2) for v in (parts + [1,1])[:3]) if parts else ""
            yield (paper.get("title") or [""])[0], date, paper.get("DOI"), ""
    else:
        raise ValueError("Unexpected provider")


def entries(site, query, since, raw):
    for title, date, doi, link in parse(site, raw):
        title = clean(title)
        if not title or not date or not re.fullmatch(r"\d\d\d\d-\d\d-\d\d",date) or date < since:
            continue
        if "GHZ" in query and re.search(r"\d\s*(?:[a-z-]+\s*)?GHz\b", title):
            continue
        if site == "crossref" and not all(s.casefold() in title.casefold() for s in query.split()):
            continue
        doi = normalize_doi(doi)
        if doi.startswith("10.48550/arxiv.") and ARXIV.fullmatch(doi[15:]):
            link = "https://arxiv.org/abs/" + doi[15:]
        if doi and not link.startswith("https://arxiv.org/"):
            link = "https://doi.org/" + quote(doi, safe="/.")
        if link:
            yield dict(title=title, date=date, doi=doi, url=link)


def merge(records):
    # A title may correspond to both an arXiv record and its journal DOI.
    # Preserve all source links and dates rather than picking a publication date.
    groups = []
    for row in records:
        title = key_title(row["title"])
        ids = {("title",title), ("url",row["url"])}
        if row["doi"]:
            ids.add(("doi",row["doi"]))
        hits = [g for g in groups if g[0] & ids]
        rows = [row]
        for group in hits:
            groups.remove(group)
            ids |= group[0]
            rows += group[1]
        groups.append((ids, rows))
    out = []
    for _, rows in groups:
        out.append({"title":min((r["title"] for r in rows),key=lambda t:(len(t),t)),
                    "dates":sorted(set(r["date"] for r in rows)),
                    "urls":sorted(set(r["url"] for r in rows)),
                    "providers":sorted(set(r["site"] for r in rows)),
                    "topics":sorted(set(r["topic"] for r in rows))})
    return sorted(out, key=lambda x:(x["dates"][-1],x["title"]), reverse=True)

def escape(s):
    # Escape Markdown, inline HTML, table cells and mentions.
    return re.sub(r"([\\\[\]#!|*_\x60~$(){}])", r"\\\1",
                  html.escape(s, quote=False)).replace("@", "&#64;")


def markdown(doc):
    output = ["# Reading candidates", "",
              f'Fetched {doc["as_of"]} UTC. Search horizon starts {doc["since"]}.',
              "These are unreviewed metadata matches. A listed date can refer to online or future print publication. "
              "Matches do not establish priority, correctness, or absence of earlier work.", "",
              "| Query | arXiv | OpenAlex | Crossref |", "|:--|--:|--:|--:|"]
    for row in doc["searches"]:
        output.append("| " + " | ".join([row["query"]] + [str(row[s]) for s in SITES]) + " |")
    for q in doc["searches"]:
        output.extend(["", "## "+q["query"], ""])
        for row in doc["candidates"]:
            if q["id"] in row["topics"]:
                links = " · ".join(f"[{urlsplit(url).hostname}]({url})" for url in row["urls"])
                output += ["* " + escape(row["title"]) + " (" + ", ".join(row["dates"]) + ") "
                           + links + " — " + ", ".join(row["providers"])]
    return "\n".join(output)+"\n"


def collect(terms, since, get=fetch):
    rows, records, blocked = [], [], set()
    for q in terms:
        row = dict(q)
        for site in SITES:
            if site in blocked:
                row[site] = "skipped"
                continue
            try:
                raw = get(site, q["query"], since)
                hits = list(entries(site, q["query"], since, raw))
                records += [dict(r, topic=q["id"], site=site) for r in hits]
                row[site] = len(hits)
            except Exception as e:
                # Do not print server text or continue hitting a failed provider.
                row[site] = str(e) if type(e) is RuntimeError and re.fullmatch(r"HTTP \d{3}",str(e)) else type(e).__name__
                blocked.add(site)
            print(row["id"], site, row[site], flush=True)
            if get is fetch:
                time.sleep(3.2 if site == "arxiv" else 1.1)
        rows.append(row)
    return {"as_of":dt.datetime.now(dt.timezone.utc).date().isoformat(),
            "since":since, "searches": rows, "unavailable":sorted(blocked),
            "candidates":merge(records)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--topic", default="all")
    parser.add_argument("--days", type=int, default=540)
    opt = parser.parse_args()
    terms = [q for q in queries() if opt.topic in ("all",q["id"])]
    if not terms or not 1 <= opt.days <= 3650:
        raise SystemExit("Select a configured topic and a 1 to 3650 day window.")
    OUT.mkdir(exist_ok=True, parents=True)
    date = dt.datetime.now(dt.timezone.utc).date() - dt.timedelta(days=opt.days)
    doc = collect(terms, date.isoformat())
    (OUT/"reading.json").write_text(json.dumps(doc, ensure_ascii=False, indent=2)+"\n", encoding="utf-8", newline="\n")
    (OUT/"reading.md").write_text(markdown(doc), encoding="utf-8", newline="\n")
    if doc["unavailable"]:
        print("::warning::Incomplete coverage. Providers unavailable: " + ", ".join(doc["unavailable"]))
    if len(doc["unavailable"]) == len(SITES):
        raise SystemExit("All providers unavailable")
    print("Candidate groups:", len(doc["candidates"]))


if __name__ == "__main__":
    main()
