"""Assemble manuscripts with a verified scope appendix, and check the release hashes."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.evidence import ROOT, OUT, STATUSES, collect, sha, readj, require, writej
from tools import submission

DEST = OUT / "papers"
PUBLISHED = ROOT / "papers"
URL = "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions"


def safe(text):
    conv = {"\\": r"\textbackslash{}", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
            "≥": r"$\ge$", "≤": r"$\le$", "≠": r"$\ne$", "κ": r"$\kappa$",
            "−": r"$-$", "²": r"\textsuperscript{2}"}
    return "".join(conv.get(c, "\\" + c if c in "#%$&_{}" else c) for c in text)


def appendix(data, note):
    item = data["registry"]["papers"][note]
    proof = data["registry"]["claims"]
    lean = [k for k in item["claims"] if proof[k]["kind"] == "lean"]
    space = 38 if note == "dispersion" else 30 if note == "ports" else 10 if len(lean) >= 6 else 29
    body = [r"\Needspace{" + str(space) + r"\baselineskip}", r"\section*{Evidence and scope}", r"\begingroup\small\raggedright"]
    if lean:
        body.append("The following parts have been checked in Lean. Links lead to the "
                    "exact types printed by Lean and the corresponding sources.")
        for k in lean:
            c = proof[k]
            desc = []
            for name in c["formal"]:
                entry = data["audit"][name]
                # Always extract names and scope from the current kernel audit.
                require(entry["statement"], "Missing declaration")
                desc.append(r"\texttt{" + safe(entry["name"].removeprefix("Extensions.")) + "}")
            items = ", ".join(desc)
            if len(desc) > 1:
                items = items.replace(".", r".\allowbreak{}").replace(r"\_", r"\_\allowbreak{}")
            # The dense packing proof has many intermediate definitions.
            # Keep full signatures one click away and name the key targets here.
            if note == "ports" and k not in ("port-packing", "local-bonus", "prescribed"):
                items = ""
            body += [r"\par\href{" + URL + "/blob/main/docs/theorems.md#claim-" + k + r"}{\textbf{" +
                     safe(c["title"]) + r".}} " + (items + ". " if items else "") + safe(c["scope"])]
    else:
        body.append("The arguments in this note are written proofs. No theorem in this "
                    "note has been checked end to end by a proof assistant.")
    for kind in ("partial", "written", "conditional", "conjecture", "refuted"):
        names = [safe(proof[k]["title"]) for k in item["claims"] if proof[k]["kind"] == kind]
        if names:
            body.append(r"\par\textbf{" + safe(STATUSES[kind]) + ".} " + ". ".join(names) + ".")
    if item["checks"]:
        body.append(r"\par\href{" + URL + "/tree/main/diagnostics}{Numerical checks} "
                    "cover the examples indicated in the text. The "
                    r"\href{" + URL + "/blob/main/docs/theorems.md}{registry} "
                    "records dependencies and the scope of each claim.")
    body.append(r"\par\textbf{Contributions.} Willy Nilsson directed the research. "
                "ChatGPT/Codex developed the mathematical arguments, prepared the text and implemented the checks.")
    review = ROOT / "reviews" / (note + ".md")
    if item.get("claude_contribution"):
        require(review.is_file() and item["reviewed_commit"] in review.read_text(encoding="utf-8"),
                "Missing source revision in reading record")
        body.append(r"Claude Fable 5.2 (Anthropic), used as an AI critic and drafting tool, " +
                    safe(item["claude_contribution"]) + r" See the \href{" +
                    URL + "/blob/main/reviews/" + note + ".md}{reading record}.")
    elif review.is_file() and not item.get("astra_contribution"):
        body.append(r"See the \href{" + URL + "/blob/main/reviews/" + note +
                    ".md}{reading record} for Claude feedback and our assessment.")
    if item.get("astra_contribution"):
        require(review.is_file() and item["astra_reviewed_commit"] in review.read_text(encoding="utf-8"),
                "Missing source revision in Astra reading record")
        body.append("GPT-6.3 Astra (OpenAI), used as an AI critic and mathematical collaborator, " +
                    safe(item["astra_contribution"]))
    body += ["This research note makes no claim of peer review or priority.", r"\par\endgroup",
             r"\Needspace{12\baselineskip}"]
    if note == "ports":
        body.append(r"\small")
    return "\n".join(body) + "\n\n"


def source(data, note):
    item = data["registry"]["papers"][note]
    fields = {k.upper(): safe(item[k]) for k in ("title", "area", "short", "subtitle")}
    fields.update(NUM=f"{item['issue']:02d}", URL=URL + "/blob/main/notes/" + note + ".tex")
    tex = (ROOT / "tools/preamble.tex").read_text(encoding="utf-8")
    tex = re.sub("@([A-Z]+)@", lambda m: fields[m[1]], tex)
    paper = (ROOT / "notes" / (note + ".tex")).read_text(encoding="utf-8")
    divider = r"\begin{thebibliography}"
    require(paper.count(divider) == 1 and paper.count(r"\begin{abstract}") == 1 and
            r"\end{document}" not in paper, "Unexpected manuscript structure")
    paper = re.sub(r"(?m)^\\(sub)?section\{", lambda m: r"\Needspace{6\baselineskip}" + "\n" + m[0], paper)
    return tex + paper.replace(divider, appendix(data, note) + divider) + "\\end{document}\n"


def valid_pdf(path):
    body = path.read_bytes()
    require(body.startswith(b"%PDF-") and body.rstrip().endswith(b"%%EOF") and
            len(body) > 12000, f"Invalid PDF {path.name}")


def assemble(data):
    DEST.mkdir(parents=True, exist_ok=True)
    records = {}
    for key in data["registry"]["papers"]:
        assembled = source(data, key)
        doc = DEST / (key + ".tex")
        if not doc.is_file() or doc.read_text(encoding="utf-8") != assembled:
            doc.write_text(assembled, encoding="utf-8", newline="\n")
        item = data["registry"]["papers"][key]
        modules = {data["audit"][thm]["module"].replace(".", "/") + ".lean"
                   for claim in item["claims"]
                   for thm in data["registry"]["claims"][claim].get("formal", [])}
        pending = list(modules)
        while pending:
            path = pending.pop()
            for dep in re.findall(r"^import (Extensions\.[A-Za-z0-9.]+)$",
                                  (ROOT/path).read_text(encoding="utf-8"),re.MULTILINE):
                other = dep.replace(".", "/") + ".lean"
                if other not in modules:
                    modules.add(other)
                    pending.append(other)
        records[key] = {"assembled_tex_sha256": sha(doc), "note_sha256": data["sources"][key],
                        "modules": {path: data["lean"]["inputs"][path] for path in sorted(modules)},
                        "diagnostics": {k: sha(ROOT/"diagnostics"/(k + ".py")) for k in item["checks"]}}
        review = ROOT/"reviews"/(key + ".md")
        if review.is_file():
            records[key]["reading_record_sha256"] = sha(review)
        print(f"Assembled {key} {sha(doc)[:12]}")
    return records


def inspect(records, folder):
    for key in records:
        pdf = folder / (key + ".pdf")
        valid_pdf(pdf)
        if folder == DEST:
            log = pdf.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
            require(pdf.stat().st_mtime_ns >= pdf.with_suffix(".tex").stat().st_mtime_ns,
                    "Stale PDF in build")
            bad = re.findall(r"^.*(?:Missing character:|Overfull \\[hv]box|undefined references|"
                             r"undefined citations|multiply defined|LaTeX Error:|Citation .* undefined|"
                             r"Reference .* undefined).*$", log, re.MULTILINE | re.IGNORECASE)
            require(not bad, f"Typesetting errors in {key}: " + "\n".join(bad[:6]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--publish", action="store_true", help="copy inspected PDFs to papers/")
    mode.add_argument("--check", action="store_true", help="check the tracked PDFs and their inputs")
    mode.add_argument("--inspect", action="store_true", help="inspect fresh PDFs and final compiler logs")
    args = parser.parse_args()
    data = readj(OUT/"evidence.json")
    require(data == collect(), "Evidence is stale")
    records = assemble(data)
    if args.inspect or args.publish:
        inspect(records, DEST)
    if args.publish:
        PUBLISHED.mkdir(exist_ok=True)
        for key in records:
            name = key + ".pdf"
            dest = PUBLISHED/name
            if not dest.is_file() or sha(dest) != sha(DEST/name):
                shutil.copyfile(DEST/name, dest)
    if args.publish or args.check:
        inspect(records, PUBLISHED)
        require({p.stem for p in PUBLISHED.glob("*.pdf")} == set(records), "Unregistered release PDF")
        for key in records:
            records[key]["pdf_sha256"] = sha(PUBLISHED / (key + ".pdf"))
            records[key].update(submission.track(key, data["registry"]["papers"][key],
                                                DEST/(key+".tex"), args.publish))
        code = {k: sha(ROOT/k) for k in ("tools/preamble.tex", "tools/papers.py", "tools/evidence.py",
                                        "research/registry.json", "docs/theorems.md", "research/expected.json",
                                        "research/upstream.json", "research/review-context.json",
                                        "tools/submission.py", "verify.py", "certxiv.json")}
        proofs = hashlib.sha256("\n".join(sorted(k + "=" + v for k,v in data["lean"]["inputs"].items()))
                                .encode()).hexdigest()
        manifest = {"schema": 2, "papers": records, "inputs": code, "lean_inputs_sha256": proofs}
        path = PUBLISHED / "manifest.json"
        if args.publish:
            writej(path, manifest)
        require(readj(path) == manifest, "PDF, source or evidence differs from the release manifest")
        print("Release hashes match.")


if __name__ == "__main__":
    main()
