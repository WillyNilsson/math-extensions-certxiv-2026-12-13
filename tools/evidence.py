"""Build the claim index from compiled Lean statements and fresh replay logs.

This tool validates evidence produced in the same checkout. A saved log is
not an independently trusted proof. CI always runs Lean before this step.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build"
DOC = ROOT / "docs/theorems.md"
ALLOWED = frozenset({"Quot.sound", "Classical.choice", "propext"})
STATUSES = {"lean": "Lean checked", "partial": "Partially formalized",
            "written": "Written proof", "conditional": "Conditional",
            "conjecture": "Conjecture", "refuted": "Refuted"}
SHORT_ID = re.compile(r"[a-z][a-z0-9-]{0,40}")
SHA = re.compile(r"[0-9a-f]{40}")


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unique(rows):
    out = {}
    for k, v in rows:
        require(k not in out, f"Duplicate key {k}")
        out[k] = v
    return out


def readj(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def writej(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                    encoding="utf-8", newline="\n")


def modules():
    return {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in (ROOT/"Extensions").rglob("*.lean")}


def stamp():
    paths = [ROOT / s for s in ("Extensions.lean", "lean-toolchain", "lakefile.toml",
                                 "lake-manifest.json", "tools/Audit.lean")]
    paths.extend((ROOT/"Extensions").rglob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in sorted(paths)}


def pins():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+", toolchain), "Use a specific Lean release")
    manifest = readj(ROOT/"lake-manifest.json")
    lake = tomllib.loads((ROOT/"lakefile.toml").read_text(encoding="utf-8"))
    packages = manifest["packages"]
    require(packages and all(p["type"] == "git" and SHA.fullmatch(p["rev"]) for p in packages),
            "Every package in the lockfile needs a full Git revision")
    revisions = unique((p["name"], p["rev"]) for p in packages)
    require("mathlib" in revisions and all(p["rev"] == revisions[p["name"]] for p in lake["require"]),
            "Direct dependencies differ from the lockfile")
    require(lake["name"] == manifest["name"] == "Extensions" and
            lake["defaultTargets"] == ["Extensions"], "The default replay must target the full library")
    require(lake["leanOptions"]["warningAsError"] and not lake["leanOptions"]["autoImplicit"],
            "Strict Lean options must remain enabled")
    return toolchain, revisions


def prepare():
    toolchain, _ = pins()
    OUT.mkdir(exist_ok=True)
    for name in ("audit.log", "kernel.log", "evidence.json"):
        (OUT/name).write_text("", encoding="utf-8")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version " + toolchain.split(":v")[1] + "," in version, "Active Lean version disagrees with pin")
    writej(OUT/"lean-input.json", {"inputs": stamp(), "version": version})


def parse_audit(audit, kernel, expected_modules):
    lines = [line.strip() for line in kernel.splitlines() if line.strip()]
    require(len(lines) >= 2 and lines[-1] == "Fresh replay passed" and
            "replaying Extensions with --fresh" in lines, "No successful fresh replay")
    result, totals = {}, []
    for line in audit.splitlines():
        if line.startswith("TOTAL "):
            totals.append(int(line[6:]))
            continue
        if not line.strip():
            continue
        require(line.startswith("AUDIT ") and not totals, "Unexpected output from Lean audit")
        item = json.loads(line[6:], object_pairs_hook=unique)
        require(set(item) == {"module","statement","name","axioms"}, "Unknown audit shape")
        name, ax = item["name"], item["axioms"]
        require(isinstance(ax, list) and set(ax) <= ALLOWED, f"Unapproved axiom for {name}")
        require(name.startswith("Extensions.") and name not in result, f"Duplicate or foreign theorem {name}")
        require(item["statement"].strip() and item["module"] in expected_modules, f"Wrong source for {name}")
        result[name] = item
    require(result and totals == [len(result)], "Audit total mismatch")
    require({x["module"] for x in result.values()} == expected_modules, "Unimported or unaudited proof module")
    return result


def validated_audit():
    checked = readj(OUT/"lean-input.json")
    require(checked["inputs"] == stamp(), "Lean inputs changed since preparation")
    rows = parse_audit((OUT/"audit.log").read_text(encoding="utf-8-sig"),
                       (OUT/"kernel.log").read_text(encoding="utf-8-sig"), modules())
    return checked, rows


def validate(book, audit, notes, checks):
    require(set(book) == {"schema", "claims", "papers"} and book["schema"] == 1, "Unknown schema")
    claims, papers = book["claims"], book["papers"]
    require(papers and claims and set(papers) == set(notes), "Registry and manuscripts differ")
    require(all(SHORT_ID.fullmatch(k) for k in (*claims, *papers)), "Unsafe id")
    mapped = []
    visited = set()

    def walk(k, stack):
        require(k in claims and k not in stack, f"Missing or cyclic dependency near {k}")
        if k in visited:
            return
        obj = claims[k]
        kind = obj["kind"]
        require(kind in STATUSES and obj["title"].strip() and obj["scope"].strip(), f"Missing scope for {k}")
        formal = obj.get("formal", [])
        require((kind == "lean") == bool(formal), f"Only checked declarations have formal status ({k})")
        mapped.extend(formal)
        uses = obj.get("uses", [])
        require(len(uses) == len(set(uses)), "Duplicate dependency")
        for dep in uses:
            walk(dep, stack | {k})
        if kind == "partial":
            require(any(claims[d]["kind"] == "lean" for d in uses), f"No formal component for {k}")
        if kind in ("lean", "written", "partial"):
            require(all(claims[d]["kind"] not in ("conjecture", "conditional", "refuted")
                        for d in uses), f"Unsupported dependency for {k}")
        if kind == "lean":
            require(not uses, "Lean declarations are taken from the kernel directly")
        visited.add(k)

    for k in claims:
        walk(k, set())
    require(len(mapped) == len(set(mapped)) and set(mapped) == set(audit),
            f"Missing, duplicate or unregistered declaration: {set(mapped) ^ set(audit)}")
    used_checks, issues, covered = set(), set(), set()
    for note, p in papers.items():
        require(p["issue"] > 0 and p["issue"] not in issues, "Invalid issue number")
        issues.add(p["issue"])
        require(all(p[key].strip() for key in ("title", "area", "short", "subtitle")), "Missing paper metadata")
        for source, revision in (("claude_contribution","reviewed_commit"),
                                 ("astra_contribution","astra_reviewed_commit")):
            if source in p or revision in p:
                require(SHA.fullmatch(p.get(revision,"")) and
                        24 <= len(p.get(source,"")) <= 410, "Check the specific AI contribution")
        keys = p["claims"]
        require(keys and set(keys) <= claims.keys() and len(set(keys)) == len(keys), f"Invalid claims for {note}")
        require(set(p["checks"]) <= set(checks), "Unrecognized numerical evidence")
        used_checks.update(p["checks"])
        covered.update(keys)
    require(used_checks == set(checks), "Unlisted diagnostics")
    require(all(k in covered or c["kind"] == "lean" for k,c in claims.items()), "Orphaned research claim")


def verify_linked(suite, item):
    """Tie an archived replay transcript to the exact sources that were run."""
    require(SHORT_ID.fullmatch(suite) and SHORT_ID.fullmatch(item["workflow"]), "Invalid bridge")
    require(SHA.fullmatch(item["commit"]) and type(item["run"]) is int and
            type(item["job"]) is int and type(item["artifact_id"]) is int,
            "Invalid source run metadata")
    require(re.fullmatch("[0-9a-f]{64}",item["artifact_sha256"]), "Invalid artifact digest")
    content = item["audit"]
    require(hashlib.sha256(content.encode()).hexdigest() == item["body_sha256"],
            "Archived transcript digest mismatch")
    lines = content.strip().splitlines()
    require(lines[-1] == "Application replay passed", "No successful application replay")
    recorded = [s for s in lines if s.startswith("Checked ")]
    expected = ["Checked " + k + " via #[propext, Classical.choice, Quot.sound]" for k in item["checks"]]
    require(expected and expected == recorded, "Upstream axiom list mismatch")
    inputs = item["inputs"]
    paths = {p.relative_to(ROOT).as_posix() for p in (ROOT/"bridges"/suite).glob("*")
             if p.is_file() and p.name != "README.md"}
    paths.add(".github/workflows/" + item["workflow"] + ".yml")
    paths.update(k for k in inputs if re.fullmatch(r"Extensions/[A-Za-z0-9]+\.lean",k))
    require(paths == inputs.keys() and
            any(k.startswith("Extensions/") for k in paths), "Incomplete source inventory")
    return all((ROOT/k).is_file() and sha(ROOT/k)==v for k,v in inputs.items())


def collect():
    book = readj(ROOT/"research/registry.json")
    checked, audit = validated_audit()
    actual, expected = OUT/"numbers.json", ROOT/"research/expected.json"
    require(sha(actual) == sha(expected), "Rebuild diagnostics first")
    files = sorted((ROOT/"notes").glob("*.tex"))
    validate(book, audit, [p.stem for p in files], readj(expected))
    toolchain, packages = pins()
    rev = subprocess.check_output(["git","rev-parse","HEAD"], cwd=ROOT, text=True).strip()
    require(SHA.fullmatch(rev), "Invalid revision")
    linked = readj(ROOT/"research/upstream.json")
    for key, evidence in linked.items():
        evidence["same_sources"] = verify_linked(key, evidence)
    return {"base_commit": rev, "toolchain": toolchain, "revisions": packages, "linked": linked,
            "lean": checked, "audit": audit, "registry": book, "diagnostics_sha256": sha(actual),
            "sources": {p.stem: sha(p) for p in files}}

def index(data):
    claims = data["registry"]["claims"]
    papers = data["registry"]["papers"]
    md = ["# Theorem registry", "", "Generated by [evidence.py](../tools/evidence.py) after a strict build, "
          "compiled dependency audit and fresh Lean replay. The full formal scope is the types printed below. "
          "Written arguments, diagnostic runs and model reports cannot confer proof status.", "",
          f'**{len(data["audit"])} exported Lean theorems** · {data["toolchain"]} · '
          f'[Mathlib {data["revisions"]["mathlib"][:10]}](https://github.com/leanprover-community/mathlib4/tree/{data["revisions"]["mathlib"]})',
          "", "The [workflow](../.github/workflows/verify.yml) publishes the input hashes, statements and logs with each build. "
          "To audit a revision, use its own logs or rebuild locally.", "",
          "| Research question or statement | Evidence |", "|:--|:--|"]
    for k, c in claims.items():
        md.append(f'| [{c["title"]}](#claim-{k}) | {STATUSES[c["kind"]]} |')
    md += ["", "## Separate upstream checks", "",
           "Each source build compiled the pinned imported proofs, inspected the axioms of the listed results "
           "and replayed the application modules against their compiled imports. These are additional runs, "
           "outside the portable theorem count. The [archived records](../research/upstream.json) include "
           "the artifact and log hashes. Regular CI checks the records and compares their source hashes "
           "with the current files. Only a new upstream run repeats the upstream build."]
    repo = "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions"
    for suite, item in data["linked"].items():
        state = "Verified on matching sources" if item["same_sources"] else "Historical result, inputs changed"
        link = f'{repo}/actions/runs/{item["run"]}/job/{item["job"]}'
        md += ["", "### " + item["title"], "",
               f'**{state}** · {item["lean"]} · [Run {item["run"]}]({link}) · '
               f'[Source at {item["commit"][:10]}]({repo}/tree/{item["commit"]}/bridges/{suite})',
               "", "```text", item["audit"].strip(), "```"]
    for k, c in claims.items():
        md += ["", f'<a id="claim-{k}"></a>', "", "## " + c["title"], "",
               f'**{STATUSES[c["kind"]]}**', "", c["scope"]]
        notes = [f'[{p["short"]}](../notes/{n}.tex)' for n, p in papers.items() if k in p["claims"]]
        if notes:
            md += ["", " · ".join(notes)]
        if c.get("uses"):
            md += ["", "Uses " + ", ".join(f'[{claims[j]["title"]}](#claim-{j})' for j in c["uses"]) + "."]
        for name in c.get("formal", []):
            item = data["audit"][name]
            file = item["module"].replace(".", "/") + ".lean"
            deps = ", ".join(item["axioms"]) or "none"
            md += ["", f"[`{name}`](../{file})", "", f"Axioms used — {deps}", "",
                   "```lean", item["statement"], "```"]
    return "\n".join(md) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare", action="store_true", help="invalidate old build evidence before replay")
    mode.add_argument("--update", action="store_true", help="refresh the tracked theorem index")
    args = parser.parse_args()
    if args.prepare:
        prepare()
        return
    data = collect()
    doc = index(data)
    if args.update:
        DOC.write_text(doc, encoding="utf-8", newline="\n")
    require(DOC.read_text(encoding="utf-8") == doc, "Theorem registry is stale")
    writej(OUT/"evidence.json", data)
    print(f'Checked {len(data["audit"])} Lean declarations, {len(data["registry"]["claims"])} claims '
          f'and {len(data["sources"])} manuscripts.')


if __name__ == "__main__":
    main()
