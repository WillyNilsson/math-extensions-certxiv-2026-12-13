"""Materialize only the upstream proof's Lean imports, using one Git batch.

No challenge file is included. Each path is read at the pinned commit.
The content fingerprint covers every selected path and original byte.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
UPSTREAM = "https://github.com/openai/math.git"
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
DIGEST = "a57e27226e875a004c73532a09a5eac904aa236a557f53d2f78a1c7ba765900e"
ENTRY = "OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods"
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.«»]+)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--existing", type=Path, help="check an existing object cache, without a network request")
    args = parser.parse_args()
    base = LAB / "build" / "logarithms"
    repo = args.existing or LAB / "build" / "objects.git"
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

    def git(*args, body=None):
        return subprocess.check_output(["git","-C", str(repo),*args],input=body,env=env)

    names = (HERE / "modules.txt").read_text(encoding="utf-8").splitlines()
    require(len(names)==857 and names==sorted(set(names)) and ENTRY in names, "Invalid source lock")
    require(all(re.fullmatch(r"OAI\.NumberTheory\.Transcendence(?:\.[A-Za-z0-9_]+)+", n)
                for n in names), "Unexpected module name")
    paths = {m:"lean/"+m.replace(".", "/")+".lean" for m in names}
    if not args.existing:
        repo.mkdir(exist_ok=False)
        git("init","--bare","--quiet")
        git("remote","add","origin",UPSTREAM)
        git("config","remote.origin.promisor","true")
        git("config","remote.origin.partialclonefilter","blob:none")
        git("fetch","--quiet","--depth=1","--filter=blob:none","--no-tags","origin",REV)
        require(git("rev-parse","FETCH_HEAD").strip().decode()==REV, "Upstream commit mismatch")

    listing = git("ls-tree","-r","-z",REV,"lean/OAI/NumberTheory/Transcendence")
    tree = {}
    for item in listing.split(b"\0"):
        if not item:
            continue
        meta, name = item.split(b"\t",1)
        if meta.startswith(b"100644 blob "):
            tree[name.decode()] = meta.split()[2]
    object_list = b"".join(tree[paths[m]]+b"\n" for m in names)
    if not args.existing:
        git("-c","fetch.negotiationAlgorithm=noop","fetch","--quiet","--no-tags",
            "--no-write-fetch-head","--no-recurse-submodules","--no-auto-maintenance",
            "--filter=blob:none","origin","--stdin",body=object_list)
    chunk = git("cat-file","--batch",body=object_list)
    contents, refs, mathlib = {}, {}, set()
    offset = 0
    digest = hashlib.sha256()
    for module in names:
        stop = chunk.index(b"\n",offset)
        header = chunk[offset:stop].split()
        require(header[:2] == [tree[paths[module]], b"blob"], "Missing Git object for "+module)
        end = stop+1+int(header[2])
        data = chunk[stop+1:end]
        offset = end+1
        contents[module] = data
        digest.update((module+" "+hashlib.sha256(data).hexdigest()+"\n").encode())
        imports = IMPORT.findall(data.decode())
        require(all(s.split(".")[0] in ("OAI","Mathlib","Lean") for s in imports),
                "Unexpected external import in "+module)
        refs[module] = {m for m in imports if m.startswith("OAI.")}
        mathlib.update(m for m in imports if m.startswith("Mathlib."))
    require(digest.hexdigest()==DIGEST, "Proof fingerprint mismatch")
    closure, todo = set(), {ENTRY}
    while todo:
        closure.update(todo)
        todo = set().union(*(refs[m] for m in todo)) - closure
    require(closure==set(names), "Source inventory differs from import closure")
    print("Source revision",REV,"modules",len(closure),"fingerprint",DIGEST)
    if args.existing:
        return
    for module, data in contents.items():
        dest = base / paths[module].removeprefix("lean/")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)
    (base/"mathlib-imports.txt").write_text("\n".join(sorted(mathlib))+"\n",encoding="utf-8")
    (base/"source-fingerprint.txt").write_text(REV+"\n"+DIGEST+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
