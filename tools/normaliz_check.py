"""Independent, optional Hilbert-basis check with Normaliz 3.11.1.

Use --exe /path/to/normaliz. Standard verification needs only Python.
This file constructs inequalities from all labelings, and expected
trees from Prüfer words. It does not import the paper's enumeration.
"""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import tempfile

EDGES = list(combinations(range(6),2))
ALPHABET = range(6)


def ensure(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def equations(refined):
    rows = {tuple(int(i==j) for i in range(16)) for j in range(16)}
    for labels in product(range(3),repeat=6):
        groups = len(set(labels))
        if groups>=2 and len(set(labels[:3]))==groups:
            rows.add(tuple(int(labels[u]!=labels[v]) for u,v in EDGES)+(1-groups,))
    ensure(len(rows)==67,"partition generation")
    if refined:
        for sigma in permutations(range(3,6)):
            costs = tuple(1+int(v<3 or (u<3 and sigma[u]==v)) for u,v in EDGES)
            rows.add(costs+(-4,))
        ensure(len(rows)==73,"matching generation")
    return sorted(rows,reverse=True)


def expected(refined):
    rays = {tuple(int(i==j) for i in range(16)) for j in range(15)}
    for m in range(4):
        for helpers in combinations(range(3,6),m):
            vertices = (0,1,2)+helpers
            for code in product(vertices,repeat=len(vertices)-2):
                if not set(helpers)<=set(code):
                    continue
                remaining = set(vertices)
                used = set()
                for j,v in enumerate(code):
                    leaf = min(remaining-set(code[j:]))
                    used.add(tuple(sorted((v,leaf))))
                    remaining.remove(leaf)
                used.add(tuple(sorted(remaining)))
                rays.add(tuple(int(e in used) for e in EDGES)+(1,))
    ensure(len(rays)==219,"Prüfer count")
    if not refined:
        for sigma in permutations(range(3,6)):
            x = tuple(0 if v<3 else 1 if u>=3 else 2*int(v!=sigma[u]) for u,v in EDGES)
            rays.add(x+(4,))
    return rays


def compare(exe, directory, refined):
    rows = equations(refined)
    name = "classical" if refined else "partition"
    stem = Path(directory)/name
    data = f"amb_space 16\ninequalities {len(rows)}\n"
    data += "".join(" ".join(map(str,row))+"\n" for row in rows)
    stem.with_suffix(".in").write_text(data,encoding="ascii")
    subprocess.run([exe,"-d","-x=3","-B","--gen",name],check=True,
                   cwd=directory,timeout=600)
    words = stem.with_suffix(".gen").read_text(encoding="ascii").split()
    count, dim = map(int,words[:2])
    ensure(dim==16 and len(words)==2+count*dim,"basis dimensions")
    actual = {tuple(map(int,words[j:j+dim])) for j in range(2,len(words),dim)}
    ensure(len(actual)==count and actual==expected(refined),"Hilbert basis mismatch")
    print(name,len(rows),"rows",count,"Hilbert basis elements, full set matched",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe",required=True,type=Path)
    exe = parser.parse_args().exe.resolve(strict=True)
    subprocess.run([exe,"--version"],check=True,timeout=15)
    with tempfile.TemporaryDirectory() as d:
        for refined in (False,True):
            compare(exe,d,refined)


if __name__=="__main__":
    main()
