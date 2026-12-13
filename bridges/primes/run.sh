#!/usr/bin/env bash
# Run from the repository root in a fresh Linux checkout. Both upstream
# source trees must already be checked out under build/ at the pins below.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export PATH="$HOME/.elan/bin:$PATH"
echo "Local sources $(git rev-parse HEAD)"
test "$(git -C build/grh-lean rev-parse HEAD)" = "72fead102f663d5c7a407964a13dc0cf9d977207"
test "$(git -C build/schoenfeld-rh-lean rev-parse HEAD)" = "0e52d7b1a83fb548f6395546828a923a2e3d9627"
git -C build/grh-lean diff --exit-code HEAD
git -C build/schoenfeld-rh-lean diff --exit-code HEAD
df -h .
free -h
mkdir -p build/linked/Extensions
cp bridges/primes/lean-toolchain.in build/linked/lean-toolchain
cp bridges/primes/lakefile.toml.in build/linked/lakefile.toml
cp bridges/primes/{CertifiedAlphabet.lean,Check.lean} build/linked/
cp Extensions/Alphabets.lean Extensions/Arrays.lean Extensions/RefinedAlphabet.lean build/linked/Extensions/
cd build/linked
cmp lean-toolchain ../grh-lean/grh-compact/lean-toolchain
cmp lean-toolchain ../schoenfeld-rh-lean/lean-toolchain
if [[ ! -x "$HOME/.elan/bin/lake" ]]; then
  installer="$(mktemp -d)"
  curl -fsSL --retry 3 'https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz' -o "$installer/elan.tar.gz"
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $installer/elan.tar.gz" | sha256sum --check
  tar xzf "$installer/elan.tar.gz" -C "$installer"
  "$installer/elan-init" -y --default-toolchain none
fi
lean --version
lake update
python3 - <<'PY'
import json
from pathlib import Path
def pins(folder):
    data = json.loads((Path(folder)/"lake-manifest.json").read_text())
    return {p["name"]:(p["url"],p["rev"]) for p in data["packages"] if p["type"]=="git"}
targets = pins(".")
if not (targets == pins("../grh-lean/grh-compact") == pins("../schoenfeld-rh-lean")):
    raise SystemExit("Package revisions differ from upstream")
if targets["mathlib"][1] != "56a005855ea17e0b0958f73ec801ae140b0a1679":
    raise SystemExit("Unexpected Mathlib revision")
print("Checked",len(targets),"Git dependencies")
PY
lake exe cache get
df -h .
# Catch release incompatibilities before starting the large proof.
lake build Portable
# Both projects supply source code. No upstream local proof objects
# are copied. Only the common Mathlib package cache was restored.
time lake build CertifiedAlphabet
df -h .
lake env lean -DwarningAsError=true Check.lean 2>&1 | tee axiom-audit.log
test "$(grep -c '^Checked ' axiom-audit.log)" -eq 8
lake env leanchecker -v CertifiedAlphabet Extensions.Alphabets Extensions.Arrays Extensions.RefinedAlphabet
echo 'Application replay passed' | tee -a axiom-audit.log
