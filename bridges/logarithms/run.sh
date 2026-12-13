#!/usr/bin/env bash
# Independent Linux source build. Only public, fingerprinted proof sources.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export PATH="$HOME/.elan/bin:$PATH"
echo "Local sources $(git rev-parse HEAD)"
df -h .
free -h
mkdir -p build/logarithms/Extensions
cp bridges/logarithms/lean-toolchain.in build/logarithms/lean-toolchain
cp bridges/logarithms/lakefile.toml.in build/logarithms/lakefile.toml
cp bridges/logarithms/{CertifiedEntropy.lean,Input.lean,Check.lean,revisions.json} build/logarithms/
cp Extensions/Entropy.lean Extensions/Valuations.lean Extensions/OptimalZ.lean \
   Extensions/Certificate.lean Extensions/Dispersion.lean Extensions/Laws.lean Extensions/Binary.lean \
   build/logarithms/Extensions/
python3 bridges/logarithms/sources.py
cd build/logarithms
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
pins = {p["name"]:p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]}
if pins != json.loads(Path("revisions.json").read_text()):
    raise SystemExit("Package revisions differ from upstream")
print("Checked",len(pins),"Git revisions")
PY
mapfile -t roots < <(cat mathlib-imports.txt; awk '/^import Mathlib\./ {print $2}' Extensions/*.lean Input.lean)
lake exe cache get "${roots[@]}"
df -h .
lake build Input
time lake build CertifiedEntropy
df -h .
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Check.olean Check.lean 2>&1 | tee axiom-audit.log
test "$(grep -c '^Checked ' axiom-audit.log)" -eq 14
lake env leanchecker -v Check CertifiedEntropy Input Extensions.Entropy Extensions.Valuations \
  Extensions.OptimalZ Extensions.Certificate Extensions.Dispersion Extensions.Laws Extensions.Binary
echo 'Application replay passed' | tee -a axiom-audit.log
