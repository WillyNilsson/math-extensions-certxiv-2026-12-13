#!/usr/bin/env bash
# Run in a clean checkout. Use mathlib's pinned object cache, never a project .olean.
set -euo pipefail
mkdir -p build
if [[ ! -x "$HOME/.elan/bin/lake" ]]; then
  installer="$(mktemp -d)"
  curl -fsSL --retry 3 'https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz' -o "$installer/elan.tar.gz"
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $installer/elan.tar.gz" | sha256sum --check
  tar xzf "$installer/elan.tar.gz" -C "$installer"
  "$installer/elan-init" -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
lean --version | tee build/toolchain.txt
python3 tools/evidence.py --prepare
git rev-parse HEAD >> build/toolchain.txt
mapfile -t roots < <(awk '/^import Mathlib\./ {print $2}' Extensions/*.lean | sort -u)
(("${#roots[@]}" > 0))
lake exe cache get "${roots[@]}"
git diff --exit-code -- lake-manifest.json lakefile.toml lean-toolchain
lake build 2>&1 | tee build/compile.log
lake env leanchecker 2>&1 | tee build/default-check.log
lake env lean -DwarningAsError=true tools/Audit.lean | tee build/audit.log
lake env leanchecker --fresh -v Extensions 2>&1 | tee build/kernel.log
echo 'Fresh replay passed' >> build/kernel.log
