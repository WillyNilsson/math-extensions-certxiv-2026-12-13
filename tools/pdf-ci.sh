#!/usr/bin/env bash
# Build the audited source with a checksum-pinned Linux Tectonic binary.
set -euo pipefail
tmp="$(mktemp -d)"
url='https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%400.17.0/tectonic-0.17.0-x86_64-unknown-linux-musl.tar.gz'
curl -fsSL --retry 3 "$url" -o "$tmp/tectonic.tar.gz"
echo "8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7  $tmp/tectonic.tar.gz" | sha256sum --check
tar -xzf "$tmp/tectonic.tar.gz" -C "$tmp" tectonic
export SOURCE_DATE_EPOCH=1797120000
for f in build/papers/*.tex; do
  "$tmp/tectonic" --untrusted --keep-logs "$f"
done
python3 tools/papers.py --inspect
sha256sum build/papers/*.pdf > build/rebuilt-pdf.sha256
