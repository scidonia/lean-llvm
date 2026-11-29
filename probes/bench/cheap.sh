#!/usr/bin/env bash
# Build and run the cheap-write packed-tape comparison, probes/bench/PackedTapeCheap.lean.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
backup=$(mktemp)
cp lakefile.toml "$backup"
trap 'cp "$backup" lakefile.toml; rm -f "$backup"' EXIT
if ! grep -q 'leanllvm-json-packed-cheap' lakefile.toml; then
  cat >> lakefile.toml <<'STANZA'

# The cheap-write packed comparison; probes/bench/PackedTapeCheap.lean.
[[lean_exe]]
name = "leanllvm-json-packed-cheap"
srcDir = "probes/bench"
root = "PackedTapeCheap"
STANZA
fi
nix develop -c env CC=leanc lake build leanllvm-json-packed-cheap >&2
exe=.lake/build/bin/leanllvm-json-packed-cheap
echo "artifact_sha256=$(sha256sum "$exe" | cut -d' ' -f1) artifact_bytes=$(stat -c %s "$exe")"
"$exe" "$@"
