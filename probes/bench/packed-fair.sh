#!/usr/bin/env bash
# Build and run the equal-observation packed-tape comparison:
# probes/bench/PackedTapeFair.lean.
#
#   bash probes/bench/packed-fair.sh
#
# Run from the repository root through the flake:
#
#   nix develop -c env CC=leanc bash probes/bench/packed-fair.sh
#
# Both arms live in one binary and alternate within a rep, so the ratio is a
# paired measurement on one host.  The instrument is not part of the library or
# of any default target; the stanzas below are appended to a scratch copy of the
# lakefile and the checkout's own file is restored on exit.
set -euo pipefail

repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"

backup=$(mktemp)
cp lakefile.toml "$backup"
trap 'cp "$backup" lakefile.toml; rm -f "$backup"' EXIT

if ! grep -q 'name = "leanllvm-json-packed-fair"' lakefile.toml; then
  cat >> lakefile.toml <<'EOF'

# The equal-observation comparison; probes/bench/PackedTapeFair.lean.
[[lean_exe]]
name = "leanllvm-json-packed-fair"
srcDir = "probes/bench"
root = "PackedTapeFair"
EOF
fi

nix develop -c env CC=leanc lake build leanllvm-json-packed-fair >&2

exe=.lake/build/bin/leanllvm-json-packed-fair
artifact=$(sha256sum "$exe" | cut -d' ' -f1)
echo "host=$(hostname) artifact_path=$exe artifact_bytes=$(stat -c %s "$exe") artifact_sha256=$artifact"
echo "cpu=$(grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //')"
echo "lean=$(nix develop -c lean --version 2>/dev/null | head -1)"
"$exe" "$@"
