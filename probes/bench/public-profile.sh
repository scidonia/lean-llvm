#!/usr/bin/env bash
# Run the public entry's phase profile over its generated corpora.
#
#   bash probes/bench/public-profile.sh <leanllvm-json-public-profile> [reps]
#   bash probes/bench/public-profile.sh <exe> --scenario dense-1m --reps 5
#
# The artifact's digest and byte size are computed here, once, and passed to
# every row, so a row's `artifact_sha256` names the exact linked binary that
# produced it.  `ref`, `tape` and `tape-acc` rows also carry `out_fnv`; they
# must agree before their times are compared.  Exit status is the instrument's.
set -euo pipefail

exe=${1:?usage: public-profile.sh <leanllvm-json-public-profile> [reps] [--scenario NAME]}
[ -x "$exe" ] || { echo "public-profile: $exe is not executable" >&2; exit 2; }
shift

artifact=$(sha256sum "$exe" | cut -d' ' -f1)
bytes=$(stat -c %s "$exe")
echo "artifact_path=$exe artifact_bytes=$bytes artifact_sha256=$artifact"

exec "$exe" --artifact "$artifact" "$@"
