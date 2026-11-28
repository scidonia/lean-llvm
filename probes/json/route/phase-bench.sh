#!/usr/bin/env bash
# The value arm's phases on the declared release artifact.
#
#   STAGE2_IR=probes/install/ir/stage2.production.ll TIMING=1 \
#     nix develop -c bash probes/json/route/build.sh
#   nix develop -c bash probes/json/route/phase-bench.sh
#
# `--phases` splits one value-arm repetition into admission, staging, the
# adapter's copy-in and copy-out, the native call, the returned header and
# payload cuts, and the reader, for both readers on the same returned buffers.
# The document is loaded once, outside every interval; the arms alternate order
# by repetition and their digests must agree.
#
# The artifact binding is the same one `value-bench.sh` applies: the route's
# `stage2.o`, the capture record's input and object digests, and the executable
# the link step wrote into `build-manifest.tsv` must all agree before anything
# is timed.
#
# BENCH_CPU selects the CPU (default 2), REPS the repetitions per document
# (default 21), and CALL_TIMEOUT bounds each call (default 900 s).
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
build=${BUILD_DIR:-"$here/build"}
route=${ROUTE:-"$build/leanllvm-json-route"}
object=$build/stage2.o
manifest=$build/build-manifest.tsv
record=$repo/probes/install/ir/stage2.production.tsv
input=$repo/probes/install/ir/stage2.production.ll
gen=$build/gen
cpu=${BENCH_CPU:-2}
reps=${REPS:-21}
call_timeout=${CALL_TIMEOUT:-900}

die() { printf 'SETUP: %s\n' "$*" >&2; exit 3; }

[ -x "$route" ] || die "absent route '$route'; build it with STAGE2_IR=$input TIMING=1 probes/json/route/build.sh"
[ -f "$object" ] || die "absent '$object'; the route was not built against the release artifact"
[ -f "$manifest" ] ||
  die "absent '$manifest'; the link step's record of what it built is missing (rebuild the route)"
[ -f "$record" ] || die "absent '$record'"
[ -f "$input" ] || die "absent '$input'"
command -v taskset >/dev/null 2>&1 || die "no taskset on PATH; run this under nix develop"

recorded_input=$(awk -F'\t' '$1=="sha256"{print $2}' "$record")
recorded_object=$(awk -F'\t' '$1=="object_sha256"{print $2}' "$record")
[ -n "$recorded_input" ] && [ -n "$recorded_object" ] ||
  die "'$record' does not name both hashes"

manifest_input=$(awk -F'\t' '$1=="input_ir"{print $3; exit}' "$manifest")
manifest_object=$(awk -F'\t' '$1=="object"{print $3; exit}' "$manifest")
manifest_exe=$(awk -F'\t' '$1=="executable"{print $3; exit}' "$manifest")
[ -n "$manifest_input" ] ||
  die "'$manifest' names no input IR; the build did not compile the release artifact (rebuild with STAGE2_IR=$input)"
[ -n "$manifest_object" ] && [ -n "$manifest_exe" ] ||
  die "'$manifest' does not name both its object and its executable"

input_sha=$(sha256sum "$input" | awk '{print $1}')
object_sha=$(sha256sum "$object" | awk '{print $1}')
binary_sha=$(sha256sum "$route" | awk '{print $1}')
[ "$manifest_input" = "$recorded_input" ] ||
  die "the build's input IR hashes $manifest_input, the record names $recorded_input"
[ "$input_sha" = "$recorded_input" ] ||
  die "'$input' hashes $input_sha, the record names $recorded_input"
[ "$manifest_object" = "$recorded_object" ] ||
  die "the build's object hashes $manifest_object, not the recorded release object $recorded_object"
[ "$object_sha" = "$recorded_object" ] ||
  die "'$object' hashes $object_sha, not the recorded release object $recorded_object"
[ "$binary_sha" = "$manifest_exe" ] ||
  die "'$route' hashes $binary_sha, not the executable this build linked ($manifest_exe)"

work=$(mktemp -d) || die "cannot create a work directory"
trap 'rm -rf "$work"' EXIT

if [ ! -x "$gen" ]; then
  "${CC:-clang}" -O2 "$repo/tests/json-units-bench/gen.c" -o "$gen" ||
    die "cannot build the document generator"
fi

dense1m=$work/dense-1048576.json
strings1m=$work/strings-1048576.json
"$gen" --shape dense --size 1048576 --out "$dense1m" || die "generator refused the 1 MiB dense document"
"$gen" --shape strings --size 1048576 --out "$strings1m" || die "generator refused the 1 MiB strings document"

printf 'build manifest: %s (input, object and executable agree)\n' "$manifest"
printf 'release artifact: object %s sha256 %s\n' "$object" "$object_sha"
printf 'release input: %s sha256 %s\n' "$input" "$input_sha"
printf 'route binary: %s sha256 %s\n' "$route" "$binary_sha"
printf 'host: %s; cpu: %s; reps: %s\n' \
  "$(uname -srm)" \
  "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)" \
  "$reps"
printf 'doc dense-1MiB size=%s sha256=%s\n' \
  "$(stat -c %s "$dense1m")" "$(sha256sum "$dense1m" | awk '{print $1}')"
printf 'doc strings-1MiB size=%s sha256=%s\n' \
  "$(stat -c %s "$strings1m")" "$(sha256sum "$strings1m" | awk '{print $1}')"

# The coverage gate: both readers must answer on the fast path before a phase
# row is a fast-path row, and the decline control must distinguish them.
coverage() { # <path> <label>
  local path=$1 label=$2 out status sum ctl
  out=$(taskset -c "$cpu" timeout "$call_timeout" "$route" --value-coverage "$path" 2>&1)
  status=$?
  if [ "$status" -ne 0 ]; then
    printf 'coverage artifact_sha256=%s route_sha256=%s doc=%s status=%s\n' \
      "$object_sha" "$binary_sha" "$label" "$status" >&2
    printf '%s\n' "$out" >&2
    return 1
  fi
  printf '%s\n' "$out"
  sum=$(printf '%s\n' "$out" | grep '^valuecoverage doc=.* both_fast=')
  ctl=$(printf '%s\n' "$out" | grep '^valuecoverage-control doc=.* distinguished=')
  [ -n "$sum" ] && [ -n "$ctl" ] || return 1
  case "$sum" in *"both_fast=1"*) ;; *) return 1 ;; esac
  case "$ctl" in *"distinguished=1"*) ;; *) return 1 ;; esac
  return 0
}

phases() { # <path> <label>
  local path=$1 label=$2 out status
  out=$(taskset -c "$cpu" timeout "$call_timeout" "$route" --phases "$path" "$reps" 2>&1)
  status=$?
  if [ "$status" -ne 0 ]; then
    printf 'phases artifact_sha256=%s route_sha256=%s doc=%s status=%s\n' \
      "$object_sha" "$binary_sha" "$label" "$status" >&2
    printf '%s\n' "$out" >&2
    return 1
  fi
  printf '%s\n' "$out" | sed "s/^/phase-doc=$label /"
  printf '%s\n' "$out" | grep '^phase-summary ' |
    while IFS= read -r line; do
      printf '%s artifact_sha256=%s route_sha256=%s\n' "$line" "$object_sha" "$binary_sha"
    done
  printf '%s\n' "$out" | grep '^phase-check ' |
    while IFS= read -r line; do
      printf '%s artifact_sha256=%s route_sha256=%s\n' "$line" "$object_sha" "$binary_sha"
    done
}

status=0
printf '## coverage, per reader (unit: none)\n\n'
coverage "$dense1m" dense-1MiB || status=1
coverage "$strings1m" strings-1MiB || status=1
printf '\n## the phase rows (unit: ns; per repetition and per arm)\n\n'
phases "$dense1m" dense-1MiB || status=1
phases "$strings1m" strings-1MiB || status=1
exit "$status"
