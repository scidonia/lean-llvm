#!/usr/bin/env bash
# The full-value benchmark on the declared release artifact.
#
#   STAGE2_IR=probes/install/ir/stage2.production.ll \
#     nix develop -c bash probes/json/route/build.sh
#   nix develop -c bash probes/json/route/value-bench.sh
#
# The selection is the capture record's: the object compiled from
# `probes/install/ir/stage2.production.ll` with the middle end disabled.  This
# script refuses to report a row unless the route's `stage2.o`, the record's
# input `sha256` and `object_sha256`, and the executable it is about to run all
# agree -- the last through the `build-manifest.tsv` the route's link step wrote
# beside them.  Every number it prints therefore belongs to one named artifact,
# not to whichever object happened to be in the build directory or whichever
# binary `ROUTE` happened to point at.
#
# Documents: the generator's fixed seed (`0x243F6A8885A308D3`), dense at 64 KiB
# and 1 MiB, strings at 1 MiB, and the corpus's 23-byte `doc-nested` and 4-byte
# `esc-bad`.  Each row is `--value-bench`'s four arms on the same loaded bytes:
# the indexed `valueOf`, the previous list-materialising decode, the scalar
# canonical reference, and the fused event-reader prototype, with the digests
# required to agree (`equal=1`).  The fused arm is a benchmark arm only; it is
# not the route's value path.
#
# Coverage is per arm, not per document.  `--value-coverage` runs the route's
# decision and native call once and then reads the returned buffers with both
# readers before either arm's fallback, reporting each reader's own path
# (`indexed_path`, `fused_path`), their digest agreement and `both_fast`.
# `--value-bench` carries the same fields on every run.  The two 1 MiB rows
# publish a fused speed claim (`fused_fast_claim=1`) only when `both_fast=1`:
# a fused arm that declined would be timed on the reference parser, so its
# median would not be a fused fast-path measurement.
#
# The attribution is shown to be sensitive by a decline control: the same
# document and native call with the fused reader replaced by one that declines.
# The control row must print `indexed_path=fast fused_path=declined
# distinguished=1`; a summary that read only the indexed reader would print
# `fused_path=fast` here.  The coverage section below runs the control on both
# 1 MiB documents and each benchmark row repeats its word.
#
# Every run is `taskset`-pinned.  `BENCH_CPU` selects the CPU (default 2),
# `REPS_BIG` the 1 MiB repetition count (default 5) and `REPS_SMALL` the rest
# (default 5); `CALL_TIMEOUT` bounds each call (default 900 s).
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
reps_big=${REPS_BIG:-5}
reps_small=${REPS_SMALL:-5}
call_timeout=${CALL_TIMEOUT:-900}

die() { printf 'SETUP: %s\n' "$*" >&2; exit 3; }

[ -x "$route" ] || die "absent route '$route'; build it with STAGE2_IR=$input probes/json/route/build.sh"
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
# The executable is the third file, and the only one that runs.  Without this
# check a stale binary or a `ROUTE` override would be timed beside a current
# object and reported under the object's digest.
[ "$binary_sha" = "$manifest_exe" ] ||
  die "'$route' hashes $binary_sha, not the executable this build linked ($manifest_exe)"

work=$(mktemp -d) || die "cannot create a work directory"
trap 'rm -rf "$work"' EXIT

if [ ! -x "$gen" ]; then
  "${CC:-clang}" -O2 "$repo/tests/json-units-bench/gen.c" -o "$gen" ||
    die "cannot build the document generator"
fi

dense64=$work/dense-65536.json
dense1m=$work/dense-1048576.json
strings1m=$work/strings-1048576.json
"$gen" --shape dense --size 65536 --out "$dense64" || die "generator refused the 64 KiB dense document"
"$gen" --shape dense --size 1048576 --out "$dense1m" || die "generator refused the 1 MiB dense document"
"$gen" --shape strings --size 1048576 --out "$strings1m" || die "generator refused the 1 MiB strings document"
nested=$repo/tests/json/corpus/doc-nested.json
bad=$repo/tests/json/corpus/esc-bad.json
[ -f "$nested" ] || die "absent '$nested'"
[ -f "$bad" ] || die "absent '$bad'"

printf 'build manifest: %s (input, object and executable agree)\n' "$manifest"
printf 'release artifact: object %s sha256 %s\n' "$object" "$object_sha"
printf 'release input: %s sha256 %s\n' "$input" "$input_sha"
printf 'route binary: %s sha256 %s\n' "$route" "$binary_sha"
printf 'host: %s; cpu: %s; reps: big=%s small=%s\n' \
  "$(uname -srm)" \
  "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)" \
  "$reps_big" "$reps_small"

# --- the coverage control -------------------------------------------------
# One native call per document, both readers on the same returned buffers
# before either arm's fallback, then the decline control: the same attribution
# with the fused reader replaced by one that declines.  `both_fast=1` says the
# two readers both answered, so both timed arms run their fast path; the
# control's `distinguished=1` (indexed fast, fused declined) is what shows the
# attribution reads the fused arm and not only the indexed one.  These rows are
# untimed and are the coverage the rows below report.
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
  if [ -z "$sum" ] || [ -z "$ctl" ]; then
    printf 'coverage artifact_sha256=%s route_sha256=%s doc=%s malformed-rows\n' \
      "$object_sha" "$binary_sha" "$label" >&2
    return 1
  fi
  case "$sum" in
    *"both_fast=1"*) ;;
    *) printf 'coverage artifact_sha256=%s route_sha256=%s doc=%s both_fast-not-1\n' \
         "$object_sha" "$binary_sha" "$label" >&2
       return 1 ;;
  esac
  case "$ctl" in
    *"distinguished=1"*) ;;
    *) printf 'coverage artifact_sha256=%s route_sha256=%s doc=%s control-not-distinguished\n' \
         "$object_sha" "$binary_sha" "$label" >&2
       return 1 ;;
  esac
  return 0
}

row() { # <path> <label> <reps> <claim: 1 requires both fast paths>
  local path=$1 label=$2 reps=$3 require_both=${4:-0} out status size sumline
  local indexed indexed_min indexed_max indexed_digest
  local fused fused_min fused_max fused_digest
  local listed reference reference_min reference_max
  local equal indexed_path fused_path both_fast claim agree ctl_distinguished
  out=$(taskset -c "$cpu" timeout "$call_timeout" "$route" --value-bench "$path" "$reps" 2>&1)
  status=$?
  if [ "$status" -ne 0 ]; then
    printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s status=%s\n' \
      "$object_sha" "$binary_sha" "$label" "$status" >&2
    printf '%s\n' "$out" >&2
    return 1
  fi
  field() { # <arm> <field>
    printf '%s\n' "$out" | awk -v a=" arm=$1 " -v k="$2=" \
      'index($0, a) {for (i = 1; i <= NF; i++) if (index($i, k) == 1) print substr($i, length(k) + 1)}'
  }
  sfield() { # <field> from the one summary row
    printf '%s\n' "$sumline" | awk -v k="$1=" \
      '{for (i = 1; i <= NF; i++) if (index($i, k) == 1) print substr($i, length(k) + 1)}'
  }
  sumline=$(printf '%s\n' "$out" | grep '^valuebench doc=.* equal=')
  indexed=$(field indexed median_ns)
  indexed_min=$(field indexed min_ns)
  indexed_max=$(field indexed max_ns)
  indexed_digest=$(field indexed digest)
  listed=$(field listed median_ns)
  reference=$(field reference median_ns)
  reference_min=$(field reference min_ns)
  reference_max=$(field reference max_ns)
  fused=$(field fused median_ns)
  fused_min=$(field fused min_ns)
  fused_max=$(field fused max_ns)
  fused_digest=$(field fused digest)
  equal=$(sfield equal)
  size=$(sfield size)
  indexed_path=$(sfield indexed_path)
  fused_path=$(sfield fused_path)
  both_fast=$(sfield both_fast)
  agree=$(sfield reader_agree)
  ctl_distinguished=$(sfield control_distinguished)
  [ -n "$indexed" ] && [ -n "$listed" ] && [ -n "$reference" ] && [ -n "$fused" ] &&
    [ -n "$indexed_path" ] && [ -n "$fused_path" ] && [ -n "$both_fast" ] ||
    { printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s malformed-row\n' \
        "$object_sha" "$binary_sha" "$label" >&2
      printf '%s\n' "$out" >&2; return 1; }
  [ "$equal" = 1 ] ||
    { printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s equal=%s\n' \
        "$object_sha" "$binary_sha" "$label" "$equal" >&2
      printf '%s\n' "$out" >&2; return 1; }
  # A fused speed claim is about the fused fast path.  It is published only
  # when both readers answered, and the 1 MiB rows fail the run otherwise.
  claim=$both_fast
  if [ "$both_fast" = 1 ] && [ "$agree" != 1 ]; then
    printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s both_fast=1 agree=%s\n' \
      "$object_sha" "$binary_sha" "$label" "$agree" >&2
    printf '%s\n' "$out" >&2
    return 1
  fi
  if [ "$require_both" = 1 ] && [ "$both_fast" != 1 ]; then
    printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s both_fast=%s: no fused claim\n' \
      "$object_sha" "$binary_sha" "$label" "$both_fast" >&2
    printf '%s\n' "$out" >&2
    return 1
  fi
  printf 'valuebench artifact_sha256=%s route_sha256=%s doc=%s size=%s reps=%s indexed_path=%s fused_path=%s both_fast=%s fused_fast_claim=%s reader_agree=%s control_distinguished=%s indexed_ns=%s indexed_min_ns=%s indexed_max_ns=%s indexed_digest=%s fused_ns=%s fused_min_ns=%s fused_max_ns=%s fused_digest=%s reference_ns=%s reference_min_ns=%s reference_max_ns=%s listed_ns=%s equal=%s\n' \
    "$object_sha" "$binary_sha" "$label" "${size:--}" "$reps" \
    "${indexed_path:--}" "${fused_path:--}" "${both_fast:--}" "${claim:--}" \
    "${agree:--}" "${ctl_distinguished:--}" \
    "$indexed" "$indexed_min" "$indexed_max" "$indexed_digest" \
    "$fused" "$fused_min" "$fused_max" "$fused_digest" \
    "$reference" "$reference_min" "$reference_max" \
    "$listed" "$equal"
  # The 1 MiB rows carry their per-repetition pairs, so the pairing the medians
  # were taken over is in the record.
  if [ "$require_both" = 1 ]; then
    printf '%s\n' "$out" | grep '^valuebench-pair ' |
      while IFS= read -r line; do
        printf '%s artifact_sha256=%s route_sha256=%s\n' \
          "$line" "$object_sha" "$binary_sha"
      done
  fi
  rows_total=$((rows_total + 1))
  rows_equal=$((rows_equal + 1))
  if [ "$both_fast" = 1 ]; then
    fast_total=$((fast_total + 1))
  else
    split_total=$((split_total + 1))
  fi
}

status=0
rows_total=0
rows_equal=0
fast_total=0
split_total=0

printf '## coverage, per reader (unit: none; one native call, both readers on the\n'
printf 'same returned buffers, and the decline control on the same bytes)\n\n'
coverage "$dense1m" dense-1MiB || status=1
coverage "$strings1m" strings-1MiB || status=1
printf '\nA fused speed claim requires both fast paths to have run: the row field\n'
printf 'fused_fast_claim is 1 exactly when both_fast is 1, and the two 1 MiB rows\n'
printf 'below fail the run when it is not.\n\n'

printf '## the measured rows (unit: ns; medians, then the extremes of the same\n'
printf 'repetitions; the indexed and fused arms are paired and alternated)\n\n'
row "$dense1m" dense-1MiB "$reps_big" 1 || status=1
row "$strings1m" strings-1MiB "$reps_big" 1 || status=1
row "$dense64" dense-64KiB "$reps_small" || status=1
row "$nested" doc-nested "$reps_small" || status=1
row "$bad" esc-bad "$reps_small" || status=1
printf 'coverage docs=%s both_fast=%s not_both_fast=%s\n' \
  "$rows_total" "$fast_total" "$split_total"
printf 'agreement rows=%s equal=%s artifact_sha256=%s route_sha256=%s\n' \
  "$rows_total" "$rows_equal" "$object_sha" "$binary_sha"
exit "$status"
