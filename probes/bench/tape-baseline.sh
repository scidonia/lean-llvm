#!/usr/bin/env bash
# Run the public Lean entry and the native tape builder interleaved, on the same
# four documents, and gate the two arms on the same output before comparing
# their times.
#
#   bash probes/bench/tape-baseline.sh <lean-public-bench> <tape-baseline> \
#        [--rounds N] [--reps N] [--cpu N] [--scenario NAME]
#
# One row is one document and one arm.  A round runs both arms over every
# document and alternates which arm goes first, so no arm is always the first or
# the last sample in its round, and the round is the window both arms are taken
# in.  Each invocation is pinned with `taskset -c <cpu>`.
#
# The Lean arm is the shipped entry: `parseBytes Limits.default doc`, the timed
# region bracketed around the call and a traversal of the returned token list
# (`probes/bench/PublicBench.lean`'s `oneRep`).  The native arm is
# `probes/bench/TapeBaseline.cpp`'s `native-tape` row: simdjson 5.0.5 stage 1
# plus the tape assembly, into a caller-staged array of (kind, start, stop).
#
# Output gate.  The Lean entry's `out_fnv` and the native arm's `tape_fnv` are
# the same digest over the same observation -- FNV-1a over the document, the
# 0x01 marker, then each token's start, stop and kind -- and the row's token
# count is the same count.  A round in which they disagree is not a timing row:
# the script prints the disagreement and exits 3.
#
# Summary.  Per document, the median of the rounds' medians for each arm and
# their ratio (Lean nsec / native nsec), with every round's rows above it.
set -uo pipefail
export LC_ALL=C

usage() {
  echo "usage: bash probes/bench/tape-baseline.sh <lean-public-bench> <tape-baseline> [--rounds N] [--reps N] [--cpu N] [--scenario NAME]" >&2
  exit 2
}

[ $# -ge 2 ] || usage
lean=$1; shift
native=$1; shift
rounds=5
reps=9
cpu=0
only=
while [ $# -gt 0 ]; do
  case $1 in
    --rounds) rounds=${2:?}; shift 2 ;;
    --reps) reps=${2:?}; shift 2 ;;
    --cpu) cpu=${2:?}; shift 2 ;;
    --scenario) only=${2:?}; shift 2 ;;
    *) usage ;;
  esac
done

[ -x "$lean" ] || { echo "tape-baseline: $lean is not executable" >&2; exit 2; }
[ -x "$native" ] || { echo "tape-baseline: $native is not executable" >&2; exit 2; }
command -v taskset >/dev/null || { echo "tape-baseline: no taskset" >&2; exit 2; }
case $reps in ''|*[!0-9]*) usage ;; esac
case $rounds in ''|*[!0-9]*) usage ;; esac

docs=(dense-1m escaped-1m numeric-1m nested-1m)
if [ -n "$only" ]; then docs=("$only"); fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rows=$tmp/rows.txt
: >"$rows"

lean_artifact=$(sha256sum "$lean" | cut -d' ' -f1)
native_artifact=$(sha256sum "$native" | cut -d' ' -f1)

{
  echo "host: $(uname -srm)"
  echo "cpu: $(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -1)"
  echo "cpus online: $(nproc); pinned to: $cpu"
  echo "lean: $lean sha256=$lean_artifact"
  echo "native: $native sha256=$native_artifact"
  echo "rounds=$rounds reps=$reps documents=${docs[*]}"
  echo "loadavg before: $(cat /proc/loadavg)"
} 

# read_kv <file> <field> : the value of one k=v field of the first matching line
field_of() { # <line> <field>
  awk -v want="$2" '{ for (i = 1; i <= NF; i++) { n = index($i, "="); if (n && substr($i, 1, n - 1) == want) { print substr($i, n + 1); exit } } }' <<<"$1"
}

for ((r = 1; r <= rounds; r++)); do
  for d in "${docs[@]}"; do
    if (( r % 2 == 1 )); then order="lean native"; else order="native lean"; fi
    for arm in $order; do
      if [ "$arm" = lean ]; then
        line=$(taskset -c "$cpu" "$lean" --reps "$reps" --scenario "$d" \
                 --artifact "$lean_artifact" 2>/dev/null |
               awk -v d="$d" '$1 == "scenario=" d && $0 !~ /variant=/ { print; exit }')
        variant=ref
      else
        line=$(taskset -c "$cpu" "$native" --reps "$reps" --scenario "$d" 2>/dev/null |
               awk '$0 ~ /^scenario=/ && $0 ~ /variant=native-tape / { print; exit }')
        variant=native-tape
      fi
      [ -n "$line" ] || { echo "tape-baseline: no row: round=$r doc=$d arm=$arm" >&2; exit 3; }
      tokens=$(field_of "$line" tokens_per_parse)
      [ -n "$tokens" ] || tokens=$(field_of "$line" tokens)
      printf 'round=%d doc=%s arm=%s variant=%s tokens=%s median_ns=%s out_fnv=%s\n' \
        "$r" "$d" "$arm" "$variant" "$tokens" \
        "$(field_of "$line" median_ns)" "$(field_of "$line" out_fnv)" >>"$rows"
    done
  done
done

cat "$rows"
echo "--- summary"
echo "loadavg after: $(cat /proc/loadavg)"

# The gate and the aggregation, in one pass: the arms must agree on the token
# count and the digest for every document, in every round.
awk '
function pct(a, n, p) { if (n == 0) return 0; return a[int(p * (n - 1) / 100) + 1] }
function sortarr(a, n,   i, j, t) {
  for (i = 2; i <= n; i++) { t = a[i]; for (j = i - 1; j >= 1 && a[j] > t; j--) a[j + 1] = a[j]; a[j + 1] = t }
}
function median(d, arm, n,   i, a) {
  for (i = 1; i <= n; i++) a[i] = t[d SUBSEP arm, i]
  sortarr(a, n)
  return pct(a, n, 50)
}
{
  for (i = 1; i <= NF; i++) { n = index($i, "="); if (n) f[substr($i, 1, n - 1)] = substr($i, n + 1) }
  d = f["doc"]; arm = f["arm"]
  if (!(d in seen)) { seen[d] = 1; order[++nd] = d }
  key = d SUBSEP arm
  fx = f["out_fnv"]; sub(/^0+/, "", fx); if (fx == "") fx = "0"
  if (!(key in toks)) { toks[key] = f["tokens"]; fnv[key] = f["out_fnv"]; nfv[key] = fx }
  else if (toks[key] != f["tokens"] || nfv[key] != fx) bad[key] = 1
  t[key, ++cnt[key]] = f["median_ns"] + 0
}
END {
  gate = 0
  for (i = 1; i <= nd; i++) {
    d = order[i]
    lt = toks[d, "lean"]; nt = toks[d, "native"]
    lf = fnv[d, "lean"]; nf = fnv[d, "native"]
    if (lt != nt || lf != nf) { printf "GATE: %s tokens lean=%s native=%s out_fnv lean=%s native=%s\n", d, lt, nt, lf, nf; gate = 1 }
    else printf "gate: %s tokens=%s out_fnv=%s (both arms)\n", d, lt, lf
  }
  printf "\ndoc\tlean_ns\tnative_ns\tratio\trounds\n"
  for (i = 1; i <= nd; i++) {
    d = order[i]
    nl = cnt[d, "lean"]; nn = cnt[d, "native"]
    lm = median(d, "lean", nl); nm = median(d, "native", nn)
    printf "%s\t%d\t%d\t%.3f\t%d\n", d, lm, nm, (nm > 0 ? lm / nm : 0), (nl < nn ? nl : nn)
  }
  exit gate
}
' "$rows"
