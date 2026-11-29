#!/usr/bin/env bash
# Run the public Lean entry and the native tape builder interleaved, on the same
# four documents, and gate the two arms on the same output before comparing
# their times.
#
#   bash probes/bench/tape-baseline.sh <lean-public-profile> <tape-baseline> \
#        [--rounds N] [--reps N] [--cpu N] [--scenario NAME]
#
# One row is one document and one arm.  A round runs both arms over every
# document and alternates which arm goes first, so no arm is always the first or
# the last sample in its round, and the round is the window both arms are taken
# in.  Each invocation is pinned with `taskset -c <cpu>`.
#
# The Lean arm is the shipped entry's corrected instrument:
# `parseBytes Limits.default doc` with its `ref` row
# (`probes/bench/PublicProfile.lean`'s `oneRef`).  The timed region brackets the
# call and a `tokens.length` force, and the digest parse runs after the timed
# loop, so no earlier tape is live across a repetition.  The native arm is
# `probes/bench/TapeBaseline.cpp`'s `native-tape` row: simdjson 5.0.5 stage 1
# plus the tape assembly, into a caller-staged array of (kind, start, stop).
#
# Output gate.  The Lean entry's `out_fnv` and the native arm's `tape_fnv` are
# the same digest over the same observation -- FNV-1a over the document, the
# 0x01 marker, then each token's start, stop and kind -- and the row's token
# count is the same count.  The gate is evaluated per round: each round's two
# arms must agree, and each arm must repeat the digest and count it produced in
# the first round.  A round that fails either check is not a timing row: the
# script prints `GATE:` for it and exits 3 after the summary.  The negative
# control is `probes/bench/tape-baseline-negative-control.sh`.
#
# Summary.  Per document, the median of the rounds' medians for each arm and
# their ratio (Lean nsec / native nsec), with every round's rows above it.
set -uo pipefail
export LC_ALL=C

usage() {
  echo "usage: bash probes/bench/tape-baseline.sh <lean-public-profile> <tape-baseline> [--rounds N] [--reps N] [--cpu N] [--scenario NAME]" >&2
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
               awk -v d="$d" '$1 == "scenario=" d && $0 ~ / variant=ref / { print; exit }')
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

# The gate and the aggregation, in one pass.  Every round is checked on its own:
# the two arms must agree on the token count and the digest, and each arm must
# repeat the pair it printed in round 1.  A disagreement in any round sets the
# exit status, so no later-round mismatch can be recorded and ignored.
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
BEGIN { gate = 0; split("lean native", arms, " ") }
{
  for (i = 1; i <= NF; i++) { n = index($i, "="); if (n) f[substr($i, 1, n - 1)] = substr($i, n + 1) }
  d = f["doc"]; arm = f["arm"]; r = f["round"] + 0
  if (!(d in seen)) { seen[d] = 1; order[++nd] = d }
  if (r > maxround) maxround = r
  rk = d SUBSEP r SUBSEP arm
  if (rk in toks) {
    printf "GATE: %s round %d arm %s printed two rows\n", d, r, arm
    gate = 1
  }
  toks[rk] = f["tokens"]; fnv[rk] = f["out_fnv"]
  t[d SUBSEP arm, ++cnt[d SUBSEP arm]] = f["median_ns"] + 0
}
END {
  for (i = 1; i <= nd; i++) {
    d = order[i]
    for (a = 1; a <= 2; a++) {
      arm = arms[a]
      for (r = 2; r <= maxround; r++) {
        first = d SUBSEP 1 SUBSEP arm; cur = d SUBSEP r SUBSEP arm
        if (!(cur in toks)) {
          printf "GATE: %s round %d arm %s has no row\n", d, r, arm
          gate = 1
        } else if (toks[cur] != toks[first] || fnv[cur] != fnv[first]) {
          printf "GATE: %s round %d arm %s differs from round 1: tokens %s vs %s, out_fnv %s vs %s\n", \
            d, r, arm, toks[cur], toks[first], fnv[cur], fnv[first]
          gate = 1
        }
      }
    }
    for (r = 1; r <= maxround; r++) {
      lk = d SUBSEP r SUBSEP "lean"; nk = d SUBSEP r SUBSEP "native"
      if (!(lk in toks) || !(nk in toks)) {
        printf "GATE: %s round %d missing an arm (lean=%s native=%s)\n", d, r, \
          (lk in toks) ? toks[lk] : "absent", (nk in toks) ? toks[nk] : "absent"
        gate = 1
      } else if (toks[lk] != toks[nk] || fnv[lk] != fnv[nk]) {
        printf "GATE: %s round %d tokens lean=%s native=%s out_fnv lean=%s native=%s\n", \
          d, r, toks[lk], toks[nk], fnv[lk], fnv[nk]
        gate = 1
      } else {
        printf "gate: %s round %d tokens=%s out_fnv=%s (both arms)\n", d, r, toks[lk], fnv[lk]
      }
    }
  }
  printf "\ndoc\tlean_ns\tnative_ns\tratio\trounds\n"
  for (i = 1; i <= nd; i++) {
    d = order[i]
    nl = cnt[d, "lean"]; nn = cnt[d, "native"]
    lm = median(d, "lean", nl); nm = median(d, "native", nn)
    printf "%s\t%d\t%d\t%.3f\t%d\n", d, lm, nm, (nm > 0 ? lm / nm : 0), (nl < nn ? nl : nn)
  }
  exit (gate ? 3 : 0)
}
' "$rows"
