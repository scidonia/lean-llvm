#!/usr/bin/env bash
# Time two or more already-built public-entry executables on one host,
# interleaved.
#
#   bash probes/bench/public-profile-pair.sh <arm>=<exe> [<arm>=<exe> ...] \
#        [--reps N] [--rounds N] [--cpu N] [--out DIR] [--work DIR]
#
# Each arm is a `leanllvm-json-public-profile` executable built from the same
# driver source; only the entry under test may differ.  The script records the
# host, the governor, the affinity and every arm's artifact digest, runs the
# four scenarios once per arm per round in a rotating order so no arm keeps the
# warm cache or the frequency state, and derives each scenario's median of the
# rounds' medians from the archived rows alone.
#
# The comparison is only meaningful when the arms return the same tape: the
# summariser refuses an arm whose `ref` row is missing or not `ok=1`, and
# refuses a scenario on which the arms' `out_fnv` differ.  Rows are archived
# verbatim under a header naming the arm, round and scenario.
#
# This is the commit-free companion of `public-profile-revisions.sh`: that
# script builds two revisions from one checkout, this one pairs executables
# that were already built (for instance a change and its control) and needs no
# commit for either arm.
#
# Exit status is non-zero if a row is missing, a `ref` row is not `ok=1`, or the
# arms disagree on an `out_fnv`.

set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
reps=9
rounds=3
cpu=0
outdir=$root/probes/bench
work=
arms=()

die() { printf 'public-profile-pair: %s\n' "$*" >&2; exit 2; }

while [ $# -gt 0 ]; do
  case $1 in
    --reps)    reps=${2:?}; shift 2 ;;
    --rounds)  rounds=${2:?}; shift 2 ;;
    --cpu)     cpu=${2:?}; shift 2 ;;
    --out)     outdir=${2:?}; shift 2 ;;
    --work)    work=${2:?}; shift 2 ;;
    -h|--help) sed -n '2,28p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *=*)       arms+=("$1"); shift ;;
    *)         die "unknown argument: $1" ;;
  esac
done

[ "${#arms[@]}" -ge 2 ] || die "at least two <arm>=<exe> arguments are required"
case $reps in ''|*[!0-9]*) die "--reps must be a positive integer" ;; esac
case $rounds in ''|*[!0-9]*) die "--rounds must be a positive integer" ;; esac
[ "$reps" -gt 0 ] || die "--reps must be a positive integer"
[ "$rounds" -gt 0 ] || die "--rounds must be a positive integer"

command -v taskset >/dev/null || die "taskset is not on PATH"
command -v sha256sum >/dev/null || die "sha256sum is not on PATH"
taskset -c "$cpu" true 2>/dev/null || die "CPU $cpu is not in the allowed affinity set"

names=()
exes=()
for spec in "${arms[@]}"; do
  name=${spec%%=*}
  exe=${spec#*=}
  [ -n "$name" ] && [ -n "$exe" ] || die "bad arm spec: $spec"
  [ -x "$exe" ] || die "not an executable: $exe"
  case " ${names[*]:-} " in *" $name "*) die "duplicate arm name: $name" ;; esac
  names+=("$name")
  exes+=("$(cd "$(dirname "$exe")" && pwd)/$(basename "$exe")")
done

mkdir -p "$outdir"
outdir=$(cd "$outdir" && pwd)
archive=$outdir/public-profile-pair.txt
summary=$outdir/public-profile-pair-summary.txt
scenarios=(dense-1m escaped-1m numeric-1m nested-1m)

if [ -z "$work" ]; then
  work=$(mktemp -d "${TMPDIR:-/tmp}/public-profile-pair.XXXXXX")
  trap 'rm -rf "$work"' EXIT
fi
mkdir -p "$work"

{
  printf '# public-profile-pair\n'
  printf 'host_utc=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf 'host_kernel=%s\n' "$(uname -srmo)"
  printf 'host_cpu_model=%s\n' "$(awk -F': ' '/^model name/ {print $2; exit}' /proc/cpuinfo)"
  printf 'host_cpus=%s\n' "$(nproc)"
  printf 'host_governor=%s\n' "$( (cat /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor 2>/dev/null || true) | sort -u | paste -sd, -)"
  printf 'run_cpu=%s\n' "$cpu"
  printf 'host_affinity=%s\n' "$(taskset -pc $$ | sed 's/^.*: //')"
  printf 'reps=%s\n' "$reps"
  printf 'rounds=%s\n' "$rounds"
  for i in "${!names[@]}"; do
    printf 'arm_%s_path=%s\n' "${names[$i]}" "${exes[$i]}"
    printf 'arm_%s_sha256=%s\n' "${names[$i]}" "$(sha256sum "${exes[$i]}" | cut -d' ' -f1)"
    printf 'arm_%s_bytes=%s\n' "${names[$i]}" "$(stat -c %s "${exes[$i]}")"
  done
} > "$archive"

narms=${#names[@]}
printf 'interleaving %s scenarios x %s rounds x %s arms at %s reps, CPU %s\n' \
  "${#scenarios[@]}" "$rounds" "$narms" "$reps" "$cpu"
round=1
while [ "$round" -le "$rounds" ]; do
  for s in "${scenarios[@]}"; do
    start=$(( (round - 1) % narms ))
    for step in $(seq 0 $((narms - 1))); do
      idx=$(( (start + step) % narms ))
      arm=${names[$idx]}
      printf '## arm=%s round=%s scenario=%s\n' "$arm" "$round" "$s" >> "$archive"
      ( cd "$work" && taskset -c "$cpu" bash "$root/probes/bench/public-profile.sh" \
          "${exes[$idx]}" --scenario "$s" --reps "$reps" ) | tee -a "$archive"
    done
  done
  round=$((round + 1))
done

armlist=$(printf '%s ' "${names[@]}")
awk -v nscen=${#scenarios[@]} -v scen="${scenarios[*]}" -v narms="$narms" \
  -v armlist="$armlist" -v rounds="$rounds" -v reps="$reps" -v out="$summary" '
  function median(a, n,   b, i, j, t) {
    for (i = 1; i <= n; i++) b[i] = a[i]
    for (i = 2; i <= n; i++) {
      t = b[i]; j = i - 1
      while (j >= 1 && b[j] > t) { b[j+1] = b[j]; j-- }
      b[j+1] = t
    }
    if (n % 2) return b[(n+1)/2]
    return (b[n/2] + b[n/2+1]) / 2
  }
  /^## arm=/ {
    arm = $2; sub(/^arm=/, "", arm)
    round = $3; sub(/^round=/, "", round)
    scen_now = $4; sub(/^scenario=/, "", scen_now)
    next
  }
  / variant=ref / {
    key = arm SUBSEP scen_now SUBSEP round
    for (i = 1; i <= NF; i++) {
      if ($i ~ /^median_ns=/) { v = $i; sub(/^median_ns=/, "", v); med[key] = v + 0 }
      if ($i ~ /^out_fnv=/) { v = $i; sub(/^out_fnv=/, "", v); outv[arm SUBSEP scen_now] = v }
      if ($i == "ok=1") ok[key] = 1
    }
    seen[key] = 1
  }
  END {
    split(scen, list, " ")
    split(armlist, names, " ")
    fail = 0
    printf "summary=public-profile-pair\n" > out
    for (k = 1; k <= nscen; k++) {
      s = list[k]
      delete ms
      for (a = 1; a <= narms; a++) {
        arm = names[a]
        n = 0
        bad = 0
        for (r = 1; r <= rounds; r++) {
          key = arm SUBSEP s SUBSEP r
          if (!(key in seen) || !(key in ok)) { bad = 1; continue }
          n++
          vals[n] = med[key]
        }
        if (n != rounds || bad) {
          printf "missing or non-ok ref row: arm=%s scenario=%s\n", arm, s > "/dev/stderr"
          fail = 1
        }
        ms[a] = median(vals, n) / 1000000
      }
      same = 1
      for (a = 2; a <= narms; a++) {
        if (outv[names[1] SUBSEP s] == "" || outv[names[a] SUBSEP s] != outv[names[1] SUBSEP s]) same = 0
      }
      if (!same) {
        printf "out_fnv mismatch: scenario=%s\n", s > "/dev/stderr"
        for (a = 1; a <= narms; a++) printf "  %s=%s\n", names[a], outv[names[a] SUBSEP s] > "/dev/stderr"
        fail = 1
      }
      printf "scenario=%s out_fnv_match=%s", s, (same ? "true" : "false") >> out
      for (a = 1; a <= narms; a++) printf " %s_ms=%.2f", names[a], ms[a] >> out
      for (a = 2; a <= narms; a++) printf " %s_ratio=%.2f", names[a], ms[1] / ms[a] >> out
      printf "\n" >> out
      printf "%-10s out_fnv_match=%s", s, (same ? "true" : "false")
      for (a = 1; a <= narms; a++) printf "  %s=%7.2f ms", names[a], ms[a]
      for (a = 2; a <= narms; a++) printf "  %s/%s=%.2f", names[1], names[a], ms[1] / ms[a]
      printf "\n"
      for (a = 1; a <= narms; a++) sums[a] += ms[a]
    }
    printf "sum" >> out
    for (a = 1; a <= narms; a++) printf " %s_ms=%.2f", names[a], sums[a] >> out
    for (a = 2; a <= narms; a++) printf " %s_ratio=%.2f", names[a], sums[1] / sums[a] >> out
    printf "\n" >> out
    printf "%-10s", "sum"
    for (a = 1; a <= narms; a++) printf "  %s=%7.2f ms", names[a], sums[a]
    for (a = 2; a <= narms; a++) printf "  %s/%s=%.2f", names[1], names[a], sums[1] / sums[a]
    printf "\n"
    exit fail
  }
' "$archive"

printf 'archive=%s\n' "$archive"
printf 'summary=%s\n' "$summary"
