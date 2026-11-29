#!/usr/bin/env bash
# Time the public entry at two revisions on one host, interleaved.
#
#   bash probes/bench/public-profile-revisions.sh [--base REV] [--tip REV]
#        [--reps N] [--rounds N] [--cpu N] [--out DIR] [--work DIR]
#
# The two arms are built from two commits of the repository the script is run
# in, in a scratch clone, against the same driver source.  `PublicProfile.lean`
# and `public-profile.sh` must be byte-identical at the two revisions, or the
# driver rather than the entry would be the difference; the script refuses to
# run otherwise.
#
# The two default revisions are the reference entry the combined target was
# declared against and the entry that replaced it; pass `--tip HEAD` to time
# the checkout's current tip instead:
#
#   672728b  reference  `parseBytes` has no `implemented_by`, so it builds the
#                       `Value` tree on every call, then drops it; each node's
#                       token list is assembled with `List.append`
#   7654ea1  shipped    `parseBytes` is `@[implemented_by] parseBytesRev`, which
#                       builds no `Value` and threads the tokens in reverse
#                       order, reversing once at the tape boundary
#
# 672728b is the last commit before the value-free descent is attached, and it
# is the entry `docs/json-public-profile.md` profiles as `ref`.  The committed
# 544.0 ms reference (cc60f01's message) was an intermediate, value-free,
# `List.append` figure with no transcript of its own; it is neither arm here.
#
# A `variant=ref` row is the whole public entry on that revision.  The other
# variants in the driver's output (`tape`, `tape-acc`, `count`, `ref-live`,
# and the replay rows) are the profile's own rewrites and hand-written
# descents, identical source at both revisions; they price phases, not the
# entry, and the summary below uses only `ref`.
#
# Each round runs every scenario at both arms, alternating which arm goes
# first, so neither arm keeps the warm cache, the frequency state, or the
# host's drift.  Every driver row is archived verbatim under a header naming
# the arm, the round and the scenario.  The summary file is derived from that
# archive alone: per scenario, the median of the rounds' medians at each arm.
#
# Exit status is non-zero if a row is missing, a `ref` row did not parse
# (`ok=1`), or the two arms disagree on a document digest or an output digest
# (`out_fnv`) -- the gate that makes their times comparable.

set -euo pipefail

root=$(git rev-parse --show-toplevel)
base=672728b
tip=7654ea1
reps=21
rounds=3
cpu=0
outdir=$root/probes/bench
work=

die() { printf 'public-profile-revisions: %s\n' "$*" >&2; exit 2; }

while [ $# -gt 0 ]; do
  case $1 in
    --base)    base=${2:?}; shift 2 ;;
    --tip)     tip=${2:?}; shift 2 ;;
    --reps)    reps=${2:?}; shift 2 ;;
    --rounds)  rounds=${2:?}; shift 2 ;;
    --cpu)     cpu=${2:?}; shift 2 ;;
    --out)     outdir=${2:?}; shift 2 ;;
    --work)    work=${2:?}; shift 2 ;;
    -h|--help) sed -n '2,40p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *)         die "unknown argument: $1" ;;
  esac
done

case $reps in ''|*[!0-9]*) die "--reps must be a positive integer" ;; esac
case $rounds in ''|*[!0-9]*) die "--rounds must be a positive integer" ;; esac
[ "$reps" -gt 0 ] || die "--reps must be a positive integer"
[ "$rounds" -gt 0 ] || die "--rounds must be a positive integer"

command -v nix >/dev/null || die "nix is not on PATH"
command -v taskset >/dev/null || die "taskset is not on PATH"
command -v sha256sum >/dev/null || die "sha256sum is not on PATH"

base_sha=$(git -C "$root" rev-parse --verify "$base^{commit}") \
  || die "not a commit: $base"
tip_sha=$(git -C "$root" rev-parse --verify "$tip^{commit}") \
  || die "not a commit: $tip"

# The driver has to be the same code on both arms; only the entry may differ.
git -C "$root" diff --quiet "$base_sha" "$tip_sha" -- \
  probes/bench/PublicProfile.lean probes/bench/public-profile.sh \
  || die "the driver differs between $base_sha and $tip_sha; build one driver for both arms"

taskset -c "$cpu" true 2>/dev/null || die "CPU $cpu is not in the allowed affinity set"
mkdir -p "$outdir"
outdir=$(cd "$outdir" && pwd)
archive=$outdir/public-profile-revisions.txt
summary=$outdir/public-profile-revisions-summary.txt

if [ -z "$work" ]; then
  work=$(mktemp -d "${TMPDIR:-/tmp}/public-profile-revisions.XXXXXX")
  trap 'rm -rf "$work"' EXIT
fi
mkdir -p "$work"
repo=$work/repo
git clone -q --shared --no-checkout "$root" "$repo"

# Record the conditions once.  A virtual machine often has no cpufreq
# interface at all; say so rather than leaving the field blank, because the
# governor is part of what a timing row is a measurement of.
governors=$( (cat /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor 2>/dev/null || true) \
  | sort -u | paste -sd, -)
[ -n "$governors" ] || governors="unavailable (no cpufreq interface)"
cpu_model=$(awk -F': ' '/^model name/ {print $2; exit}' /proc/cpuinfo)
[ -n "$cpu_model" ] || cpu_model=$(uname -m)
affinity=$(taskset -pc $$ | sed 's/^.*: //')
cpumax=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null || echo unavailable)
loadavg=$(cat /proc/loadavg)
mem=$(awk '/^MemTotal/ {print $2" "$3}' /proc/meminfo)

{
  printf '# public-profile-revisions\n'
  printf 'host_utc=%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf 'host_kernel=%s\n' "$(uname -srmo)"
  printf 'host_cpu_model=%s\n' "$cpu_model"
  printf 'host_cpus=%s\n' "$(nproc)"
  printf 'host_memory_kb=%s\n' "$mem"
  printf 'host_governor=%s\n' "$governors"
  printf 'host_cgroup_cpu_max=%s\n' "$cpumax"
  printf 'host_loadavg=%s\n' "$loadavg"
  printf 'run_cpu=%s\n' "$cpu"
  printf 'host_affinity=%s\n' "$affinity"
  printf 'reps=%s\n' "$reps"
  printf 'rounds=%s\n' "$rounds"
  printf 'driver_diff=empty\n'
  printf 'base_rev=%s\n' "$base_sha"
  printf 'base_entry=parseBytes builds the Value tree; List.append assembly\n'
  printf 'tip_rev=%s\n' "$tip_sha"
  printf 'tip_entry=parseBytesRev builds no Value; reverse accumulator\n'
  printf 'script_sha256=%s\n' "$(sha256sum "$0" | cut -d' ' -f1)" 
} > "$archive"

build_status_base=
build_status_tip=
build_arm() {
  local rev=$1 arm=$2 dest=$3
  local log=$work/$arm.build.log
  printf 'build arm=%s rev=%s\n' "$arm" "$rev"
  git -C "$repo" checkout -q --detach "$rev"
  local start=$SECONDS
  ( cd "$repo" && nix develop -c env CC=leanc lake build leanllvm-json-public-profile ) \
    > "$log" 2>&1 || { tail -20 "$log" >&2; die "build failed at $rev"; }
  local took=$((SECONDS - start))
  local jobs
  jobs=$(sed -n 's/^.*Build completed successfully (\([0-9]*\) jobs).*/\1/p' "$log" | tail -1)
  [ -n "$jobs" ] || jobs=unknown
  printf -v "build_status_$arm" 'jobs=%s; wall_seconds=%s' "$jobs" "$took"
  cp "$repo/.lake/build/bin/leanllvm-json-public-profile" "$dest"
  chmod +x "$dest"
}

base_bin=$work/leanllvm-json-public-profile-base
tip_bin=$work/leanllvm-json-public-profile-tip
build_arm "$base_sha" base "$base_bin"
build_arm "$tip_sha" tip "$tip_bin"

base_sha256=$(sha256sum "$base_bin" | cut -d' ' -f1)
tip_sha256=$(sha256sum "$tip_bin" | cut -d' ' -f1)
{
  printf 'base_artifact_sha256=%s\n' "$base_sha256"
  printf 'base_artifact_bytes=%s\n' "$(stat -c %s "$base_bin")"
  printf 'tip_artifact_sha256=%s\n' "$tip_sha256"
  printf 'tip_artifact_bytes=%s\n' "$(stat -c %s "$tip_bin")"
  printf 'base_build=nix develop -c env CC=leanc lake build leanllvm-json-public-profile; %s\n' "$build_status_base"
  printf 'tip_build=nix develop -c env CC=leanc lake build leanllvm-json-public-profile; %s\n' "$build_status_tip"
} >> "$archive"

scenarios=(dense-1m escaped-1m numeric-1m nested-1m)
bin_of() { case $1 in base) echo "$base_bin" ;; tip) echo "$tip_bin" ;; esac; }

printf 'interleaving %s scenarios x %s rounds x 2 arms at %s reps, CPU %s\n' \
  "${#scenarios[@]}" "$rounds" "$reps" "$cpu"
round=1
while [ "$round" -le "$rounds" ]; do
  for s in "${scenarios[@]}"; do
    if [ $((round % 2)) -eq 1 ]; then order=(base tip); else order=(tip base); fi
    for arm in "${order[@]}"; do
      printf '## arm=%s round=%s scenario=%s\n' "$arm" "$round" "$s" >> "$archive"
      ( cd "$work" && taskset -c "$cpu" bash "$root/probes/bench/public-profile.sh" \
          "./$(basename "$(bin_of "$arm")")" --scenario "$s" --reps "$reps" ) \
        | tee -a "$archive"
    done
  done
  round=$((round + 1))
done

awk -v nscen=${#scenarios[@]} -v scen="${scenarios[*]}" -v rounds="$rounds" \
  -v reps="$reps" -v base_sha256="$base_sha256" -v tip_sha256="$tip_sha256" \
  -v base_rev="$base_sha" -v tip_rev="$tip_sha" -v out="$summary" '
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
    fail = 0
    printf "summary=public-profile-revisions\n" > out
    printf "base_rev=%s\n", base_rev >> out
    printf "tip_rev=%s\n", tip_rev >> out
    printf "base_artifact_sha256=%s\n", base_sha256 >> out
    printf "tip_artifact_sha256=%s\n", tip_sha256 >> out
    printf "reps=%s rounds=%s\n", reps, rounds >> out
    for (k = 1; k <= nscen; k++) {
      s = list[k]
      for (a = 1; a <= 2; a++) {
        arm = (a == 1 ? "base" : "tip")
        n = 0
        bad = 0
        for (r = 1; r <= rounds; r++) {
          key = arm SUBSEP s SUBSEP r
          if (!(key in seen)) { bad = 1; continue }
          if (!(key in ok)) { bad = 1; continue }
          n++; vals[n] = med[key]
        }
        if (n != rounds || bad) { printf "missing or non-ok ref row: arm=%s scenario=%s\n", arm, s > "/dev/stderr"; fail = 1 }
        if (a == 1) { base_ms = median(vals, n) / 1000000 } else { tip_ms = median(vals, n) / 1000000 }
      }
      bo = outv["base" SUBSEP s]; to = outv["tip" SUBSEP s]
      same = (bo != "" && bo == to)
      if (!same) { printf "out_fnv mismatch or absence: scenario=%s base=%s tip=%s\n", s, bo, to > "/dev/stderr"; fail = 1 }
      printf "scenario=%s base_ms=%.2f tip_ms=%.2f ratio=%.2f out_fnv_match=%s\n", s, base_ms, tip_ms, base_ms / tip_ms, (same ? "true" : "false") >> out
      printf "%-10s base=%7.2f ms  tip=%7.2f ms  ratio=%5.2f  out_fnv_match=%s\n", s, base_ms, tip_ms, base_ms / tip_ms, (same ? "true" : "false")
      bsum += base_ms; tsum += tip_ms
    }
    printf "sum base_ms=%.2f tip_ms=%.2f ratio=%.2f\n", bsum, tsum, bsum / tsum >> out
    printf "%-10s base=%7.2f ms  tip=%7.2f ms  ratio=%5.2f\n", "sum", bsum, tsum, bsum / tsum
    exit fail
  }
' "$archive"

printf 'archive=%s\n' "$archive"
printf 'summary=%s\n' "$summary"
