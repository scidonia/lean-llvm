#!/usr/bin/env bash
# run.sh -- paired rounds of the stage-1-parallel probe against the measured arm.
#
#   bash probes/bench/stage1-parallel/run.sh --docs <manifest> [--rounds 6]
#
# One process per round; the arms alternate order between rounds.  Each round
# records the package's and both affine CPUs' steal ticks and the load average
# before and after, so the reading carries the host state it was taken in.  The
# untimed `--mode check` run first compares every probe arm's records and
# outcome with the measured arm's on every document.
#
# Environment: DOCS, WORK, ROUNDS (6), REPS (21), BATCH (256), SLOTS (64),
# CPU (0, the consumer), PCPU (1, the producer), BIN.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
docs=${DOCS:-}
work=${WORK:-$here/run-$(hostname)-$(date +%Y%m%dT%H%M%S)}
rounds=${ROUNDS:-6}
reps=${REPS:-21}
batch=${BATCH:-256}
slots=${SLOTS:-64}
cpu=${CPU:-0}
pcpu=${PCPU:-1}
bin=${BIN:-$repo/.lake/build/stage1-parallel/s1par}

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }
[ -n "$docs" ] || die "DOCS is required"
[ -f "$docs" ] || die "no document manifest: $docs"
[ -x "$bin" ] || die "no probe binary: $bin"
mkdir -p "$work" || die "cannot create $work"

steal_of() { awk -v c="$1" '$1 == c { print $9 }' /proc/stat; }
ticks_of() { awk -v c="$1" '$1 == c { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat; }

{
  printf 'host=%s\n' "$(hostname)"
  printf 'zone=%s\n' "${ZONE:-unknown}"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'topology:\n'
  lscpu -e=CPU,CORE,SOCKET,NODE,ONLINE | sed 's/^/  /'
  printf 'affinity consumer_cpu=%s producer_cpu=%s\n' "$cpu" "$pcpu"
  printf 'siblings consumer=%s producer=%s\n' \
      "$(cat /sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list 2>/dev/null)" \
      "$(cat /sys/devices/system/cpu/cpu$pcpu/topology/thread_siblings_list 2>/dev/null)"
  printf 'rounds=%s reps=%s batch=%s slots=%s\n' "$rounds" "$reps" "$batch" "$slots"
  printf 'docs=%s\n' "$docs"
  printf 'bin=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'measured_archive_sha256=%s\n' \
      "$(sha256sum "$repo/.lake/build/stage1-parallel/measured/libmeasured.a" 2>/dev/null | cut -d' ' -f1)"
  printf 'governor=%s\n' "$(cat /sys/devices/system/cpu/cpu$cpu/cpufreq/scaling_governor 2>/dev/null || echo n/a)"
  printf 'mhz=%s\n' "$(awk -F: '/^cpu MHz/ { sub(/^ /, "", $2); printf "%s ", $2 }' /proc/cpuinfo)"
} | tee "$work/meta.txt"

echo '== check =='
"$bin" --mode check --docs "$docs" --arms ADET --cpu "$cpu" --pcpu "$pcpu" \
    --batch "$batch" --slots "$slots" | tee "$work/check.txt"

for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) = 1 ]; then order=ab; else order=ba; fi
  out=$work/round-$r-$order.tsv
  l0=$(cut -d' ' -f1 /proc/loadavg)
  sp0=$(steal_of cpu)
  s0=$(steal_of "cpu$cpu")
  q0=$(steal_of "cpu$pcpu")
  "$bin" --mode time --docs "$docs" --arms ADETS1 --cpu "$cpu" --pcpu "$pcpu" \
      --batch "$batch" --slots "$slots" --reps "$reps" --round "$r" \
      --order "$order" > "$out" || die "round $r failed"
  sp1=$(steal_of cpu)
  s1=$(steal_of "cpu$cpu")
  q1=$(steal_of "cpu$pcpu")
  printf 'ROUND round=%s order=%s load0=%s load1=%s steal_pkg=%s steal_cpu%s=%s steal_cpu%s=%s\n' \
      "$r" "$order" "$l0" "$(cut -d' ' -f1 /proc/loadavg)" \
      "$((sp1 - sp0))" "$cpu" "$((s1 - s0))" "$pcpu" "$((q1 - q0))" \
      | tee -a "$work/rounds.txt"
done

echo "work=$work"
