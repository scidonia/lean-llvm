#!/usr/bin/env bash
# Negative control for the tape comparison gate.
#
#   bash probes/bench/tape-baseline-negative-control.sh \
#        <lean-public-profile> <tape-baseline> [--rounds N] [--reps N] \
#        [--cpu N] [--scenario NAME]
#
# The comparison is run twice over one document.  The clean run must exit 0.
# The planted run wraps the native arm so that its second invocation -- round 2
# of the comparison -- corrupts the `native-tape` row's `out_fnv`.  The repaired
# gate must print a `GATE:` row for round 2 and exit 3; an aggregator that only
# reads the first round exits 0 and this control fails.
#
# This script exits with the planted run's status, so a detector that works
# makes the control non-zero.  It exits 1 if the clean run fails (the instrument
# cannot be read) or if the planted run passes (the gate did not catch the
# plant).  The rounds default to 3 so the plant lands on a later round, and the
# repetitions to 3 because the control is about the gate, not timing.
set -uo pipefail
export LC_ALL=C

usage() {
  echo "usage: bash probes/bench/tape-baseline-negative-control.sh <lean-public-profile> <tape-baseline> [--rounds N] [--reps N] [--cpu N] [--scenario NAME]" >&2
  exit 2
}

[ $# -ge 2 ] || usage
lean=$1; shift
native=$1; shift
rounds=3
reps=3
cpu=0
only=dense-1m
while [ $# -gt 0 ]; do
  case $1 in
    --rounds) rounds=${2:?}; shift 2 ;;
    --reps) reps=${2:?}; shift 2 ;;
    --cpu) cpu=${2:?}; shift 2 ;;
    --scenario) only=${2:?}; shift 2 ;;
    *) usage ;;
  esac
done

[ -x "$lean" ] || { echo "negative-control: $lean is not executable" >&2; exit 2; }
[ -x "$native" ] || { echo "negative-control: $native is not executable" >&2; exit 2; }
case $rounds in ''|*[!0-9]*) usage ;; esac
[ "$rounds" -ge 2 ] || { echo "negative-control: --rounds must be at least 2" >&2; exit 2; }

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "== clean comparison: the gate must hold"
bash "$here/tape-baseline.sh" "$lean" "$native" \
  --rounds "$rounds" --reps "$reps" --cpu "$cpu" --scenario "$only"
clean=$?
echo "clean: exit $clean"
if [ "$clean" -ne 0 ]; then
  echo "negative-control: the clean comparison failed, so the plant cannot be read" >&2
  exit 1
fi

# The wrapper passes every invocation through except the second, where it
# rewrites the native-tape row's digest.  It keeps its own invocation count so
# the plant is a later round rather than the first, which the old aggregator
# already read.
cat > "$tmp/native-planted" <<'WRAP'
#!/usr/bin/env bash
set -uo pipefail
real=${TAPE_NATIVE_REAL:?}
count=${TAPE_NATIVE_COUNT:?}
n=0
[ -f "$count" ] && n=$(cat "$count")
n=$((n + 1))
printf '%s\n' "$n" > "$count"
corrupt=0
[ "$n" -ge 2 ] && corrupt=1
"$real" "$@" | awk -v corrupt="$corrupt" '
  corrupt && $0 ~ /^scenario=/ && $0 ~ /variant=native-tape / {
    sub(/out_fnv=[0-9a-f]+/, "out_fnv=0000000000000001")
  }
  { print }'
WRAP
chmod +x "$tmp/native-planted"

echo
echo "== planted comparison: the native arm's round-2 digest is corrupted"
TAPE_NATIVE_REAL=$native TAPE_NATIVE_COUNT=$tmp/count \
  bash "$here/tape-baseline.sh" "$lean" "$tmp/native-planted" \
  --rounds "$rounds" --reps "$reps" --cpu "$cpu" --scenario "$only" 2>&1 |
  tee "$tmp/planted.txt"
planted=${PIPESTATUS[0]}
echo "planted: exit $planted"

if [ "$planted" -eq 0 ]; then
  echo "negative-control: the gate accepted a planted digest mismatch" >&2
  exit 1
fi
if ! grep -q "^GATE: $only round 2 .*out_fnv" "$tmp/planted.txt"; then
  echo "negative-control: no GATE row names round 2 of $only" >&2
  exit 1
fi
echo "negative-control: caught the round-2 mismatch (exit $planted)"
exit "$planted"
