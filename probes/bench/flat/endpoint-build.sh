#!/usr/bin/env bash
# endpoint-build.sh -- build the Lean tape endpoint, at the gate endpoint's
# default lane.
#
#   nix develop -c bash probes/bench/flat/endpoint-build.sh
#
# The default is the gate endpoint's default lane: `FLAT_VALIDATE=1`, the
# validate-only configuration of `kernel/json/tape_flat.c`.  Its body check
# validates a string's escape positions instead of materialising the decoded
# body, and the decision procedure it implements is the one the refinement
# modules describe: the escape unit (`validatePositions_ok_iff`,
# `validateBody_ok_iff`), the body at the segments
# (`bodyObligation_of_rawSegments`, `segmentPremise`), the document's transfer
# to the tape's span (`utf8Chars_of_stringAt_span`, `bodySentence_at_span`), the
# source-body scan at its named lane semantics (`findGeF_spec`,
# `kScanFrom_reported`, `kBodyScan_reported`) and the recorded body identity
# (`validateOnly_body_record_eq`, `walkRefinement_spec`).
#
# The body check is now proved (`flatValidateBody_refines`, see
# `docs/json-validate-only-obligation.md` §5); the emitted relation
# `FlatValidateBodyArtifact` and the C walk equality are the named premises of
# the release record, and certification is granted at the measured revision,
# conditional on those premises.  This lane is the endpoint's default; the
# installed route in `docs/contract.md` §7.15 remains `leanllvm_json_pipeline`
# until the lane is installed.
#
# `native-tape.sh` derives the rest of that configuration from the one switch.
# Eight switches are the lane's and the guard below checks each:
# `FLAT_VALIDATE_ONLY=1`, `FLAT_BODYVAL_TABLE=1`, `FLAT_PADDED_BASE=1`,
# `FLAT_EMPTY_WALK=1`, `FLAT_FAST_NUM=1`, `FLAT_EMIT_AUTO=1`,
# `FLAT_RUNTIME_NOESC=0` and `FLAT_PROBE_ANCHOR=0`.  The padded base is the
# number path's requirement, not the walk's: `FLAT_FAST_NUM` loads sixteen bytes
# past the token (`kernel/json/tape_flat_walk.c:142-144`), while the sentinel
# read is bounded in either arm.
#
# A build whose switches differ is a measurement, not the default: set
# `FLAT_UNCERTIFIED=1` and the lane guard below will let it through, with the
# deviation printed in the header.  The guard refuses a configuration that
# overrides a derived switch back out of the lane, because the pair's digest and
# any ratio quoted from it would then be that build's, not the lane's.
#
# The native archive is the committed recipe with the flat entry and its two
# walk instances added; the Lean adapter calls `leanllvm_json_tape_flat`.  The
# paired exe links that archive beside the simdjson adapter, and the tape-check
# exe drives the end-to-end differential through the same entry.
#
# The simdjson and Lean store paths are the ones the gate's build record names;
# they are realised on the worker.
set -euo pipefail
export LC_ALL=C

repo=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$repo"

# The endpoint is compiled at the gate's compiler, not the dev shell's
# CC=leanc: the dev shell exports CC/CXX as gcc wrappers, and inheriting them
# built the pair's producer and adapter with gcc 16.2.0.
cc=${KERNEL_CC:-clang}
export FLAT_VALIDATE=${FLAT_VALIDATE:-1}
export TAPE_BATCH=${TAPE_BATCH:-0}
cxx=${VARIANT_CXX:-clang++}
dev=/nix/store/m2i8165bayxxgzj3fbvdg6gihz6na93d-simdjson-5.0.5-dev
lib=/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5
leaninc=/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include

command -v lake >/dev/null || { echo "SETUP: run under nix develop" >&2; exit 2; }
command -v "$cc" >/dev/null || { echo "SETUP: no $cc" >&2; exit 2; }

# The default lane, and what it refuses.  Each name below is a switch that
# `native-tape.sh` forwards to the compiler or derives from `FLAT_VALIDATE`, and
# the value beside it is the lane's.  Unset is the lane (the recipe derives it);
# anything else is a different build.
lane_ok=1
check_lane() { # name expected
  local name=$1 want=$2 have
  eval "have=\${$name-}"
  [ -z "$have" ] && return 0
  [ "$have" = "$want" ] && return 0
  echo "SETUP: $name=$have leaves the default lane ($name=$want)" >&2
  lane_ok=0
}
if [ "$FLAT_VALIDATE" = 1 ]; then
  check_lane FLAT_VALIDATE_ONLY 1
  check_lane FLAT_BODYVAL_TABLE 1
  check_lane FLAT_PADDED_BASE 1
  check_lane FLAT_FAST_NUM 1
  check_lane FLAT_EMPTY_WALK 1
  check_lane FLAT_EMIT_AUTO 1
  check_lane FLAT_RUNTIME_NOESC 0
  check_lane FLAT_PROBE_ANCHOR 0
else
  lane_ok=0
fi
if [ "$lane_ok" = 1 ]; then
  printf '# validated lane (certification pending): FLAT_VALIDATE=1 (validate-only, padded base)\n'
elif [ "${FLAT_UNCERTIFIED:-0}" = 1 ]; then
  printf '# UNCERTIFIED build: this is a measurement, not the default lane\n'
else
  [ "$FLAT_VALIDATE" != 1 ] &&
    echo "SETUP: FLAT_VALIDATE=$FLAT_VALIDATE is not the default lane (1)" >&2
  echo "SETUP: set FLAT_UNCERTIFIED=1 to build outside the default lane" >&2
  exit 2
fi

mkdir -p .lake/build/structural .lake/build/simdjson-adapter

printf '# native archive (flat entry)\n'
CC="$cc" bash probes/bench/native-tape.sh --lib-only

printf '# simdjson adapter\n'
SIMDJSON_DEV="$dev" SIMDJSON_LIB="$lib" LEAN_INCLUDE="$leaninc" CXX="$cxx" \
  OUT="$PWD/.lake/build/simdjson-adapter" \
  bash probes/bench/simdjson-adapter/build.sh

printf '# address observable\n'
leanflags=$(leanc --print-cflags)
"$cc" -O3 -march=x86-64-v3 -std=gnu11 $leanflags \
  -c probes/bench/structural_ptr.c \
  -o .lake/build/structural/structural_ptr.o

printf '# Lean exes\n'
rm -f .lake/build/bin/leanllvm-json-structural-pair
lake build leanllvm-json-structural-pair
rm -f .lake/build/bin/leanllvm-native-tape-check
lake build leanllvm-native-tape-check

# The fold is pinned by kernel/json/structural-fold.ld. A KEEP that matches
# nothing leaves the script silently ineffective, so check the address the
# link produced: the hot loop must sit at the fixed 0x20 phase in its page.
printf '# fold placement\n'
fold_addr=$(nm -an .lake/build/bin/leanllvm-json-structural-pair 2>/dev/null |
  awk '$3 ~ /_StructuralSummary_foldWordLoop___redArg$/ { print $1 }')
case "$fold_addr" in
  *020) printf 'foldWordLoop=%s (pinned phase 0x20)\n' "$fold_addr" ;;
  *) printf 'SETUP: fold is not pinned: foldWordLoop at %s\n' "${fold_addr:-absent}" >&2
     exit 2 ;;
esac

printf '# lane\n'
printf 'flat_validate=%s lane=%s\n' "$FLAT_VALIDATE" \
  "$([ "$lane_ok" = 1 ] && echo default-lane || echo deviation)"

printf '# hashes\n'
sha256sum \
  .lake/build/native-tape/libnative_tape.a \
  .lake/build/simdjson-adapter/libll_simdjson_lean.a \
  .lake/build/structural/structural_ptr.o \
  .lake/build/bin/leanllvm-json-structural-pair \
  .lake/build/bin/leanllvm-native-tape-check
