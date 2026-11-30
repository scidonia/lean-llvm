#!/usr/bin/env bash
# num_bench.sh -- build and run the isolated carried-number benchmark.
#
#   SRC=/path/to/checkout nix develop -c bash probes/bench/python-delivery/num_bench.sh LEXEMES [REPS]
#
# Three builds of kernel/json/tape_flat_walk.c go into one executable, so the
# scalar, word-at-a-time and conversion-free arms share the binary, the input
# and the session.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
kdir=$src/kernel/json
out=${OUT:-$here/num-bench}
cc=${CC:-clang}
lex=${1:?usage: num_bench.sh LEXEMES [REPS]}
reps=${2:-200}

[ -f "$kdir/tape_flat_walk.c" ] || { echo "no $kdir/tape_flat_walk.c" >&2; exit 3; }
mkdir -p "$out"
common=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$kdir" -DFLAT_DELIVER=1 -DFLAT_SEP=1
        -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0)

build_arm() {
    local tag=$1; shift
    "$cc" "${common[@]}" "$@" \
      -DFLAT_WALK_NAME="probe_walk_$tag" \
      -DFLAT_STAGE2_NAME="probe_stage2_$tag" -DFLAT_POLICY=0 \
      -c "$kdir/tape_flat_walk.c" -o "$out/arm_$tag.o"
}
build_arm scalar -DFLAT_FAST_CARRY=0 -DFLAT_NUM_EXPORT=probe_num_scalar
build_arm fast   -DFLAT_FAST_CARRY=1 -DFLAT_NUM_EXPORT=probe_num_fast \
                 -DFLAT_NUM_TRY_EXPORT=probe_num_try
build_arm noconv -DFLAT_FAST_CARRY=0 -DFLAT_ABLATE_CARRY=1 \
                 -DFLAT_NUM_EXPORT=probe_num_noconv

"$cc" -O2 -std=gnu11 -I "$kdir" "$here/num_bench.c" \
  "$out/arm_scalar.o" "$out/arm_fast.o" "$out/arm_noconv.o" -lm \
  -o "$out/num_bench"
"$out/num_bench" "$lex" "$reps"
