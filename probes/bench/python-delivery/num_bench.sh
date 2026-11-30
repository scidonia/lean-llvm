#!/usr/bin/env bash
# num_bench.sh -- build and run the isolated carried-number benchmark.
#
#   SRC=/path/to/checkout nix develop -c bash probes/bench/python-delivery/num_bench.sh LEXEMES [REPS]
#
# Five builds of kernel/json/tape_flat_walk.c go into one executable, so the
# scalar, division, Eisel-Lemire, scan-only and conversion-free arms share the
# binary, the input and the session.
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
kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$kdir")
common=("${kflags[@]}" -DFLAT_DELIVER=1 -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1
        -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0)

# The walk's stage-2 inclusion calls the escape unit's entry, which in turn
# needs the UTF-8 decoder; the delivery build links both.
kobjs=()
for f in escape utf8; do
  "$cc" "${kflags[@]}" -c "$kdir/$f.c" -o "$out/$f.o"
  kobjs+=("$out/$f.o")
done

build_arm() {
    local tag=$1; shift
    "$cc" "${common[@]}" "$@" \
      -DFLAT_WALK_NAME="probe_walk_$tag" \
      -DFLAT_STAGE2_NAME="probe_stage2_$tag" -DFLAT_POLICY=0 \
      -c "$kdir/tape_flat_walk.c" -o "$out/arm_$tag.o"
}
build_arm scalar -DFLAT_FAST_CARRY=0 -DFLAT_NUM_EL=0 \
                 -DFLAT_NUM_EXPORT=probe_num_scalar
build_arm div    -DFLAT_FAST_CARRY=1 -DFLAT_NUM_EL=0 \
                 -DFLAT_NUM_EXPORT=probe_num_div \
                 -DFLAT_NUM_TRY_EXPORT=probe_num_try_div
build_arm el     -DFLAT_FAST_CARRY=1 -DFLAT_NUM_EL=1 \
                 -DFLAT_NUM_EXPORT=probe_num_el \
                 -DFLAT_NUM_TRY_EXPORT=probe_num_try_el \
                 -DFLAT_NUM_ELSTAT_EXPORT=probe_num_el_elstat
build_arm nodiv  -DFLAT_FAST_CARRY=2 -DFLAT_NUM_EL=0 \
                 -DFLAT_NUM_EXPORT=probe_num_nodiv \
                 -DFLAT_NUM_TRY_EXPORT=probe_num_try_nodiv
build_arm noconv -DFLAT_FAST_CARRY=0 -DFLAT_NUM_EL=0 \
                 -DFLAT_ABLATE_CARRY=1 -DFLAT_NUM_EXPORT=probe_num_noconv

"$cc" -O2 -std=gnu11 -I "$kdir" "$here/num_bench.c" \
  "$out/arm_scalar.o" "$out/arm_div.o" "$out/arm_el.o" \
  "$out/arm_nodiv.o" "$out/arm_noconv.o" "${kobjs[@]}" -lm \
  -o "$out/num_bench"
"$out/num_bench" "$lex" "$reps"
