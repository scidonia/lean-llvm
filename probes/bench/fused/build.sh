#!/usr/bin/env bash
# build.sh -- build native arm A, the fused producer, and the two drivers.
#
#   nix develop -c bash probes/bench/fused/build.sh
#
# Arm A's units and flags are the competitive gate's (BUILD-AND-PROTOCOL.txt in
# probes/bench/structural/run-gate-competitive-01a21253-20261129): clang at
# -O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
# -falign-functions=64.  The fused producer is the same compiler and flags, so
# a difference between the rows is the code change and not the toolchain.
#
# The diagnostic variants are separate translation units of the same
# kernel/json/tape_fused.c, each with its own entry name and its own copy of the
# stage-2 symbol so they can be linked into one driver.  The measured build
# (`tape_fused.o` and `libnative_tape.a`) is never compiled with a diagnostic
# macro.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
cc=${KERNEL_CC:-clang}
work=${WORK:-$repo/.lake/build/fused}
src=$repo/kernel/json
mkdir -p "$work"

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11
        -falign-loops=64 -falign-functions=64 -I "$src")

rm -f "$work"/*.o "$work"/*.a "$work"/fused-bench "$work"/fused-diag

# Arm A: the gate's archive, rebuilt from the same sources and flags.
for f in s1_block entry escape utf8 tape_walk tape_native; do
    "$cc" "${kflags[@]}" -c "$src/$f.c" -o "$work/$f.o"
done
# The Lean-facing adapter is part of arm A's archive (the gate's seven
# members).  The C driver does not reference it, so a C-only link leaves it
# unextracted; the Lean exe needs it.
leanflags=$(leanc --print-cflags)
"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $leanflags \
    -c "$src/tape_abi.c" -o "$work/tape_abi.o"
ar rcs "$work/libnative_tape.a" "$work"/*.o

# The fused producer, measured configurations: v1 delivers one position at a
# time from the entry word; v2 runs the measured entry emitter over the block
# into a 64-position buffer first.  Both are the same source and the same walk.
"$cc" "${kflags[@]}" -c "$src/tape_fused.c" -o "$work/tape_fused.o"
"$cc" "${kflags[@]}" -DTAPE_POS_BUFFER \
    -DTAPE_FUSED_NAME=leanllvm_json_tape_fused_buf \
    -DTAPE_FUSED_STREAM_NAME=leanllvm_json_stream_buf \
    -DTAPE_WALK_STAGE2_NAME=leanllvm_json_stage2_fused_buf \
    -c "$src/tape_fused.c" -o "$work/tape_fused_buf.o"

# Diagnostic variants: P (bracketed), BARE, REC, NC, S1.  Each has its own
# tape entry and stage-2 copy; only P carries the rdtsc brackets.
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_PROBE \
    -DTAPE_FUSED_NAME=tf_probe_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_probe \
    -c "$src/tape_fused.c" -o "$work/tf_probe.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_NAME=tf_bare_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_bare \
    -c "$src/tape_fused.c" -o "$work/tf_bare.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_ABLATE_REC \
    -DTAPE_FUSED_NAME=tf_rec_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_rec \
    -c "$src/tape_fused.c" -o "$work/tf_rec.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_ABLATE_NC \
    -DTAPE_FUSED_NAME=tf_nc_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_nc \
    -c "$src/tape_fused.c" -o "$work/tf_nc.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_STAGE1_ONLY \
    -DTAPE_FUSED_NAME=tf_s1_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_s1 \
    -c "$src/tape_fused.c" -o "$work/tf_s1.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_ABLATE_EXPAND \
    -DTAPE_FUSED_NAME=tf_exp_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_exp \
    -c "$src/tape_fused.c" -o "$work/tf_exp.o"
"$cc" "${kflags[@]}" -DTAPE_FUSED_DIAG -DTAPE_POS_BUFFER -DTAPE_FUSED_STAGE1_ONLY \
    -DTAPE_FUSED_ABLATE_ESC -DTAPE_FUSED_NAME=tf_s1ne_run \
    -DTAPE_WALK_STAGE2_NAME=tf_stage2_s1ne \
    -c "$src/tape_fused.c" -o "$work/tf_s1ne.o"

"$cc" "${kflags[@]}" -c "$here/fused-bench.c" -o "$work/fused-bench.o"
"$cc" "${kflags[@]}" -DFUSED_DIAG -c "$here/fused-bench.c" \
    -o "$work/fused-bench-diag.o"

"$cc" -O2 -o "$work/fused-bench" "$work/fused-bench.o" \
    "$work/libnative_tape.a" "$work/tape_fused.o" "$work/tape_fused_buf.o"
"$cc" -O2 -o "$work/fused-diag" "$work/fused-bench-diag.o" \
    "$work/libnative_tape.a" "$work/tape_fused.o" "$work/tape_fused_buf.o" \
    "$work/tf_probe.o" "$work/tf_bare.o" "$work/tf_rec.o" \
    "$work/tf_nc.o" "$work/tf_s1.o" "$work/tf_exp.o" "$work/tf_s1ne.o"

printf 'ARTIFACT compiler=%s\n' "$("$cc" --version | head -1)"
sha256sum "$work/libnative_tape.a" "$work"/*.o "$work/fused-bench" \
    "$work/fused-diag"
