#!/usr/bin/env bash
# build.sh -- build the measured producer and the flat producer's change arms.
#
#   CC=clang bash probes/bench/flat/build.sh
#
# The measured arm is built from the pristine committed sources in this tree,
# with `probes/bench/native-tape.sh`'s kernel flags.  Each flat arm is
# `kernel/json/tape_flat.c` plus one or two builds of
# `kernel/json/tape_flat_walk.c`, each with its own compile-time knobs.  Every
# archive, executable and source sha256 is printed.
#
# Environment: CC (clang), REPO (default: this tree root).
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=${REPO:-$(cd "$here/../../.." && pwd)}
cc=${CC:-clang}
work=$repo/.lake/build/flat
bin=$work/flat-bench

command -v "$cc" >/dev/null 2>&1 || { echo "SETUP: no $cc" >&2; exit 2; }

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
bflags=(-O2 -march=x86-64-v3 -std=gnu11 -I "$repo/kernel/json")
proved=(s1_block entry escape utf8)

rm -rf "$work"
mkdir -p "$work"

# One kernel-object set per archive.  Duplicate global definitions across
# archives are harmless: the linker pulls the first definition and never
# extracts a later archive member for a symbol it already has.
kernel_set() {
  local dir=$1
  mkdir -p "$work/$dir"
  for f in "${proved[@]}"; do
    "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" -o "$work/$dir/$f.o"
  done
}

# build_flat <archive> <entry-name> <nopol-walk> <pol-walk> [extra-flags]
build_flat() {
  local dir=$1 entry=$2 nopol=$3 pol=$4
  local -a extra=()
  [ "$dir" = "s1" ] && extra=(-DFLAT_STAGE1_ONLY=1)
  [ $# -ge 5 ] && extra+=($5)
  kernel_set "$dir"
  "$cc" "${kflags[@]}" "${extra[@]}" \
      -DFLAT_ENTRY_NAME="$entry" -DFLAT_WALK_NOPOL="$nopol" \
      -DFLAT_WALK_POL="$pol" \
      -c "$repo/kernel/json/tape_flat.c" -o "$work/$dir/tape_flat.o"
}

# build_walk <archive> <walk-name> [flags...]
build_walk() {
  local dir=$1 name=$2
  shift 2
  "$cc" "${kflags[@]}" "$@" -DFLAT_WALK_NAME="$name" \
      -DFLAT_STAGE2_NAME="stage2_$name" \
      -c "$repo/kernel/json/tape_flat_walk.c" -o "$work/$dir/$name.o"
}

kernel_set measured
"$cc" "${kflags[@]}" -c "$repo/kernel/json/tape_native.c" \
    -o "$work/measured/tape_native.o"

# H: hoisted tests only.
build_flat h leanllvm_json_tape_flat_h llvm_flat_walk_h llvm_flat_walk_h
build_walk h llvm_flat_walk_h -DFLAT_SEP=0 -DFLAT_SKIP_EXPANDER=0 -DFLAT_POLICY=1

# R: H plus separator records written by the grammar.
build_flat r leanllvm_json_tape_flat_r llvm_flat_walk_r llvm_flat_walk_r
build_walk r llvm_flat_walk_r -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=0 -DFLAT_POLICY=1

# E: R plus the escape-free body delivered without the expander.
build_flat e leanllvm_json_tape_flat_e llvm_flat_walk_e llvm_flat_walk_e
build_walk e llvm_flat_walk_e -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=1

# F: E plus the policy sink chosen once per call (the flat producer).
build_flat f leanllvm_json_tape_flat llvm_flat_walk_nopol llvm_flat_walk_pol
build_walk f llvm_flat_walk_nopol -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0
build_walk f llvm_flat_walk_pol   -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=1

# NE: F with no body decoded.
build_flat ne leanllvm_json_tape_flat_ne llvm_flat_walk_ne llvm_flat_walk_ne
build_walk ne llvm_flat_walk_ne -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=0 -DFLAT_POLICY=0 \
    -DFLAT_ABLATE_EXPAND=1

# NS: F with no record stored.
build_flat ns leanllvm_json_tape_flat_ns llvm_flat_walk_ns llvm_flat_walk_ns
build_walk ns llvm_flat_walk_ns -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_ABLATE_STORE=1

# S1: staging, stage 1, UTF-8 and the prefilter only.  The walk names are
# unreachable; the H objects satisfy the reference if the compiler keeps it.
build_flat s1 leanllvm_json_tape_flat_s1 llvm_flat_walk_h llvm_flat_walk_h

# O: F with the escaped-body expander out of line (layout attribution).
build_flat o leanllvm_json_tape_flat_o llvm_flat_walk_onopol llvm_flat_walk_opol
build_walk o llvm_flat_walk_onopol -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_OUTLINE_EXPAND=1
build_walk o llvm_flat_walk_opol -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=1 \
    -DFLAT_OUTLINE_EXPAND=1

# V: F with the body validated from the escape list and not materialised.
build_flat v leanllvm_json_tape_flat_v llvm_flat_walk_vnopol llvm_flat_walk_vpol
build_walk v llvm_flat_walk_vnopol -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1
build_walk v llvm_flat_walk_vpol -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=1 \
    -DFLAT_VALIDATE_ONLY=1

# VU: V without the whole-document UTF-8 call (the stage-1 masks and the
# escape list still run).
build_flat vu leanllvm_json_tape_flat_vu llvm_flat_walk_vu llvm_flat_walk_vu \
    "-DFLAT_ABLATE_UTF8=1"
build_walk vu llvm_flat_walk_vu -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1

# VB: V with the escape-list body validation skipped and the cursor advanced.
build_flat vb leanllvm_json_tape_flat_vb llvm_flat_walk_vb llvm_flat_walk_vb
build_walk vb llvm_flat_walk_vb -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_BODYVALID=1

# VE: VB with the escape list not built.  VB - VE prices the list's build.
build_flat ve leanllvm_json_tape_flat_ve llvm_flat_walk_ve llvm_flat_walk_ve \
    "-DFLAT_ABLATE_ESCLIST=1"
build_walk ve llvm_flat_walk_ve -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_BODYVALID=1

# VI: VG with the classifier inlined and the entry words staged for one
# emitter call.
build_flat vi leanllvm_json_tape_flat_vi llvm_flat_walk_vi llvm_flat_walk_vi \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1"
build_walk vi llvm_flat_walk_vi -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1

# VT/VTI: VI with the body validator's simple-escape test and hex conversion
# driven by tables; VTI additionally lets the walk inline the validator.
build_flat vt leanllvm_json_tape_flat_vt llvm_flat_walk_vt llvm_flat_walk_vt \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1"
build_walk vt llvm_flat_walk_vt -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_BODYVAL_TABLE=1

# VA: VT plus the all-ASCII document skipping the UTF-8 call.
build_flat va leanllvm_json_tape_flat_va llvm_flat_walk_va llvm_flat_walk_va \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1 -DFLAT_ASCII_UTF8_SKIP=1"
build_walk va llvm_flat_walk_va -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_BODYVAL_TABLE=1

# VIU/VIB/VIE/VINS: the VI entry with one stage removed each, to price the
# escaped document's remaining terms on the candidate build.
build_flat viu leanllvm_json_tape_flat_viu llvm_flat_walk_viu llvm_flat_walk_viu \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_UTF8=1"
build_walk viu llvm_flat_walk_viu -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1

build_flat vib leanllvm_json_tape_flat_vib llvm_flat_walk_vib llvm_flat_walk_vib \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1"
build_walk vib llvm_flat_walk_vib -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_BODYVALID=1

build_flat vie leanllvm_json_tape_flat_vie llvm_flat_walk_vie llvm_flat_walk_vie \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_ESCLIST=1"
build_walk vie llvm_flat_walk_vie -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_BODYVALID=1

build_flat vins leanllvm_json_tape_flat_vins llvm_flat_walk_vins llvm_flat_walk_vins \
    "-DFLAT_ESCLIST_GATE=1 -DFLAT_INLINE_S1=1"
build_walk vins llvm_flat_walk_vins -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_STORE=1

# VG: V with a block's escape-list call skipped when the block has no control
# or backslash byte (the list would not change).
build_flat vg leanllvm_json_tape_flat_vg llvm_flat_walk_vg llvm_flat_walk_vg \
    "-DFLAT_ESCLIST_GATE=1"
build_walk vg llvm_flat_walk_vg -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1

# VNS: V with no record stored (string spans, separators and containers).
build_flat vns leanllvm_json_tape_flat_vns llvm_flat_walk_vns llvm_flat_walk_vns
build_walk vns llvm_flat_walk_vns -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_POLICY=0 \
    -DFLAT_VALIDATE_ONLY=1 -DFLAT_ABLATE_STORE=1

for d in measured h r e f ne ns s1 v o vu vb ve vns vg vi viu vib vie vins vt va; do
  ar rcs "$work/$d/libflat.a" "$work/$d"/*.o
done

"$cc" "${bflags[@]}" -c "$here/flat-bench.c" -o "$work/bench.o"
"$cc" "${bflags[@]}" -c "$here/flat-accept.c" -o "$work/accept.o"

rm -f "$bin" "$work/flat-accept"
"$cc" -o "$bin" "$work/bench.o" \
    "$work/measured/libflat.a" "$work/h/libflat.a" "$work/r/libflat.a" \
    "$work/e/libflat.a" "$work/f/libflat.a" "$work/ne/libflat.a" \
    "$work/ns/libflat.a" "$work/s1/libflat.a" "$work/v/libflat.a" \
    "$work/o/libflat.a" "$work/vu/libflat.a" "$work/vb/libflat.a" \
    "$work/ve/libflat.a" "$work/vns/libflat.a" "$work/vg/libflat.a" \
    "$work/vi/libflat.a" "$work/viu/libflat.a" "$work/vib/libflat.a" \
    "$work/vie/libflat.a" "$work/vins/libflat.a" "$work/vt/libflat.a" \
    "$work/va/libflat.a"
"$cc" -o "$work/flat-accept" "$work/accept.o" \
    "$work/measured/libflat.a" "$work/f/libflat.a" "$work/v/libflat.a"

printf '\n== build ==\n'
printf 'compiler: %s\n' "$("$cc" --version | head -1)"
printf 'kernel_flags: %s\n' "${kflags[*]}"
printf 'bench_flags: %s\n' "${bflags[*]}"
printf 'exe=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
printf 'accept_exe=%s sha256=%s\n' "$work/flat-accept" \
    "$(sha256sum "$work/flat-accept" | cut -d' ' -f1)"
for d in measured h r e f ne ns s1 v o vu vb ve vns vg vi viu vib vie vins vt va; do
  sha256sum "$work/$d/libflat.a" | cut -d' ' -f1 > "$work/$d/archive.sha256"
  printf '%s_archive sha256=%s\n' "$d" "$(cat "$work/$d/archive.sha256")"
done
printf '\n== objects ==\n'
sha256sum "$work"/{measured,h,r,e,f,ne,ns,s1,v,o,vu,vb,ve,vns,vg,vi,viu,vib,vie,vins,vt,va}/*.o
printf '\n== sources ==\n'
sha256sum "$repo/kernel/json/tape_native.c" "$repo/kernel/json/tape_walk.c" \
    "$repo/kernel/json/tape_flat.c" "$repo/kernel/json/tape_flat_walk.c" \
    "$repo/kernel/json/tape_flat.h" "$repo/kernel/json/s1_block.c" \
    "$repo/kernel/json/entry.c" "$repo/kernel/json/escape.c" \
    "$repo/kernel/json/utf8.c" "$here/flat-bench.c" "$here/flat-accept.c"
