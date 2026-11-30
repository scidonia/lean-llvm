#!/usr/bin/env bash
# deliver_check_asan.sh -- the delivery comparator under AddressSanitizer.
#
#   nix develop -c bash probes/bench/python-delivery/deliver_check_asan.sh
#
# Compiles every object the two delivery entries and the checker touch with
# -fsanitize=address, so a record, arena or staging write past its buffer is
# named at the mutation that caused it.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
out=${OUT:?set OUT to a scratch directory}
cc=${CC:-clang}
kdir=$src/kernel/json
base_commit=${BASE_COMMIT:-6827648}
d=$out/check-asan
mkdir -p "$d"
git -C "$src" show "$base_commit:kernel/json/tape_flat_walk.c" \
    > "$d/base_tape_flat_walk.c"

a=(-O1 -g -fsanitize=address -fno-omit-frame-pointer -std=gnu11
    -march=x86-64-v3 -mpclmul -I "$kdir")

for f in s1_block entry escape utf8; do
  "$cc" "${a[@]}" -c "$kdir/$f.c" -o "$d/$f.o"
done
"$cc" "${a[@]}" -DFLAT_DELIVER=1 -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 \
  -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_ENTRY_NAME=leanllvm_json_tape_deliver \
  -DFLAT_WALK_NOPOL=leanllvm_json_walk_deliver_nopol \
  -DFLAT_WALK_POL=leanllvm_json_walk_deliver_pol \
  -c "$kdir/tape_flat.c" -o "$d/entry_new.o"
for pol in 0 1; do
  sfx=$([ "$pol" = 1 ] && echo pol || echo nopol)
  "$cc" "${a[@]}" -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=0 \
    -DFLAT_BODYVAL_TABLE=0 -DFLAT_DELIVER=1 -DTW_BODY_VECTOR_TAIL=1 \
    -DFLAT_WALK_NAME="leanllvm_json_walk_deliver_${sfx}" \
    -DFLAT_STAGE2_NAME="stage2_deliver_${sfx}" -DFLAT_POLICY="$pol" \
    -c "$kdir/tape_flat_walk.c" -o "$d/walk_new_${sfx}.o"
  "$cc" "${a[@]}" -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=0 \
    -DFLAT_BODYVAL_TABLE=0 -DFLAT_DELIVER=1 \
    -DFLAT_WALK_NAME="base_walk_${sfx}" \
    -DFLAT_STAGE2_NAME="stage2_base_${sfx}" -DFLAT_POLICY="$pol" \
    -c "$d/base_tape_flat_walk.c" -o "$d/walk_base_${sfx}.o"
done
"$cc" "${a[@]}" -DFLAT_DELIVER=1 -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 \
  -DFLAT_ASCII_UTF8_SKIP=1 \
  -DFLAT_ENTRY_NAME=leanllvm_json_tape_deliver_base \
  -DFLAT_WALK_NOPOL=base_walk_nopol -DFLAT_WALK_POL=base_walk_pol \
  -c "$kdir/tape_flat.c" -o "$d/entry_base.o"

"$cc" "${a[@]}" "$here/deliver_check.c" \
  "$d/entry_new.o" "$d/walk_new_nopol.o" "$d/walk_new_pol.o" \
  "$d/entry_base.o" "$d/walk_base_nopol.o" "$d/walk_base_pol.o" \
  "$d/s1_block.o" "$d/entry.o" "$d/escape.o" "$d/utf8.o" \
  -o "$d/deliver_check"
echo "deliver_check: $d/deliver_check"
