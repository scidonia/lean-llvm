#!/usr/bin/env bash
# deliver_check.sh -- build the delivery-tape comparator.
#
#   nix develop -c bash probes/bench/python-delivery/deliver_check.sh
#
# Links today's delivery entry (from OUT, the build under test) against the
# entry compiled from the base walk text at 6827648, over the same shared
# objects, and builds the checker.  OUT must hold a build.sh output.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
out=${OUT:?set OUT to a build.sh output}
cc=${CC:-clang}
kdir=$src/kernel/json
base_commit=${BASE_COMMIT:-6827648}
d=$out/check
mkdir -p "$d"

"$cc" --version >/dev/null

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$kdir")

git -C "$src" show "$base_commit:kernel/json/tape_flat_walk.c" \
    > "$d/base_tape_flat_walk.c"

dflags=(-DFLAT_DELIVER=1 -DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1
        -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0)
for pol in 0 1; do
  sfx=$([ "$pol" = 1 ] && echo pol || echo nopol)
  "$cc" "${kflags[@]}" "${dflags[@]}" \
    -DFLAT_WALK_NAME="base_walk_${sfx}" \
    -DFLAT_STAGE2_NAME="stage2_base_${sfx}" -DFLAT_POLICY="$pol" \
    -c "$d/base_tape_flat_walk.c" -o "$d/base_walk_${sfx}.o"
done
"$cc" "${kflags[@]}" -DFLAT_DELIVER=1 -DFLAT_INLINE_S1=1 \
  -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -DFLAT_ENTRY_NAME=leanllvm_json_tape_deliver_base \
  -DFLAT_WALK_NOPOL=base_walk_nopol -DFLAT_WALK_POL=base_walk_pol \
  -c "$kdir/tape_flat.c" -o "$d/base_entry.o"

"$cc" -O2 -std=gnu11 -I "$kdir" "$here/deliver_check.c" \
  "$out/libdeliver_tape.a" "$out/libnative_tape.a" \
  "$d/base_walk_nopol.o" "$d/base_walk_pol.o" "$d/base_entry.o" \
  -o "$d/deliver_check"
echo "deliver_check: $d/deliver_check"
