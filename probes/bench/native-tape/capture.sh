#!/usr/bin/env bash
# capture.sh -- build the staging/record capture and run it.
#
#   nix develop -c bash probes/bench/native-tape/capture.sh [FILE...]
#
# With no FILE it runs the pinned fixture and the sixteen minimized refusal
# documents.  The kernel flags are `probes/bench/native-tape.sh`'s: both entries
# are compiled the way the shipped archive compiles them, with `FLAT_DUMP_IR`
# so `tape_flat.c` hands the staged stream to `capture.c`'s hook.  Nothing here
# touches the archive the Lean exe links; the capture is a separate build.
#
# The entry points are declared by `kernel/json/tape_flat.h` and
# `tape_dump_ir`'s consumer is this directory's `capture.c`.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
cc=${CC:-clang}
opt=${OPT:--O3}
work=$repo/.lake/build/native-tape-capture

command -v "$cc" >/dev/null 2>&1 || { echo "no $cc on PATH; run under nix develop" >&2; exit 2; }

files=("$@")
if [ ${#files[@]} -eq 0 ]; then
  files=("$here/fixture.json")
  for f in "$here"/../native-tape-errors/*.json; do files+=("$f"); done
fi

kflags=("$opt" -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")

rm -rf "$work"
mkdir -p "$work"

for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" -o "$work/$f.o"
done

# The certified entry: the shipped staging and the materialising walk.
"$cc" "${kflags[@]}" -DFLAT_DUMP_IR=1 \
  -c "$repo/kernel/json/tape_flat.c" -o "$work/tape_flat.o"

# The delivery entry: the inline classifier, no escape list, the all-ASCII UTF-8
# skip, and the validate-only walk.  Same record shape, wider acceptance.
"$cc" "${kflags[@]}" -DFLAT_DUMP_IR=1 \
  -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_delivery \
  -DFLAT_WALK_NOPOL=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_WALK_POL=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_ESCLIST=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -c "$repo/kernel/json/tape_flat.c" -o "$work/tape_flat_delivery.o"

walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1)
"$cc" "${kflags[@]}" "${walkflags[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 \
  -c "$repo/kernel/json/tape_flat_walk.c" -o "$work/walk_nopol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_pol -DFLAT_POLICY=1 \
  -c "$repo/kernel/json/tape_flat_walk.c" -o "$work/walk_pol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_VALIDATE_ONLY=1 \
  -DFLAT_NO_ESCLIST=1 -DFLAT_ABLATE_NUMVAL=1 \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_nopol -DFLAT_POLICY=0 \
  -c "$repo/kernel/json/tape_flat_walk.c" -o "$work/walk_delivery_nopol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_VALIDATE_ONLY=1 \
  -DFLAT_NO_ESCLIST=1 -DFLAT_ABLATE_NUMVAL=1 \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_pol -DFLAT_POLICY=1 \
  -c "$repo/kernel/json/tape_flat_walk.c" -o "$work/walk_delivery_pol.o"

"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I "$repo/kernel/json" \
  -c "$here/capture.c" -o "$work/capture.o"

"$cc" "${kflags[@]}" -o "$work/capture" "$work/capture.o" \
  "$work/tape_flat.o" "$work/tape_flat_delivery.o" \
  "$work/walk_nopol.o" "$work/walk_pol.o" \
  "$work/walk_delivery_nopol.o" "$work/walk_delivery_pol.o" \
  "$work/s1_block.o" "$work/entry.o" "$work/escape.o" "$work/utf8.o" \
  "$work/tape_native.o"

rel=()
for f in "${files[@]}"; do rel+=("$(realpath --relative-to="$repo" "$f")"); done

printf '# capture\n'
printf 'fixture sha256: %s\n' "$(sha256sum "$here/fixture.json" | cut -d' ' -f1)"
printf 'compiler: %s\n' "$("$cc" --version | head -1)"
cd "$repo"
"$work/capture" "${rel[@]}"
