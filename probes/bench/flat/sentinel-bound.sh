#!/usr/bin/env bash
# sentinel-bound.sh -- the flat walk's end-of-input read under AddressSanitizer.
#
#   nix develop -c bash probes/bench/flat/sentinel-bound.sh
#
# Builds the shipped arm (FLAT_PADDED_BASE=0, the caller's document as the
# base) and the accept differential with -fsanitize=address.  Each document in
# sentinel-bound/ is copied into a heap block of exactly its length, so the
# walk's old load at `doc[n]` is a heap-buffer-overflow at whichever of the six
# states reaches the sentinel; the bounded walk refuses without a load there.
# A deliberately past-end read is the detector's control: it must be reported,
# so a clean run cannot mean the sanitizer was never active.
#
# WALK_SOURCE overrides the walk file, which is how the pre-bound text is run
# as the red control against the same counterexamples.
#
# Exit status: 0 when every counterexample is refused without a past-end read,
# 1 when one is not, 3 when the fixture or the build is not usable.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
cc=${CC:-clang}
work=${WORK:-$repo/.lake/build/sentinel-bound}
walk_src=${WALK_SOURCE:-$repo/kernel/json/tape_flat_walk.c}
corpus=$here/sentinel-bound

setup() { printf 'SETUP: %s\n' "$1" >&2; exit 3; }

command -v "$cc" >/dev/null 2>&1 || setup "no $cc on PATH; run this under nix develop"
[ -d "$corpus" ] || setup "absent: $corpus"
[ -f "$walk_src" ] || setup "absent: $walk_src"

docs=("$corpus"/*.json)
[ "${#docs[@]}" -gt 0 ] || setup "no counterexamples in $corpus"

kdir=$repo/kernel/json
a=(-O1 -g -fsanitize=address -fno-omit-frame-pointer -std=gnu11
    -march=x86-64-v3 -mpclmul -I "$kdir")

rm -rf "$work"
mkdir -p "$work" || setup "cannot create $work"

for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${a[@]}" -c "$kdir/$f.c" -o "$work/$f.o" ||
    setup "kernel/json/$f.c did not build"
done
"$cc" "${a[@]}" -c "$kdir/tape_flat.c" -o "$work/tape_flat.o" ||
  setup "kernel/json/tape_flat.c did not build"
walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=0
           -DFLAT_PADDED_BASE=0)
for pol in 0 1; do
  sfx=$([ "$pol" = 1 ] && echo pol || echo nopol)
  "$cc" "${a[@]}" "${walkflags[@]}" -DFLAT_POLICY="$pol" \
    -DFLAT_WALK_NAME="leanllvm_json_walk_flat_${sfx}" \
    -DFLAT_STAGE2_NAME="stage2_sentinel_${sfx}" \
    -c "$walk_src" -o "$work/walk_${sfx}.o" ||
    setup "$walk_src (policy $pol) did not build"
done
"$cc" "${a[@]}" "$here/sentinel_check.c" \
  "$work/tape_native.o" "$work/tape_flat.o" \
  "$work/walk_nopol.o" "$work/walk_pol.o" \
  "$work/s1_block.o" "$work/entry.o" "$work/escape.o" "$work/utf8.o" \
  -o "$work/sentinel_check" || setup "the checker did not link"

printf 'walk_source: %s sha256=%s\n' "$walk_src" \
  "$(sha256sum "$walk_src" | cut -d' ' -f1)"
printf 'checker: %s sha256=%s\n' "$work/sentinel_check" \
  "$(sha256sum "$work/sentinel_check" | cut -d' ' -f1)"

printf '[]' > "$work/valid.json"
"$work/sentinel_check" --accept "$work/valid.json" ||
  { printf 'FAIL: the acceptance control was refused\n' >&2; exit 1; }
# Each document reaches one end-of-input state; the reason is that state's.
# 2 is TAPE_REJECT_UNEXPECTED_BYTE, 11 EXPECTED_COLON, 12 EXPECTED_COMMA
# (kernel/json/tape_native.h).
for d in "${docs[@]}"; do
  case $(basename "$d") in
    missing-colon.json) reason=11 ;;
    array-missing-close.json|object-missing-close.json) reason=12 ;;
    *) reason=2 ;;
  esac
  "$work/sentinel_check" --reason "$reason" "$d" ||
    { printf 'FAIL: %s was not bounded with reason %s\n' "$d" "$reason" >&2
      exit 1; }
done

probe=$work/read-past.err
: > "$probe"
if "$work/sentinel_check" --read-past "${docs[0]}" 2>"$probe"; then
  printf 'FAIL: the past-end control returned, so the detector is inactive\n' >&2
  exit 1
fi
grep -q 'heap-buffer-overflow' "$probe" ||
  { printf 'FAIL: the past-end control did not name a heap-buffer-overflow\n' >&2
    cat "$probe" >&2
    exit 1; }

printf 'ok: %s counterexamples refused without a load at or past n; the past-end control was reported\n' \
  "${#docs[@]}"
