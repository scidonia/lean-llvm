#!/usr/bin/env bash
# build.sh -- build the three-arm delivery extension.
#
#   nix develop -c bash probes/bench/python-delivery/build.sh
#
# Environment: CC (clang), PYTHON (python3), SRC (repository checkout),
# OUT (build directory, default: this directory's build/).
# Optional: CERTIFIED_ARCHIVE_SHA256, the archived certified tape's expected
# sha256; when set, a mismatch stops the build (it proves the delivery guard
# did not alter the certified objects).
#
# The native tape archives are rebuilt here from `kernel/json` at the pinned
# commit's sources -- the same objects and flags as probes/bench/native-tape.sh
# -- so the measurement does not depend on another lane's .lake directory.  Two
# archives come out: `libnative_tape.a` holds the certified flat producer and
# its walks, and `libdeliver_tape.a` holds the delivery entry compiled from the
# same text with FLAT_DELIVER set.  The yyjson object is rebuilt from the
# pinned 0.13.0 source tree the yyjson arm already verified, with the arm's
# flags plus -fPIC; LTO is attempted and its absence is recorded.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
out=${OUT:-$here/build}
cc=${CC:-clang}
py=${PYTHON:-python3}

[ -f "$src/kernel/json/tape_flat.h" ] || { echo "build: no $src/kernel/json/tape_flat.h" >&2; exit 3; }
[ -f "$src/kernel/json/tape_deliver.h" ] || { echo "build: no $src/kernel/json/tape_deliver.h" >&2; exit 3; }
[ -d "$src/probes/bench/yyjson/build/yyjson-0.13.0/src" ] || {
  echo "build: no yyjson 0.13.0 source tree under $src/probes/bench/yyjson/build" >&2
  exit 3
}
command -v "$cc" >/dev/null || { echo "build: no $cc" >&2; exit 3; }
command -v "$py" >/dev/null || { echo "build: no $py" >&2; exit 3; }

kdir=$src/kernel/json
ydir=$src/probes/bench/yyjson/build/yyjson-0.13.0/src
mkdir -p "$out"

# Sources this extension depends on.  A mismatch is a different producer and
# stops the build rather than silently measuring it.
check_sum() {
  local want=$1 file=$2 actual
  actual=$(sha256sum "$file" | cut -d' ' -f1)
  [ "$actual" = "$want" ] || {
    echo "build: $file sha256 $actual != $want (not the pinned source)" >&2
    exit 3
  }
}
check_sum 892775bd5ddd5695ad34396968487da1347ba30c03519323a3908c9c42c3ef88 "$kdir/s1_block.c"
check_sum 91cf17437c104a52d310067afd62ffa71a28848cb2370be304e6cded6af6e2d0 "$kdir/entry.c"
check_sum 3dda2c9f5b926681a93ca135c11b3f7f584c52a9ad69dd37b41b7793a4820834 "$kdir/escape.c"
check_sum 382a933422f19c36e54f24f260af6ce9a347cea8763639d95e99d75b15221793 "$kdir/utf8.c"
check_sum b27ca8229b437ad85569f39312b993c85b789efd55264a42b1cdd9318083cb8a "$kdir/tape_native.c"
check_sum e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016 "$kdir/tape_flat.c"
check_sum 67375b89f5bffb1998c8f7c3095b92b1af3a93798b493a24c4c9c1de47d58601 "$kdir/tape_flat_walk.c"
check_sum 02cb5f76a362ed0e8cf279d136d595fbf191620767a09c10a3a4c1e49a689aa6 "$kdir/tape_deliver.h"
check_sum d2d58ef0a3b2267862dc363832c4f3185fd375aea933d5d3419d1a940d6ece2e "$ydir/yyjson.c"
check_sum ef803cda5c06b8962face6dfa39c3284b3bcf3e73f4d7317664690cc779679ca "$ydir/yyjson.h"

pinc=$("$py" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
ext=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')

printf 'compiler: %s\n' "$("$cc" --version | head -1)"
printf 'python: %s\n' "$("$py" -c 'import platform,sys; print(platform.python_implementation(), platform.python_version(), sys.executable)')"
printf 'python include: %s\n' "$pinc"
printf 'ext suffix: %s\n' "$ext"

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$kdir")

# The endpoint's producer configuration: validate bodies from the stage-1
# escape list without materialising them.  The tape carries spans, and this
# binding decodes the strings it delivers, so a decoded body produced by the
# producer would be discarded work.  Records and outcome words are identical
# either way; the differential is the verification step.
flat_validate=${FLAT_VALIDATE:-1}

objs=()
for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${kflags[@]}" -c "$kdir/$f.c" -o "$out/$f.o"
  objs+=("$out/$f.o")
done
"$cc" "${kflags[@]}" -DFLAT_INLINE_S1="$flat_validate" \
  -DFLAT_ESCLIST_GATE="$flat_validate" \
  -DFLAT_ASCII_UTF8_SKIP="$flat_validate" \
  -c "$kdir/tape_flat.c" -o "$out/tape_flat.o"
objs+=("$out/tape_flat.o")
walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1
           -DFLAT_VALIDATE_ONLY="$flat_validate"
           -DFLAT_BODYVAL_TABLE="$flat_validate")
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 \
  -c "$kdir/tape_flat_walk.c" -o "$out/tape_flat_walk_nopol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_pol -DFLAT_POLICY=1 \
  -c "$kdir/tape_flat_walk.c" -o "$out/tape_flat_walk_pol.o"
objs+=("$out/tape_flat_walk_nopol.o" "$out/tape_flat_walk_pol.o")
ar rcs "$out/libnative_tape.a" "${objs[@]}"

if [ -n "${CERTIFIED_ARCHIVE_SHA256:-}" ]; then
  have=$(sha256sum "$out/libnative_tape.a" | cut -d' ' -f1)
  [ "$have" = "$CERTIFIED_ARCHIVE_SHA256" ] || {
    echo "build: certified archive $have != $CERTIFIED_ARCHIVE_SHA256;" \
         "the delivery guard changed the certified objects" >&2
    exit 3
  }
  echo "certified archive matches $CERTIFIED_ARCHIVE_SHA256"
fi

# The delivery entry: the same staging and walk text with FLAT_DELIVER set, so
# the records withhold separators and tag numbers by type.  It is a separate
# entry and a separate archive; the certified one above is untouched.
"$cc" "${kflags[@]}" -DFLAT_DELIVER=1 -DFLAT_INLINE_S1="$flat_validate" \
  -DFLAT_ESCLIST_GATE="$flat_validate" \
  -DFLAT_ASCII_UTF8_SKIP="$flat_validate" \
  -DFLAT_ENTRY_NAME=leanllvm_json_tape_deliver \
  -DFLAT_WALK_NOPOL=leanllvm_json_walk_deliver_nopol \
  -DFLAT_WALK_POL=leanllvm_json_walk_deliver_pol \
  -c "$kdir/tape_flat.c" -o "$out/tape_deliver.o"
dobjs=("$out/tape_deliver.o")
# The delivery walk materialises escaped bodies into the caller's arena and
# carries converted numbers; it is not the validate-only walk.
dwalkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1
            -DFLAT_VALIDATE_ONLY=0 -DFLAT_BODYVAL_TABLE=0 -DTW_BODY_VECTOR_TAIL=1)
if [ "${FAST_CARRY:-1}" != 1 ]; then
  dwalkflags+=(-DFLAT_FAST_CARRY="${FAST_CARRY}")
  echo "build: carried-number word path FAST_CARRY=${FAST_CARRY} (diagnostic)"
fi
if [ "${NUM_EL:-0}" = 1 ]; then
  dwalkflags+=(-DFLAT_NUM_EL=1)
  echo "build: Eisel-Lemire decimal tier enabled (diagnostic)"
fi
if [ "${NUMVAL_ABLATE:-0}" = 1 ]; then
  dwalkflags+=(-DFLAT_ABLATE_NUMVAL=1)
  echo "build: number lexemes not validated or converted (diagnostic)"
fi
numstats=()
if [ "${NUM_STATS:-0}" = 1 ]; then
  dwalkflags+=(-DFLAT_NUM_STATS=1)
  numstats=(-DPDJSON_NUM_STATS=1)
  echo "build: carried-number counters enabled (diagnostic)"
fi
"$cc" "${kflags[@]}" "${dwalkflags[@]}" -DFLAT_DELIVER=1 \
  -DFLAT_WALK_NAME=leanllvm_json_walk_deliver_nopol \
  -DFLAT_STAGE2_NAME=stage2_deliver_nopol -DFLAT_POLICY=0 \
  -c "$kdir/tape_flat_walk.c" -o "$out/tape_deliver_walk_nopol.o"
"$cc" "${kflags[@]}" "${dwalkflags[@]}" -DFLAT_DELIVER=1 \
  -DFLAT_WALK_NAME=leanllvm_json_walk_deliver_pol \
  -DFLAT_STAGE2_NAME=stage2_deliver_pol -DFLAT_POLICY=1 \
  -c "$kdir/tape_flat_walk.c" -o "$out/tape_deliver_walk_pol.o"
dobjs+=("$out/tape_deliver_walk_nopol.o" "$out/tape_deliver_walk_pol.o")
ar rcs "$out/libdeliver_tape.a" "${dobjs[@]}"

# yyjson at the arm's flags.  -flto mirrors probes/bench/yyjson/build.sh; the
# extension links with it too, and a failure is recorded as a rebuild without.
yflags=(-std=c11 -O3 -DNDEBUG -Wall -Wextra -Werror -fPIC -I "$ydir")
link_mode=lto
"$cc" "${yflags[@]}" -flto -c "$ydir/yyjson.c" -o "$out/yyjson.o" || {
  echo "build: yyjson -flto object failed" >&2
  exit 3
}

extflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -fPIC -shared
          -I "$pinc" -I "$kdir" -I "$ydir" "${numstats[@]}")
if ! "$cc" "${extflags[@]}" -flto "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" "$out/libdeliver_tape.a" -lm \
      -o "$out/pdjson$ext" 2>"$out/link-lto.log"; then
  echo "build: -flto link failed; rebuilding yyjson and the extension without LTO" >&2
  link_mode=no-lto
  yflags=(-std=c11 -O3 -DNDEBUG -Wall -Wextra -Werror -fPIC -I "$ydir")
  "$cc" "${yflags[@]}" -c "$ydir/yyjson.c" -o "$out/yyjson.o"
  "$cc" "${extflags[@]}" "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" "$out/libdeliver_tape.a" -lm \
      -o "$out/pdjson$ext"
fi

# Optional diagnostic module: rebuild the delivery entry with
# FLAT_ABLATE_CARRY set, so a run prices the conversion separately from the
# allocation.  1 carries a constant scalar (allocation kept), 2 delivers null
# for every number (no conversion, no allocation).  It goes to its own
# directory because the module name stays `pdjson`; runs against it must be
# labelled with driver.py's --ablate-label.
if [ -n "${TAPE_CARRY_ABLATE:-}" ]; then
  av=$TAPE_CARRY_ABLATE
  aout="$out-ablate-$av"
  mkdir -p "$aout"
  aflags=(-DFLAT_DELIVER=1 -DFLAT_ABLATE_CARRY="$av" -DFLAT_FAST_CARRY=0)
  "$cc" "${kflags[@]}" "${aflags[@]}" -DFLAT_INLINE_S1="$flat_validate" \
    -DFLAT_ESCLIST_GATE="$flat_validate" \
    -DFLAT_ASCII_UTF8_SKIP="$flat_validate" \
    -DFLAT_ENTRY_NAME=leanllvm_json_tape_deliver \
    -DFLAT_WALK_NOPOL=leanllvm_json_walk_deliver_nopol \
    -DFLAT_WALK_POL=leanllvm_json_walk_deliver_pol \
    -c "$kdir/tape_flat.c" -o "$aout/tape_deliver.o"
  "$cc" "${kflags[@]}" "${dwalkflags[@]}" "${aflags[@]}" \
    -DFLAT_WALK_NAME=leanllvm_json_walk_deliver_nopol \
    -DFLAT_STAGE2_NAME=stage2_deliver_nopol -DFLAT_POLICY=0 \
    -c "$kdir/tape_flat_walk.c" -o "$aout/tape_deliver_walk_nopol.o"
  "$cc" "${kflags[@]}" "${dwalkflags[@]}" "${aflags[@]}" \
    -DFLAT_WALK_NAME=leanllvm_json_walk_deliver_pol \
    -DFLAT_STAGE2_NAME=stage2_deliver_pol -DFLAT_POLICY=1 \
    -c "$kdir/tape_flat_walk.c" -o "$aout/tape_deliver_walk_pol.o"
  ar rcs "$aout/libdeliver_tape.a" "$aout/tape_deliver.o" \
    "$aout/tape_deliver_walk_nopol.o" "$aout/tape_deliver_walk_pol.o"
  if [ "$link_mode" = lto ]; then
    "$cc" "${extflags[@]}" -flto "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" "$aout/libdeliver_tape.a" -lm \
      -o "$aout/pdjson$ext"
  else
    "$cc" "${extflags[@]}" "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" "$aout/libdeliver_tape.a" -lm \
      -o "$aout/pdjson$ext"
  fi
  echo "ablate: $aout/pdjson$ext (TAPE_CARRY_ABLATE=$av)"
fi

{
  echo "yyjson_version=0.13.0"
  echo "compiler=$("$cc" --version | head -1)"
  echo "compiler_path=$(command -v "$cc")"
  echo "python=$("$py" -VV | tr '\n' ' ')"
  echo "python_executable=$("$py" -c 'import sys; print(sys.executable)')"
  echo "ext_suffix=$ext"
  echo "kernel_flags=${kflags[*]}"
  echo "flat_validate=$flat_validate"
  echo "yyjson_flags=${yflags[*]}"
  echo "yyjson_link=$link_mode"
  echo "source_yyjson_c_sha256=$(sha256sum "$ydir/yyjson.c" | cut -d' ' -f1)"
  echo "source_yyjson_h_sha256=$(sha256sum "$ydir/yyjson.h" | cut -d' ' -f1)"
  echo "source_pdjson_c_sha256=$(sha256sum "$here/pdjson.c" | cut -d' ' -f1)"
  echo "source_tape_flat_c_sha256=$(sha256sum "$kdir/tape_flat.c" | cut -d' ' -f1)"
  echo "source_tape_flat_walk_c_sha256=$(sha256sum "$kdir/tape_flat_walk.c" | cut -d' ' -f1)"
  echo "source_tape_deliver_h_sha256=$(sha256sum "$kdir/tape_deliver.h" | cut -d' ' -f1)"
  echo "archive_sha256=$(sha256sum "$out/libnative_tape.a" | cut -d' ' -f1)"
  echo "deliver_archive_sha256=$(sha256sum "$out/libdeliver_tape.a" | cut -d' ' -f1)"
  echo "deliver_number_int_tag=9"
  echo "deliver_number_float_tag=13"
  echo "deliver_number_bigint_tag=11"
  echo "deliver_string_source_tag=10"
  echo "deliver_string_arena_tag=12"
  echo "deliver_number_record_words=2"
  echo "deliver_arena_bytes=n+64"
  echo "deliver_separator_records=0"
  echo "yyjson_o_sha256=$(sha256sum "$out/yyjson.o" | cut -d' ' -f1)"
  echo "module_sha256=$(sha256sum "$out/pdjson$ext" | cut -d' ' -f1)"
  echo "fast_carry=${FAST_CARRY:-1}"
  echo "num_el=${NUM_EL:-0}"
  echo "tape_carry_ablate=${TAPE_CARRY_ABLATE:-0}"
  if [ -n "${TAPE_CARRY_ABLATE:-}" ]; then
    echo "ablate_module_sha256=$(sha256sum "$out-ablate-$TAPE_CARRY_ABLATE/pdjson$ext" | cut -d' ' -f1)"
  fi
  echo "built_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "host=$(uname -srm)"
} | tee "$out/build-info.txt"

echo "build: $out/pdjson$ext"
