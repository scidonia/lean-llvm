#!/usr/bin/env bash
# build.sh -- build the two-arm delivery extension.
#
#   nix develop -c bash probes/bench/python-delivery/build.sh
#
# Environment: CC (clang), PYTHON (python3), SRC (repository checkout),
# OUT (build directory, default: this directory's build/).
#
# The native tape archive is rebuilt here from `kernel/json` at the pinned
# commit's sources -- the same objects and flags as probes/bench/native-tape.sh
# -- so the measurement does not depend on another lane's .lake directory.  The
# yyjson object is rebuilt from the pinned 0.13.0 source tree the yyjson arm
# already verified, with the arm's flags plus -fPIC; LTO is attempted and its
# absence is recorded.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
src=${SRC:?set SRC to the repository checkout}
out=${OUT:-$here/build}
cc=${CC:-clang}
py=${PYTHON:-python3}

[ -f "$src/kernel/json/tape_flat.h" ] || { echo "build: no $src/kernel/json/tape_flat.h" >&2; exit 3; }
[ -d "$src/probes/bench/yyjson/build/yyjson-0.13.0/src" ] || {
  echo "build: no yyjson 0.13.0 source tree under $src/probes/bench/yyjson/build" >&2
  exit 3
}
command -v "$cc" >/dev/null || { echo "build: no $cc" >&2; exit 3; }
command -v "$py" >/dev/null || { echo "build: no $py" >&2; exit 3; }

kdir=$src/kernel/json
ydir=$src/probes/bench/yyjson/build/yyjson-0.13.0/src
mkdir -p "$out"

# Sources this extension depends on, at 5679958.  A mismatch is a different
# producer and stops the build rather than silently measuring it.
check_sum() {
  local want=$1 file=$2 actual
  actual=$(sha256sum "$file" | cut -d' ' -f1)
  [ "$actual" = "$want" ] || {
    echo "build: $file sha256 $actual != $want (not the pinned source)" >&2
    exit 3
  }
}
check_sum 892775bd5ddd5695ad34396968487da1347ba30c03519323a3908c9c42c3ef88 "$kdir/s1_block.c"
check_sum b28bc639385273fe14f61af6d5e0c1a19205a9f48e390893b23a53396213b49b "$kdir/entry.c"
check_sum 3dda2c9f5b926681a93ca135c11b3f7f584c52a9ad69dd37b41b7793a4820834 "$kdir/escape.c"
check_sum 382a933422f19c36e54f24f260af6ce9a347cea8763639d95e99d75b15221793 "$kdir/utf8.c"
check_sum b27ca8229b437ad85569f39312b993c85b789efd55264a42b1cdd9318083cb8a "$kdir/tape_native.c"
check_sum 04495d3f58eb7fc79c9bd8b8c9edb661633b912580fc9c9fcadd2eea21cc61c3 "$kdir/tape_flat.c"
check_sum 0fa8b34b1c6c9a36dd0e7c68c775f0c9cc7721a244e3179099b8440361687d0d "$kdir/tape_flat_walk.c"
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

# yyjson at the arm's flags.  -flto mirrors probes/bench/yyjson/build.sh; the
# extension links with it too, and a failure is recorded as a rebuild without.
yflags=(-std=c11 -O3 -DNDEBUG -Wall -Wextra -Werror -fPIC -I "$ydir")
link_mode=lto
"$cc" "${yflags[@]}" -flto -c "$ydir/yyjson.c" -o "$out/yyjson.o" || {
  echo "build: yyjson -flto object failed" >&2
  exit 3
}

extflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -fPIC -shared
          -I "$pinc" -I "$kdir" -I "$ydir")
if ! "$cc" "${extflags[@]}" -flto "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" -lm -o "$out/pdjson$ext" 2>"$out/link-lto.log"; then
  echo "build: -flto link failed; rebuilding yyjson and the extension without LTO" >&2
  link_mode=no-lto
  yflags=(-std=c11 -O3 -DNDEBUG -Wall -Wextra -Werror -fPIC -I "$ydir")
  "$cc" "${yflags[@]}" -c "$ydir/yyjson.c" -o "$out/yyjson.o"
  "$cc" "${extflags[@]}" "$here/pdjson.c" "$out/yyjson.o" \
      "$out/libnative_tape.a" -lm -o "$out/pdjson$ext"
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
  echo "archive_sha256=$(sha256sum "$out/libnative_tape.a" | cut -d' ' -f1)"
  echo "yyjson_o_sha256=$(sha256sum "$out/yyjson.o" | cut -d' ' -f1)"
  echo "module_sha256=$(sha256sum "$out/pdjson$ext" | cut -d' ' -f1)"
  echo "built_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "host=$(uname -srm)"
} | tee "$out/build-info.txt"

echo "build: $out/pdjson$ext"
