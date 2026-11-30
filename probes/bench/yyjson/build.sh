#!/usr/bin/env bash
# Build the yyjson structural arm.
#
#   CC=clang bash build.sh [--src DIR] [--out DIR]
#
# The tarball is pinned: yyjson 0.13.0 from
#   https://github.com/ibireme/yyjson/archive/refs/tags/0.13.0.tar.gz
# sha256 34e0f62a2bc11ab20d601e8ca1cc2b2079503aa45119a19133d89d19b94a0fae
#
# Flags: -O3 -flto -DNDEBUG (yyjson recommends a modern optimising compiler and
# documents no arm-specific flags).  LTO is used when the toolchain links it;
# otherwise the same sources are rebuilt without -flto and the fallback is
# recorded in build-info.txt.  A missing tarball is fetched from the pinned
# release URL and its sha256 is verified before extraction.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
version=0.13.0
tarball_sha=34e0f62a2bc11ab20d601e8ca1cc2b2079503aa45119a19133d89d19b94a0fae
cc=${CC:-clang}
opt=${OPT:--O3}
src=${SRC:-}
out=${OUT:-$here/build}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --src) src=${2:-}; shift 2 ;;
    --out) out=${2:-}; shift 2 ;;
    -h|--help) sed -n '2,18p' "$0"; exit 0 ;;
    *) echo "build.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done

mkdir -p "$out"

# Locate (and verify) the pinned source tree.
if [ -z "$src" ]; then
  if [ -d "$here/yyjson-$version" ]; then
    src=$here/yyjson-$version
  else
    tarball=$out/yyjson-$version.tar.gz
    if [ ! -f "$tarball" ]; then
      tarball=$here/yyjson-$version.tar.gz
    fi
    if [ ! -f "$tarball" ]; then
      echo "build.sh: fetching pinned tarball from the release URL" >&2
      curl -fsSL -o "$tarball" "https://github.com/ibireme/yyjson/archive/refs/tags/$version.tar.gz"
    fi
    actual=$(sha256sum "$tarball" | cut -d' ' -f1)
    [ "$actual" = "$tarball_sha" ] || { echo "build.sh: tarball sha256 $actual != $tarball_sha" >&2; exit 2; }
    tar -xzf "$tarball" -C "$out"
    src=$out/yyjson-$version
  fi
fi

[ -f "$src/src/yyjson.c" ] || { echo "build.sh: $src does not look like yyjson $version" >&2; exit 2; }

cc_version=$("$cc" --version | head -1)
common=(-std=c11 "$opt" -DNDEBUG -Wall -Wextra -Werror -I"$src/src")
define=(-DYYJSON_ARM_TARBALL_SHA256="\"$tarball_sha\"")

build_with() {
  local extra=$1 label=$2
  # `set -e` is suppressed for a function called from an `if` condition, so
  # every step is chained and the failure is returned explicitly.
  # shellcheck disable=SC2086
  "$cc" "${common[@]}" $extra -c "$src/src/yyjson.c" -o "$out/yyjson.o" &&
  # shellcheck disable=SC2086
  "$cc" "${common[@]}" $extra "${define[@]}" -c "$here/yyjson_arm.c" -o "$out/yyjson_arm.o" &&
  # shellcheck disable=SC2086
  "$cc" "${common[@]}" $extra "$out/yyjson_arm.o" "$out/yyjson.o" -o "$out/yyjson-arm" || return 1
  echo "$label"
}

link_mode=
if build_with "-flto" "lto" >/dev/null 2>"$out/lto.log"; then
  link_mode=lto
else
  echo "build.sh: -flto build failed; retrying without LTO (see $out/lto.log)" >&2
  link_mode=no-lto
  build_with "" "no-lto" >/dev/null
fi

flags="$opt -DNDEBUG -Wall -Wextra -Werror"
if [ "$link_mode" = lto ]; then flags="$flags -flto"; fi

{
  echo "yyjson_version=$version"
  echo "tarball=yyjson-$version.tar.gz"
  echo "tarball_url=https://github.com/ibireme/yyjson/archive/refs/tags/$version.tar.gz"
  echo "tarball_sha256=$tarball_sha"
  echo "compiler=$cc_version"
  echo "compiler_path=$(command -v "$cc")"
  echo "flags=$flags"
  echo "link_mode=$link_mode"
  echo "cmd_yyjson_o=$cc -std=c11 $flags -I$src/src -c $src/src/yyjson.c -o $out/yyjson.o"
  echo "cmd_arm_o=$cc -std=c11 $flags -I$src/src -DYYJSON_ARM_TARBALL_SHA256=\"$tarball_sha\" -c $here/yyjson_arm.c -o $out/yyjson_arm.o"
  echo "cmd_link=$cc -std=c11 $flags $out/yyjson_arm.o $out/yyjson.o -o $out/yyjson-arm"
  echo "source_yyjson_c_sha256=$(sha256sum "$src/src/yyjson.c" | cut -d' ' -f1)"
  echo "source_yyjson_h_sha256=$(sha256sum "$src/src/yyjson.h" | cut -d' ' -f1)"
  echo "source_arm_c_sha256=$(sha256sum "$here/yyjson_arm.c" | cut -d' ' -f1)"
  echo "object_yyjson_sha256=$(sha256sum "$out/yyjson.o" | cut -d' ' -f1)"
  echo "object_arm_sha256=$(sha256sum "$out/yyjson_arm.o" | cut -d' ' -f1)"
  echo "exe_sha256=$(sha256sum "$out/yyjson-arm" | cut -d' ' -f1)"
  echo "built_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "host=$(uname -srm)"
} | tee "$out/build-info.txt"

echo "build.sh: $out/yyjson-arm"
