#!/usr/bin/env bash
# build.sh -- build the simdjson summary adapter, its check driver, and (when
# Lean is present) the one-call Lean shim.
#
#   SIMDJSON_DEV=/nix/store/...-simdjson-5.0.5-dev \
#   SIMDJSON_LIB=/nix/store/...-simdjson-5.0.5 \
#   bash probes/bench/simdjson-adapter/build.sh
#
# Flags are the ones the JSON units were measured at.  Everything written goes
# under $OUT (default: this directory's build/).  The script prints the
# compiler, the simdjson header version, and the sha256 of each artifact.
#
# Environment: CXX (clang++), SIMDJSON_DEV, SIMDJSON_LIB, OUT,
# LEAN_INCLUDE (optional; builds the leanllvm_json_simdjson_* shim).
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:-$here/build}
dev=${SIMDJSON_DEV:?set SIMDJSON_DEV to the simdjson 5.0.5 dev output}
lib=${SIMDJSON_LIB:?set SIMDJSON_LIB to the simdjson 5.0.5 lib output}
cxx=${CXX:-clang++}
flags=(-O3 -march=x86-64-v3 -mpclmul -std=c++17
       -falign-loops=64 -falign-functions=64 -Wall -Wextra)

[ -f "$dev/include/simdjson.h" ] || {
  echo "build: absent $dev/include/simdjson.h" >&2
  exit 3
}
[ -f "$lib/lib/libsimdjson.so" ] || {
  echo "build: absent $lib/lib/libsimdjson.so" >&2
  exit 3
}
mkdir -p "$out"

printf 'compiler: %s\n' "$("$cxx" --version | head -1)"
printf 'simdjson: %s (%s)\n' \
  "$(sed -n 's/^#define SIMDJSON_VERSION "\(.*\)"/\1/p' "$dev/include/simdjson.h" | head -1)" \
  "$dev"

"$cxx" "${flags[@]}" -I"$dev/include" -I"$here" \
  -c "$here/ll_simdjson_summary.cc" -o "$out/ll_simdjson_summary.o"
ar rcs "$out/libll_simdjson_summary.a" "$out/ll_simdjson_summary.o"

"$cxx" "${flags[@]}" -I"$dev/include" -I"$here" \
  -o "$out/summary-check" "$here/summary-check.cc" \
  "$out/ll_simdjson_summary.o" -L"$lib/lib" -lsimdjson \
  -Wl,-rpath,"$lib/lib"

# The two timed modes and the runtime implementation name.  Same flags as the
# object the Lean shim links, so a row's cost is the archive's cost plus the
# driver's eigen-time only.
"$cxx" "${flags[@]}" -I"$dev/include" -I"$here" \
  -o "$out/digest-bench" "$here/digest-bench.cc" \
  "$out/ll_simdjson_summary.o" -L"$lib/lib" -lsimdjson \
  -Wl,-rpath,"$lib/lib"

# The Lean shim needs only lean.h; LEAN_INCLUDE names the Lean prefix's
# include directory (the directory containing lean/lean.h).
if [ -n "${LEAN_INCLUDE:-}" ]; then
  "$cxx" "${flags[@]}" -I"$dev/include" -I"$here" -I"$LEAN_INCLUDE" \
    -c "$here/ll_simdjson_lean.cc" -o "$out/ll_simdjson_lean.o"
  ar rcs "$out/libll_simdjson_lean.a" "$out/ll_simdjson_summary.o" \
    "$out/ll_simdjson_lean.o"
fi

printf '\nartifacts\n'
sha256sum "$out/ll_simdjson_summary.o" "$out/libll_simdjson_summary.a" \
  "$out/summary-check" "$out/digest-bench"
if [ -f "$out/ll_simdjson_lean.o" ]; then
  sha256sum "$out/ll_simdjson_lean.o" "$out/libll_simdjson_lean.a"
fi
