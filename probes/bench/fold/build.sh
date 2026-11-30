#!/usr/bin/env bash
# build.sh -- build the fold-only instrument.
#
#   nix develop -c bash probes/bench/fold/build.sh
#
# The kernel archive is the measured recipe (`probes/bench/native-tape.sh
# --lib-only`); the C reference fold is compiled with the same clang flags; the
# Lean exe is built with `CC=leanc`.  Every artifact's sha256 is printed so the
# timed exe can be tied to the bytes that produced it.
#
# The `leanllvm-json-fold-bench` target is appended to `lakefile.toml` when it
# is absent, so this instrument can be dropped into a checkout without editing
# the package file by hand.  Nothing else in the lakefile is touched.
#
# Environment: KERNEL_CC (clang), OPT (-O3), KERNEL_OPT.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=$repo/.lake/build/fold
bin=$repo/.lake/build/bin/leanllvm-json-fold-bench
lib=$repo/.lake/build/native-tape/libnative_tape.a
cc=${KERNEL_CC:-clang}
opt=${OPT:--O3}
kopt=${KERNEL_OPT:--O3}
mkdir -p "$work"

command -v "$cc" >/dev/null 2>&1 || { echo "SETUP: no $cc on PATH; run this under nix develop" >&2; exit 2; }
command -v leanc >/dev/null 2>&1 || { echo "SETUP: no leanc on PATH; run this under nix develop" >&2; exit 2; }
command -v lake >/dev/null 2>&1 || { echo "SETUP: no lake on PATH; run this under nix develop" >&2; exit 2; }

if ! grep -q 'name = "leanllvm-json-fold-bench"' "$repo/lakefile.toml"; then
  cat >> "$repo/lakefile.toml" <<'EOF'

# The fold-only instrument: the shipped fold, the unboxed variants and the C
# reference over one pre-parsed tape.  The C fold is built by
# probes/bench/fold/build.sh before the exe, since Lake does not treat
# moreLinkArgs as an input.
[[lean_exe]]
name = "leanllvm-json-fold-bench"
srcDir = "probes/bench"
root = "FoldBench"
moreLinkArgs = [".lake/build/fold/fold_ref.o", ".lake/build/native-tape/libnative_tape.a"]
EOF
fi

printf '# kernel archive: the measured recipe\n'
CC=$cc KERNEL_CC=$cc bash "$repo/probes/bench/native-tape.sh" --lib-only

printf '\n# the C reference fold\n'
leanflags=$(leanc --print-cflags)
"$cc" "$kopt" -march=x86-64-v3 -mpclmul -std=gnu11 \
    -falign-loops=64 -falign-functions=64 $leanflags \
    -c "$here/fold_ref.c" -o "$work/fold_ref.o"

printf '\n# link\n'
rm -f "$bin"
( cd "$repo" && CC=leanc lake build leanllvm-json-fold-bench )
[ -x "$bin" ] || { echo "SETUP: absent $bin" >&2; exit 2; }

printf '\nartifacts\n'
sha256sum "$lib" "$work/fold_ref.o" "$bin"
printf 'compiler_kernel=%s\n' "$("$cc" --version | head -1)"
printf 'compiler_lean_c=%s\n' "$(leanc --version 2>&1 | head -1)"
printf 'lean=%s\n' "$(lean --version)"
printf 'lakefile_sha256=%s\n' "$(sha256sum "$repo/lakefile.toml" | cut -d' ' -f1)"
printf 'fold_ref_c_sha256=%s\n' "$(sha256sum "$here/fold_ref.c" | cut -d' ' -f1)"
printf 'fold_variants_sha256=%s\n' \
    "$(sha256sum "$repo/LeanLLVM/JSON/StructuralFoldVariants.lean" | cut -d' ' -f1)"
printf 'foldbench_sha256=%s\n' "$(sha256sum "$repo/probes/bench/FoldBench.lean" | cut -d' ' -f1)"
