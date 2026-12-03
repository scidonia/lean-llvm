#!/usr/bin/env bash
# Materialize and verify the frozen remeasurement corpus, "remeasure-2026-12".
#
#   nix develop -c bash probes/bench/heldout/run.sh [--out DIR] [--replace]
#
# The corpus is generated twice from fixed seeds into separate scratch
# directories, every document and the manifest are compared byte for byte, and
# the result is checked against the frozen manifest embedded in gen.py.  Only
# then is the corpus installed at DIR.  A directory that already holds the
# corpus is verified and left alone; --replace rewrites it from a fresh,
# verified generation.
#
# The corpus bytes are not tracked.  This script refuses to install inside the
# checkout, so a run cannot turn generated documents into repository files:
# gen.py and its frozen manifest are the tracked artifacts, and DIR is wherever
# the measurement half keeps the materialized bytes.
#
# Environment: PYTHON (default python3), HELDOUT_OUT (default DIR below).
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd -P)
gen=$here/gen.py
py=${PYTHON:-python3}
out=${HELDOUT_OUT:-$HOME/.cache/lean-llvm/heldout/remeasure-2026-12}
replace=0

usage() {
    printf '%s\n' \
        "usage: run.sh [--out DIR] [--replace]" \
        "" \
        "  --out DIR   install the corpus at DIR (default \$HELDOUT_OUT or" \
        "              \$HOME/.cache/lean-llvm/heldout/remeasure-2026-12)" \
        "  --replace   rewrite an existing DIR from a fresh verified generation"
}

while [ $# -gt 0 ]; do
    case $1 in
        --out)
            [ $# -ge 2 ] || { echo "run.sh: --out needs a directory" >&2; exit 2; }
            out=$2
            shift 2
            ;;
        --replace)
            replace=1
            shift
            ;;
        -h | --help)
            usage
            exit 0
            ;;
        *)
            echo "run.sh: unknown argument $1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

command -v "$py" >/dev/null 2>&1 || {
    echo "run.sh: $py is not on PATH" >&2
    exit 2
}

# Resolve (without requiring existence) and keep the corpus out of the tree.
out_abs=$(realpath -m -- "$out") || exit 2
case $out_abs in
    "$repo" | "$repo"/*)
        echo "run.sh: refusing to install inside the checkout: $out_abs" >&2
        echo "run.sh: the generated corpus is not tracked; choose a directory outside $repo" >&2
        exit 2
        ;;
esac

if [ -e "$out_abs" ] && [ "$replace" -eq 0 ]; then
    echo "PRESENT $out_abs"
    "$py" "$gen" --verify "$out_abs" || exit 2
    echo "run.sh: $out_abs already holds the frozen corpus; pass --replace to rewrite it"
    exit 0
fi

s1=$(mktemp -d) || exit 2
s2=$(mktemp -d) || { rm -rf "$s1"; exit 2; }
trap 'rm -rf "$s1" "$s2"' EXIT

"$py" "$gen" --out "$s1" || exit 2
"$py" "$gen" --out "$s2" || exit 2

# Two independent generations must agree document by document.
if ! diff -u <(ls "$s1") <(ls "$s2") >/dev/null; then
    echo "run.sh: the two generations wrote different file sets" >&2
    exit 2
fi
for f in "$s1"/*; do
    b=$(basename "$f")
    if ! cmp -s "$f" "$s2/$b"; then
        echo "run.sh: $b differs between the two generations" >&2
        exit 2
    fi
    printf 'SAME %s bytes=%s sha256=%s\n' \
        "$b" "$(stat -c %s "$f")" "$(sha256sum "$f" | cut -d' ' -f1)"
done

# The generation must match the frozen manifest in gen.py.
"$py" "$gen" --verify "$s1" || exit 2

if [ "$replace" -eq 1 ] && [ -e "$out_abs" ]; then
    rm -rf -- "$out_abs" || exit 2
fi
mkdir -p -- "$out_abs" || exit 2
cp -a -- "$s1"/. "$out_abs"/ || exit 2
"$py" "$gen" --verify "$out_abs" || exit 2
echo "MATERIALIZED $out_abs"
