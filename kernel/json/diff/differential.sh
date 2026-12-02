#!/usr/bin/env bash
# The differential baseline: packed records and public errors, same host.
#
#   nix develop --offline -c bash kernel/json/diff/differential.sh
#   LAKE_OVERRIDES=/path/to/overrides.json bash kernel/json/diff/differential.sh
#   EXTRA_OBJS=/path/to/zigwalk.o bash kernel/json/diff/differential.sh
#
# The run generates the differential corpus twice (deterministically), refuses
# to continue if the two generations differ, rechecks every document's size and
# sha256 against its manifest, builds the native archive from the base tree,
# runs the public Lean entry over the frozen and generated manifests, then runs
# the C driver over the same manifests and compares:
#
#   flat vs committed   status equal; on acceptance every ordered
#                       (kind,start,stop) record equal; on refusal a word
#                       difference is a DIAG row, never a failure
#   zig vs flat         exact equality of every word and record (weak symbol
#                       present only when EXTRA_OBJS supplies it)
#   flat vs golden      status 0 exactly when the public entry is ok; accepted
#                       records equal; refusal class equals the public class
#   golden vs expectation  `accept` requires ok; `refuse` requires the named
#                       Reject constructor or limit class; `record` unchecked
#   delegation          the flat entry's outcome equals the committed entry's
#                       exactly, including records
#
# Row schema (tab separated): OUT/REC/RECORD/DIGEST/DIAG/DELEG from
# tape_words.c, PUB/PREC/PDIGEST from PublicGolden.lean.  `RECORD
# doc=<d> golden=<observation>` echoes the public observation of a
# `record`-class document: `ok`, `invalid`, `inputTooLong`, `depthExceeded`,
# `outOfCapacity`, or `error`.  Its verdict is not compared; the driver
# returns before the accept/refuse expectation check.  Documents above 4096
# bytes keep their exact ordered comparison in-process and print one FNV-1a 64
# digest over the (kind,start,stop) triples instead of one row per record.
#
# Environment: CC (clang), FLAT_VALIDATE (default 1), LAKE_OVERRIDES (a lake
# `--packages` manifest for an installation whose packages live outside the
# repository), EXTRA_OBJS (whitespace-separated objects appended to both link
# lines), CPU (unused by this script; every work is deterministic).
#
# Exit: 0 every comparison holds; 1 a comparison failed; 2 corpus, provenance
# or setup fault; 3 build or link fault.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=${REPO:-$(cd "$here/../../.." && pwd)}
work=$repo/.lake/build/json-diff
libdir=$repo/.lake/build/native-tape
archive=$libdir/libnative_tape.a
corpus=$repo/probes/bench/flat/corpus
refusals=$corpus/refusals
cc=${CC:-clang}
flat_validate=${FLAT_VALIDATE:-1}
extra_objs=${EXTRA_OBJS:-}
prov=$work/provenance.txt
rc=0

die_setup() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }
die_build() { printf 'BUILD: %s\n' "$*" >&2; exit 3; }

command -v "$cc" >/dev/null 2>&1 || die_setup "no $cc on PATH"
command -v leanc >/dev/null 2>&1 || die_setup "no leanc on PATH"
command -v lake >/dev/null 2>&1 || die_setup "no lake on PATH"
command -v python3 >/dev/null 2>&1 || die_setup "no python3 on PATH"

mkdir -p "$work" "$libdir" || die_setup "cannot create $work"

# One harness at a time.  See baseline.sh: native-tape.sh removes the directory
# that holds the plan's .lock, so the authoritative lock is the parent file.
if command -v flock >/dev/null 2>&1; then
    exec 9>"$repo/.lake/build/json-harness.lock"
    flock -n 9 || die_setup "another JSON harness run holds the lock"
fi
mkdir -p "$libdir"
if command -v flock >/dev/null 2>&1; then
    exec 8>"$libdir/.lock"
    flock -n 8 || die_setup "another JSON harness run holds $libdir/.lock"
fi
rm -rf "$work"
mkdir -p "$work" || die_setup "cannot create $work"

prov_line() { printf 'PROV\t%s=%s\n' "$1" "$2" | tee -a "$prov"; }

# --- frozen corpus check ---------------------------------------------------

[ -f "$corpus/manifest.tsv" ] || die_setup "absent: $corpus/manifest.tsv"
[ -f "$refusals/refusals.tsv" ] || die_setup "absent: $refusals/refusals.tsv"
corpus_sha=$(sha256sum "$corpus/manifest.tsv" | cut -d' ' -f1)
refusals_sha=$(sha256sum "$refusals/refusals.tsv" | cut -d' ' -f1)

frozen=$work/frozen
mkdir -p "$frozen" "$work/corpus-a" "$work/corpus-b"

valid_names=$work/valid-names.txt
: > "$valid_names"
while IFS=$'\t' read -r name bytes sha tags digest; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    p=$corpus/$name
    [ -f "$p" ] || die_setup "absent frozen document: $p"
    got_bytes=$(wc -c < "$p")
    got_sha=$(sha256sum "$p" | cut -d' ' -f1)
    [ "$got_bytes" -eq "$bytes" ] || die_setup "size mismatch: $p"
    [ "$got_sha" = "$sha" ] || die_setup "sha256 mismatch: $p"
    printf '%s\n' "$name" >> "$valid_names"
done < "$corpus/manifest.tsv"
find "$corpus" -maxdepth 1 -type f -name '*.json' -printf '%f\n' | sort > "$work/valid-actual.txt"
sort "$valid_names" > "$work/valid-expected.txt"
cmp -s "$work/valid-expected.txt" "$work/valid-actual.txt" ||
    die_setup "the frozen corpus directory has an extra or missing document"

ref_names=$work/refusal-names.txt
: > "$ref_names"
while IFS=$'\t' read -r name expected class; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    [ -f "$refusals/$name" ] || die_setup "absent refusal document: $refusals/$name"
    printf '%s\t%s\t%s\n' "$name" "$expected" "$class" >> "$ref_names"
done < "$refusals/refusals.tsv"
find "$refusals" -maxdepth 1 -type f -name '*.json' -printf '%f\n' | sort > "$work/refusal-actual.txt"
cut -f1 "$ref_names" | sort > "$work/refusal-expected.txt"
cmp -s "$work/refusal-expected.txt" "$work/refusal-actual.txt" ||
    die_setup "the refusal corpus directory has an extra or missing document"

# One manifest over the frozen documents, copied so every driver resolves a
# name relative to its manifest's directory.
{
    printf 'name\tbytes\tsha256\tclass\texpect\treason\n'
    while IFS= read -r name; do
        [ -n "$name" ] || continue
        cp "$corpus/$name" "$frozen/$name"
        printf '%s\t%s\t%s\tvalid\taccept\t-\n' "$name" \
            "$(wc -c < "$corpus/$name")" \
            "$(sha256sum "$corpus/$name" | cut -d' ' -f1)"
    done < "$valid_names"
    while IFS=$'\t' read -r name expected class; do
        [ -n "$name" ] || continue
        cp "$refusals/$name" "$frozen/$name"
        printf '%s\t%s\t%s\t%s\t%s\t-\n' "$name" \
            "$(wc -c < "$refusals/$name")" \
            "$(sha256sum "$refusals/$name" | cut -d' ' -f1)" "$class" "$expected"
    done < "$ref_names"
} > "$frozen/manifest.tsv"

# --- generated corpus, generated twice -------------------------------------

python3 "$repo/kernel/json/diff/gen.py" "$work/corpus-a" > "$work/manifest-a.sha" ||
    die_setup "the generator failed on corpus-a"
python3 "$repo/kernel/json/diff/gen.py" "$work/corpus-b" > "$work/manifest-b.sha" ||
    die_setup "the generator failed on corpus-b"
cmp -s "$work/manifest-a.sha" "$work/manifest-b.sha" ||
    die_setup "the two generations have different manifest digests"
diff -r "$work/corpus-a" "$work/corpus-b" > "$work/generation.diff" 2>&1 ||
    { cat "$work/generation.diff" >&2; die_setup "the two generations differ"; }

# Every generated document's size and sha256 must match its manifest before any
# driver runs, and the manifest must name every document.
gen_names=$work/gen-names.txt
: > "$gen_names"
while IFS=$'\t' read -r name bytes sha class expect reason; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    p=$work/corpus-a/$name
    [ -f "$p" ] || die_setup "absent generated document: $p"
    got_bytes=$(wc -c < "$p")
    got_sha=$(sha256sum "$p" | cut -d' ' -f1)
    [ "$got_bytes" -eq "$bytes" ] || die_setup "generated size mismatch: $p"
    [ "$got_sha" = "$sha" ] || die_setup "generated sha256 mismatch: $p"
    printf '%s\n' "$name" >> "$gen_names"
done < "$work/corpus-a/manifest.tsv"
( cd "$work/corpus-a" && find . -type f -printf '%P\n' |
    grep -v -x 'manifest.tsv' | grep -v -x 'delegation.tsv' | sort ) > "$work/gen-actual.txt"
sort "$gen_names" > "$work/gen-expected.txt"
cmp -s "$work/gen-expected.txt" "$work/gen-actual.txt" ||
    die_setup "the generated directory has an extra or missing document"

# --- provenance: the environment is the one the build sees -----------------

cc_path=$(command -v "$cc")
cc_version=$("$cc" --version | head -1)
leanc_path=$(command -v leanc)
leanc_version=$(leanc --version | head -1 || true)
lake_path=$(command -v lake)
lake_version=$(lake --version | head -1 || true)
python_path=$(command -v python3)
python3_version=$(python3 --version | head -1 || true)
lean_path=$(command -v lean || true)
lean_version=$(lean --version | head -1 || true)
taskset_path=$(command -v taskset || true)
uname_srm=$(uname -srm)
cpu_model=$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)
nproc=$(nproc 2>/dev/null || printf 'unknown')
host_digest=$(printf '%s\n%s\n%s\n' "$uname_srm" "$cpu_model" "$nproc" | sha256sum | cut -d' ' -f1)
base_commit=$(cd "$repo" && git rev-parse HEAD 2>/dev/null || printf 'unknown')
dirty_files=$(cd "$repo" && git status --porcelain 2>/dev/null | wc -l)
# The archive must be built from HEAD's tape_abi.c, or from that file with
# only the documented compile-time TAPE_ABI_ZIG producer selection applied.
# The classifier strips comments and whitespace, removes the default block,
# the selection block and the Zig producer's forward declaration exactly once
# each, rewrites the call site's TAPE_ABI_ENTRY back to the C producer, and
# requires the remainder to equal HEAD.  Any other difference is a setup
# fault; a flipped default or a duplicated block is not the selection.
tape_abi_src=$repo/kernel/json/tape_abi.c
tape_abi_head=$work/tape_abi_head.c
( cd "$repo" && git show HEAD:kernel/json/tape_abi.c ) > "$tape_abi_head" 2>/dev/null ||
    die_setup "cannot read HEAD:kernel/json/tape_abi.c"
tape_abi=$(sha256sum "$tape_abi_src" | cut -d' ' -f1)
tape_abi_delta=
if ! python3 - "$tape_abi_head" "$tape_abi_src" \
        > "$work/tape_abi_delta.txt" 2> "$work/tape_abi_delta.err" <<'PY'
import hashlib
import re
import sys

head_path, work_path = sys.argv[1], sys.argv[2]
head_raw = open(head_path, 'rb').read()
work_raw = open(work_path, 'rb').read()


def normalize(text):
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
    text = re.sub(r'//[^\n]*', ' ', text)
    return re.sub(r'\s+', ' ', text).strip()


def region(a, b):
    n = min(len(a), len(b))
    i = 0
    while i < n and a[i] == b[i]:
        i += 1
    lo = max(0, i - 40)
    return ('first difference at normalized offset %d\n'
            '  worktree: ...%s...\n'
            '  HEAD:     ...%s...' % (i, a[lo:i + 80], b[lo:i + 80]))


head = normalize(head_raw.decode('utf-8'))
report = ['head_sha256 ' + hashlib.sha256(head_raw).hexdigest(),
          'worktree_sha256 ' + hashlib.sha256(work_raw).hexdigest()]

declaration = r'uint64_t\s+leanllvm_json_tape_flat_zig\s*\([^;]*\)\s*;'
default_block = '#ifndef TAPE_ABI_ZIG #define TAPE_ABI_ZIG 0 #endif'
selection_block = ('#if TAPE_ABI_ZIG #define TAPE_ABI_ENTRY '
                   'leanllvm_json_tape_flat_zig #else #define TAPE_ABI_ENTRY '
                   'leanllvm_json_tape_flat #endif')

if work_raw == head_raw:
    delta = 'none'
else:
    work = normalize(work_raw.decode('utf-8'))
    problems = []
    for label, count in (
            ('forward declaration', len(re.findall(declaration, work))),
            ('default block', work.count(default_block)),
            ('selection block', work.count(selection_block))):
        if count != 1:
            problems.append('%s occurs %d times in the worktree file, expected once'
                            % (label, count))
    result = work
    if not problems:
        result = re.sub(declaration, ' ', result, count=1)
        result = result.replace(default_block, ' ', 1)
        result = result.replace(selection_block, ' ', 1)
        callsites = result.count('TAPE_ABI_ENTRY')
        if callsites != 1:
            problems.append('TAPE_ABI_ENTRY occurs %d times outside the selection '
                            'block, expected once at the call site' % callsites)
        else:
            result = result.replace('TAPE_ABI_ENTRY', 'leanllvm_json_tape_flat')
        result = re.sub(r'\s+', ' ', result).strip()
    if problems or result != head:
        report.append('delta reject')
        report.extend('  ' + p for p in problems)
        if not problems:
            problems.append('normalized text still differs from HEAD after removing '
                            'the selection')
            report.append('  ' + problems[0])
        sys.stdout.write('\n'.join(report) + '\n')
        print(region(result if not problems else work, head),
              file=sys.stderr)
        sys.exit(1)
    delta = 'selection'

report.append('delta ' + delta)
sys.stdout.write('\n'.join(report) + '\n')
PY
then
    cat "$work/tape_abi_delta.err" >&2
    die_setup "kernel/json/tape_abi.c differs from HEAD by more than the TAPE_ABI_ZIG selection"
fi
tape_abi_delta=$(awk '$1 == "delta" { print $2 }' "$work/tape_abi_delta.txt")
[ "$tape_abi_delta" = none ] || [ "$tape_abi_delta" = selection ] ||
    die_setup "kernel/json/tape_abi.c differs from HEAD by more than the TAPE_ABI_ZIG selection"
lane=validate
[ "$flat_validate" = 1 ] || lane=deviation

lake_cmd=("$lake_path")
[ -n "${LAKE_OVERRIDES:-}" ] && lake_cmd=("$lake_path" --packages="$LAKE_OVERRIDES")

prov_line harness differential
prov_line base_commit "$base_commit"
prov_line dirty_files "$dirty_files"
prov_line cc_path "$cc_path"
prov_line cc_version "$cc_version"
prov_line leanc_path "$leanc_path"
prov_line leanc_version "$leanc_version"
prov_line lake_path "$lake_path"
prov_line lake_version "$lake_version"
prov_line lake_overrides "${LAKE_OVERRIDES:-none}"
prov_line python3_path "$python_path"
prov_line python3_version "$python3_version"
prov_line lean_path "${lean_path:-none}"
prov_line lean_version "${lean_version:-none}"
prov_line taskset_path "${taskset_path:-none}"
prov_line cpu_pin none
prov_line kernel_flags "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json"
read -r -a leanflags_prov <<< "$(leanc --print-cflags)"
prov_line adapter_flags "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 ${leanflags_prov[*]}"
prov_line uname "$uname_srm"
prov_line cpu_model "$cpu_model"
prov_line nproc "$nproc"
prov_line host_digest "$host_digest"
prov_line flat_validate "$flat_validate"
prov_line lane "$lane"
prov_line tape_abi_sha256 "$tape_abi"
prov_line tape_abi_delta "$tape_abi_delta"
if [ "$tape_abi_delta" = none ]; then
    prov_line tape_abi_matches_head yes
else
    prov_line tape_abi_matches_head selection
fi
prov_line corpus_manifest "$corpus/manifest.tsv"
prov_line corpus_manifest_sha256 "$corpus_sha"
prov_line refusals_manifest "$refusals/refusals.tsv"
prov_line refusals_manifest_sha256 "$refusals_sha"
prov_line frozen_manifest "$frozen/manifest.tsv"
prov_line frozen_manifest_sha256 "$(sha256sum "$frozen/manifest.tsv" | cut -d' ' -f1)"
prov_line generated_manifest "$work/corpus-a/manifest.tsv"
prov_line generated_manifest_sha256 "$(cut -d' ' -f1 "$work/manifest-a.sha")"
prov_line delegation_table "$work/corpus-a/delegation.tsv"
prov_line delegation_sha256 "$(sha256sum "$work/corpus-a/delegation.tsv" | cut -d' ' -f1)"
while IFS= read -r name; do
    [ -n "$name" ] || continue
    prov_line "frozen_doc $name" "sha256=$(sha256sum "$frozen/$name" | cut -d' ' -f1) bytes=$(wc -c < "$frozen/$name")"
done < "$valid_names"
while IFS=$'\t' read -r name expected class; do
    [ -n "$name" ] || continue
    prov_line "refusal_doc $name" "sha256=$(sha256sum "$frozen/$name" | cut -d' ' -f1) bytes=$(wc -c < "$frozen/$name")"
done < "$ref_names"
while IFS=$'\t' read -r name bytes sha class expect reason; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    prov_line "generated_doc $name" "sha256=$sha bytes=$bytes class=$class expect=$expect reason=$reason"
done < "$work/corpus-a/manifest.tsv"

# --- build -----------------------------------------------------------------

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
read -r -a leanflags <<< "$(leanc --print-cflags)"
extra=()
[ -n "$extra_objs" ] && read -r -a extra <<< "$extra_objs"

( cd "$repo" && CC="$cc" FLAT_VALIDATE="$flat_validate" \
    bash probes/bench/native-tape.sh --lib-only ) > "$work/build.log" 2>&1 ||
    { cat "$work/build.log" >&2; die_build "native-tape.sh --lib-only failed"; }
[ -f "$archive" ] || die_build "absent archive: $archive"
prov_line archive "$archive"
prov_line archive_sha256 "$(sha256sum "$archive" | cut -d' ' -f1)"
prov_line extra_objs "${extra_objs:-none}"
for o in "${extra[@]}"; do
    [ -f "$o" ] || die_setup "absent EXTRA_OBJS member: $o"
    prov_line "extra_obj_sha256 $(basename "$o")" "$(sha256sum "$o" | cut -d' ' -f1)"
done
zig_arm=absent
if command -v nm >/dev/null 2>&1; then
    nm -g --defined-only "$archive" "${extra[@]}" 2>/dev/null |
        grep -q 'leanllvm_json_tape_flat_zig$' && zig_arm=zig
fi
prov_line zig_arm "$zig_arm"

# The C walk driver links with clang: it pulls no adapter object, so it needs
# no Lean runtime.
"$cc" "${kflags[@]}" -c "$repo/kernel/json/diff/tape_words.c" -o "$work/tape_words.o" ||
    die_build "tape_words.c did not build"
"$cc" "$work/tape_words.o" "$archive" "${extra[@]}" -o "$work/tape_words" ||
    die_build "tape_words did not link"
prov_line tape_words_obj "$work/tape_words.o"
prov_line tape_words_obj_sha256 "$(sha256sum "$work/tape_words.o" | cut -d' ' -f1)"
prov_line tape_words "$work/tape_words"
prov_line tape_words_sha256 "$(sha256sum "$work/tape_words" | cut -d' ' -f1)"

# The public driver, compiled: Lake builds the imported oleans against the
# store-package manifest, then `lean -c` emits the driver's C, which links with
# the parser cone's emitted C and the archive.
( cd "$repo" && "${lake_cmd[@]}" build LeanLLVM.JSON.ParseNative ) \
    > "$work/lake-build.log" 2>&1 ||
    { cat "$work/lake-build.log" >&2; die_build "lake build LeanLLVM.JSON.ParseNative failed"; }
( cd "$repo" && "${lake_cmd[@]}" env lean -c "$work/PublicGolden.c" \
    kernel/json/diff/PublicGolden.lean ) > "$work/golden-c.log" 2>&1 ||
    { cat "$work/golden-c.log" >&2; die_build "PublicGolden.lean did not compile to C"; }
leanc -c "$work/PublicGolden.c" -I "$repo/.lake/build/ir" -o "$work/PublicGolden.o" ||
    die_build "PublicGolden.c did not build"
prov_line public_golden_c_sha256 "$(sha256sum "$work/PublicGolden.c" | cut -d' ' -f1)"
prov_line public_golden_obj_sha256 "$(sha256sum "$work/PublicGolden.o" | cut -d' ' -f1)"

cone_modules=(ByteString Bytes Utf8 Spec Scan NumScan Tape Parse ParseNative)
ir=$repo/.lake/build/ir
cone_c=()
missing=0
for m in "${cone_modules[@]}"; do
    [ -f "$ir/LeanLLVM/JSON/$m.c" ] || missing=1
done
if [ "$missing" = 1 ]; then
    # The exe's link step is what emits the cone; the plan names that build.
    ( cd "$repo" && rm -f .lake/build/bin/leanllvm-native-tape-check &&
        "${lake_cmd[@]}" build leanllvm-native-tape-check ) \
        > "$work/cone-build.log" 2>&1 || true
    missing=0
    for m in "${cone_modules[@]}"; do
        [ -f "$ir/LeanLLVM/JSON/$m.c" ] || missing=1
    done
fi
if [ "$missing" = 1 ]; then
    mkdir -p "$work/cone"
    for m in "${cone_modules[@]}"; do
        ( cd "$repo" && "${lake_cmd[@]}" env lean -c "$work/cone/$m.c" \
            "LeanLLVM/JSON/$m.lean" ) >> "$work/cone-build.log" 2>&1 ||
            { cat "$work/cone-build.log" >&2; die_build "cannot emit $m.c"; }
        cone_c+=("$work/cone/$m.c")
    done
    cone_route=coder-emitted
else
    for m in "${cone_modules[@]}"; do cone_c+=("$ir/LeanLLVM/JSON/$m.c"); done
    cone_route=lake-ir
fi
leanc "$work/PublicGolden.o" "${cone_c[@]}" -I "$ir" "$archive" "${extra[@]}" \
    -o "$work/public-golden" || die_build "public-golden did not link"
prov_line public_golden "$work/public-golden"
prov_line public_golden_sha256 "$(sha256sum "$work/public-golden" | cut -d' ' -f1)"
prov_line public_golden_route compiled
prov_line cone_route "$cone_route"
for m in "${cone_modules[@]}"; do
    prov_line "cone_$m" "sha256=$(sha256sum "$repo/LeanLLVM/JSON/$m.lean" | cut -d' ' -f1)"
done

# --- run -------------------------------------------------------------------

"$work/public-golden" "$frozen/manifest.tsv" "$work/corpus-a/manifest.tsv" \
    > "$work/golden.tsv" 2> "$work/golden.err" ||
    { cat "$work/golden.err" >&2; die_setup "the public driver failed"; }

"$work/tape_words" --golden "$work/golden.tsv" \
    --delegation "$work/corpus-a/delegation.tsv" \
    "$frozen/manifest.tsv" "$work/corpus-a/manifest.tsv" \
    > "$work/tape-words.tsv" 2> "$work/tape-words.err"
driver_rc=$?
case "$driver_rc" in
    0) ;;
    1) rc=1 ;;
    2) cat "$work/tape-words.err" >&2; exit 2 ;;
    *)
        printf 'SETUP: tape_words exited %s\n' "$driver_rc" >&2
        cat "$work/tape-words.err" >&2
        exit 2
        ;;
esac
if [ "$rc" != 0 ]; then
    printf '\n# mismatches\n'
    grep -E '^(MISMATCH|DIAG)' "$work/tape-words.tsv" | head -40
    cat "$work/tape-words.err" >&2
fi

# --- summary ---------------------------------------------------------------

count_rows() { grep -c "^$1$(printf '\t')" "$2" 2>/dev/null || true; }
printf '# differential\n'
printf '# public golden: PUB=%s PREC=%s PDIGEST=%s\n' \
    "$(count_rows PUB "$work/golden.tsv")" \
    "$(count_rows PREC "$work/golden.tsv")" \
    "$(count_rows PDIGEST "$work/golden.tsv")"
printf '# C rows: OUT=%s REC=%s RECORD=%s DIGEST=%s DIAG=%s DELEG=%s\n' \
    "$(count_rows OUT "$work/tape-words.tsv")" \
    "$(count_rows REC "$work/tape-words.tsv")" \
    "$(count_rows RECORD "$work/tape-words.tsv")" \
    "$(count_rows DIGEST "$work/tape-words.tsv")" \
    "$(count_rows DIAG "$work/tape-words.tsv")" \
    "$(count_rows DELEG "$work/tape-words.tsv")"
printf '# documents: frozen=%s generated=%s (deterministic: two identical generations)\n' \
    "$(wc -l < "$valid_names" | tr -d ' ')+$(wc -l < "$ref_names" | tr -d ' ')" \
    "$(wc -l < "$gen_names" | tr -d ' ')"
printf '# comparisons: flat-vs-committed, zig-vs-flat, flat-vs-golden, golden-vs-expectation, delegation\n'
if [ "$rc" = 0 ]; then
    printf '# result: all comparisons hold\n'
else
    printf '# result: MISMATCH (exit 1)\n'
fi
printf '\ngolden: %s\nrows: %s\nprovenance: %s\n' \
    "$work/golden.tsv" "$work/tape-words.tsv" "$prov"
printf '\n# first rows\n'
head -6 "$work/tape-words.tsv"
grep -m3 '^DELEG' "$work/tape-words.tsv" || true
exit "$rc"
