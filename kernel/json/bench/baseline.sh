#!/usr/bin/env bash
# The same-host timing baseline for the packed-tape lane.
#
#   nix develop --offline -c bash kernel/json/bench/baseline.sh
#   ROUNDS=5 REPS=21 CPU=0 bash kernel/json/bench/baseline.sh
#   EXTRA_OBJS=/path/to/zigwalk.o bash kernel/json/bench/baseline.sh
#
# One binary, one host, one process per document.  Each document is invoked
# once with all rounds and repetitions inside that process, so
# `getrusage(RUSAGE_SELF)`'s peak RSS belongs to that document.  The arms
# interleave within each repetition in a rotated order.
#
# Arms: `walk-committed` (leanllvm_json_tape), `walk-flat`
# (leanllvm_json_tape_flat), `native-entry` (leanllvm_json_tape_native through
# the real adapter, one input ByteArray per document allocated outside every
# timed region) and `walk-zig` (the weak leanllvm_json_tape_flat_zig, present
# only when EXTRA_OBJS supplies it, gated on exact equality with walk-flat).
#
# Rows, tab separated, written to .lake/build/json-baseline/timings.tsv:
#
#   PROV key=value                     provenance, before any row
#   SECTION name=valid|refusals docs=<n> [note=<text>]
#                                      the section the following rows belong to
#   ARM  name=<arm> present=<0|1>
#   ROUND round=<k> load1=<f> steal_ticks=<n> cpu_ticks=<n> loadavg=<text>
#   SAMPLE doc=<d> arm=<a> round=<k> rep=<i> ns=<n>
#   ROW  doc=<d> arm=<a> n=<n> median_ns= p25_ns= p75_ns= mad_ns= min_ns=
#        max_ns= bytes=<n> status=<u> count=<u> peak_rss_kib=<n>
#        alloc_bound_bytes=<n|na>
#        (`alloc_bound_bytes` is the flat lane's staging plus the adapter's
#        object: `walk-flat` and `native-entry` only.  The timed
#        `native-entry` region is the adapter plus its producer; the Lean
#        caller's decode replay is outside that measurement.)
#   PAIR doc=<d> a=<arm> b=<arm> ratio=<f> rounds=<k>
#
# A later driver emits the same ROW/PAIR row types with an arm name prefixed
# `zig-` over the same documents and rounds; no field of this table changes.
#
# Corpus.  The ten valid documents of probes/bench/flat/corpus/manifest.tsv
# are measured first.  Before any timed call every document's byte count and
# sha256 are recomputed against that manifest, and the run refuses (exit 2) on
# any mismatch, absent file or extra document.  The eighteen documents of
# probes/bench/flat/corpus/refusals/refusals.tsv are timed afterwards in their
# own labelled section; no refusal row enters a valid-document ratio or
# aggregate.  The timed `native-entry` region is the adapter plus its
# producer; the Lean caller's decode replay on a refusal is outside it.
#
# Exit: 0 success; 2 corpus, provenance or setup fault; 3 build, link, gate or
# native-entry fault.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=$repo/.lake/build/json-baseline
libdir=$repo/.lake/build/native-tape
archive=$libdir/libnative_tape.a
corpus=$repo/probes/bench/flat/corpus
refusals=$corpus/refusals
rounds=${ROUNDS:-5}
reps=${REPS:-21}
cpu=${CPU:-0}
cc=${CC:-clang}
# The measured lane is the validated flat endpoint's: FLAT_VALIDATE=1 makes
# the walk the validate-only build (`probes/bench/flat/endpoint-build.sh`).
# FLAT_VALIDATE=0 is a labelled deviation and never silent.
flat_validate=${FLAT_VALIDATE:-1}
extra_objs=${EXTRA_OBJS:-}
prov=$work/provenance.txt
timings=$work/timings.tsv
rc=0

die_setup() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }
die_build() { printf 'BUILD: %s\n' "$*" >&2; exit 3; }

command -v "$cc" >/dev/null 2>&1 || die_setup "no $cc on PATH"
command -v leanc >/dev/null 2>&1 || die_setup "no leanc on PATH"
command -v sha256sum >/dev/null 2>&1 || die_setup "no sha256sum on PATH"
[ -f "$repo/probes/bench/native-tape.sh" ] || die_setup "absent: native-tape.sh"

mkdir -p "$work" "$libdir" || die_setup "cannot create $work"

# One harness at a time.  The plan names .lake/build/native-tape/.lock, but
# `native-tape.sh --lib-only` removes that directory, so the authoritative
# lock is the parent file below; the inner lock is taken too for callers that
# look for it, and only the outer one can be relied on while the recipe runs.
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

prov_line() {
    # key, value: one line in provenance.txt and on stdout.
    printf 'PROV\t%s=%s\n' "$1" "$2" | tee -a "$prov" "$timings"
}

# A section row is a row of the table, not prose: it separates the two timing
# sections in both the stream and timings.tsv.
section_row() {
    # name, docs, note (optional)
    local line="SECTION"$'\t'"name=$1"$'\t'"docs=$2"
    [ -n "${3:-}" ] && line+=$'\t'"note=$3"
    printf '%s\n' "$line" >> "$timings"
    printf '%s\n' "$line"
}

# --- corpus freeze ---------------------------------------------------------

[ -f "$corpus/manifest.tsv" ] || die_setup "absent: $corpus/manifest.tsv"
[ -f "$refusals/refusals.tsv" ] || die_setup "absent: $refusals/refusals.tsv"
corpus_sha=$(sha256sum "$corpus/manifest.tsv" | cut -d' ' -f1)
refusals_sha=$(sha256sum "$refusals/refusals.tsv" | cut -d' ' -f1)

valid_names=$work/valid-names.txt
: > "$valid_names"
while IFS=$'\t' read -r name bytes sha tags digest; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    p=$corpus/$name
    [ -f "$p" ] || die_setup "absent frozen document: $p"
    got_bytes=$(wc -c < "$p")
    got_sha=$(sha256sum "$p" | cut -d' ' -f1)
    [ "$got_bytes" -eq "$bytes" ] || die_setup "size mismatch: $p ($got_bytes != $bytes)"
    [ "$got_sha" = "$sha" ] || die_setup "sha256 mismatch: $p ($got_sha != $sha)"
    printf '%s\n' "$name" >> "$valid_names"
done < "$corpus/manifest.tsv"
# No extra document may sit in the frozen directory.
find "$corpus" -maxdepth 1 -type f -name '*.json' -printf '%f\n' | sort > "$work/valid-actual.txt"
sort "$valid_names" > "$work/valid-expected.txt"
cmp -s "$work/valid-expected.txt" "$work/valid-actual.txt" ||
    die_setup "the frozen corpus directory has an extra or missing document"

ref_names=$work/refusal-names.txt
: > "$ref_names"
while IFS=$'\t' read -r name expected class; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    p=$refusals/$name
    [ -f "$p" ] || die_setup "absent refusal document: $p"
    printf '%s\t%s\t%s\n' "$name" "$expected" "$class" >> "$ref_names"
done < "$refusals/refusals.tsv"
find "$refusals" -maxdepth 1 -type f -name '*.json' -printf '%f\n' | sort > "$work/refusal-actual.txt"
cut -f1 "$ref_names" | sort > "$work/refusal-expected.txt"
cmp -s "$work/refusal-expected.txt" "$work/refusal-actual.txt" ||
    die_setup "the refusal corpus directory has an extra or missing document"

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

"$cc" "${kflags[@]}" "${leanflags[@]}" \
    -c "$repo/kernel/json/bench/baseline.c" -o "$work/baseline.o" ||
    die_build "baseline.c did not build"
# EXTRA_OBJS is appended to the driver link line, so J2's zigwalk.o plugs in
# without editing this file.
leanc "$work/baseline.o" "$archive" "${extra[@]}" -o "$work/baseline" ||
    die_build "the baseline driver did not link"

# --- provenance ------------------------------------------------------------

cc_path=$(command -v "$cc")
cc_version=$("$cc" --version | head -1)
leanc_path=$(command -v leanc)
leanc_version=$(leanc --version | head -1 || true)
lake_path=$(command -v lake || true)
lake_version=$(lake --version | head -1 || true)
python_path=$(command -v python3 || true)
python3_version=$(python3 --version | head -1 || true)
lean_path=$(command -v lean || true)
lean_version=$(lean --version | head -1 || true)
taskset_path=$(command -v taskset || true)
flock_path=$(command -v flock || true)
nm_path=$(command -v nm || true)
uname_srm=$(uname -srm)
cpu_model=$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)
nproc=$(nproc 2>/dev/null || printf 'unknown')
host_digest=$(printf '%s\n%s\n%s\n' "$uname_srm" "$cpu_model" "$nproc" | sha256sum | cut -d' ' -f1)
base_commit=$(cd "$repo" && git rev-parse HEAD 2>/dev/null || printf 'unknown')
dirty_files=$(cd "$repo" && git status --porcelain 2>/dev/null | wc -l)
lane=validate
[ "$flat_validate" = 1 ] || lane=deviation
cpu_pin=$cpu
[ -n "$taskset_path" ] || cpu_pin=none

prov_line harness baseline
prov_line base_commit "$base_commit"
prov_line dirty_files "$dirty_files"
prov_line cc_path "$cc_path"
prov_line cc_version "$cc_version"
prov_line leanc_path "$leanc_path"
prov_line leanc_version "$leanc_version"
prov_line lake_path "${lake_path:-none}"
prov_line lake_version "$lake_version"
prov_line python3_path "${python_path:-none}"
prov_line python3_version "$python3_version"
prov_line lean_path "${lean_path:-none}"
prov_line lean_version "${lean_version:-none}"
prov_line taskset_path "${taskset_path:-none}"
prov_line flock_path "${flock_path:-none}"
prov_line kernel_flags "${kflags[*]}"
prov_line adapter_flags "-O2 -march=x86-64-v3 -mpclmul -std=gnu11 ${leanflags[*]}"
prov_line opt "${OPT:--O3}"
prov_line uname "$uname_srm"
prov_line cpu_model "$cpu_model"
prov_line nproc "$nproc"
prov_line host_digest "$host_digest"
prov_line cpu_pin "$cpu_pin"
prov_line flat_validate "$flat_validate"
prov_line lane "$lane"
prov_line rounds "$rounds"
prov_line reps "$reps"
prov_line warmups 1
prov_line archive "$archive"
prov_line archive_sha256 "$(sha256sum "$archive" | cut -d' ' -f1)"
prov_line driver_obj "$work/baseline.o"
prov_line driver_obj_sha256 "$(sha256sum "$work/baseline.o" | cut -d' ' -f1)"
prov_line driver "$work/baseline"
prov_line driver_sha256 "$(sha256sum "$work/baseline" | cut -d' ' -f1)"
prov_line extra_objs "${extra_objs:-none}"
for o in "${extra[@]}"; do
    [ -f "$o" ] || die_setup "absent EXTRA_OBJS member: $o"
    prov_line "extra_obj_sha256 $(basename "$o")" "$(sha256sum "$o" | cut -d' ' -f1)"
done
zig_arm=absent
if [ -n "$nm_path" ]; then
    if nm -g --defined-only "$archive" "${extra[@]}" 2>/dev/null |
        grep -q 'leanllvm_json_tape_flat_zig$'; then
        zig_arm=walk-zig
    fi
fi
prov_line zig_arm "$zig_arm"
prov_line corpus_manifest "$corpus/manifest.tsv"
prov_line corpus_manifest_sha256 "$corpus_sha"
prov_line refusals_manifest "$refusals/refusals.tsv"
prov_line refusals_manifest_sha256 "$refusals_sha"
while IFS=$'\t' read -r name bytes sha tags digest; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    prov_line "corpus_doc $name" "bytes=$bytes sha256=$sha"
done < "$corpus/manifest.tsv"
while IFS=$'\t' read -r name expected class; do
    [ "$name" = "name" ] && continue
    [ -n "${name:-}" ] || continue
    prov_line "refusal_doc $name" "expected=$expected class=$class sha256=$(sha256sum "$refusals/$name" | cut -d' ' -f1)"
done < "$refusals/refusals.tsv"

# --- timing ----------------------------------------------------------------

runner=()
[ -n "$taskset_path" ] && runner=(taskset -c "$cpu")

run_doc() {
    # name, path, out-file
    local name=$1 path=$2 out=$3
    "${runner[@]}" "$work/baseline" "$name" "$path" "$rounds" "$reps" \
        > "$out" 2> "$out.err"
    local s=$?
    if [ "$s" != 0 ]; then
        cat "$out.err" >&2
        printf 'FAULT: driver failed for %s (exit %s)\n' "$name" "$s" >&2
        exit "$s"
    fi
    cat "$out" >> "$timings"
    cat "$out"
}

nvalid=$(wc -l < "$valid_names" | tr -d ' ')
section_row valid "$nvalid" ""
while IFS= read -r name; do
    [ -n "$name" ] || continue
    run_doc "$name" "$corpus/$name" "$work/doc-$name.tsv"
done < "$valid_names"

# --- tables ----------------------------------------------------------------

print_rows() {
    # The ROW fields are printed in their declared order; every value keeps
    # its fixed column.
    awk -F'\t' 'BEGIN { OFS="\t"
        print "doc","arm","n","median_ns","p25_ns","p75_ns","mad_ns","min_ns","max_ns","bytes","status","count","peak_rss_kib","alloc_bound_bytes" }
        $1=="ROW" { for (i=2;i<=NF;i++) { sub(/^[^=]*=/,"",$i) } print $2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13,$14,$15 }' "$@"
}

print_pairs() {
    awk -F'\t' 'BEGIN { OFS="\t"; print "doc","a","b","ratio","rounds" }
        $1=="PAIR" { for (i=2;i<=NF;i++) { sub(/^[^=]*=/,"",$i) } print $2,$3,$4,$5,$6 }' "$@"
}

printf '\n# valid documents: %s (rounds=%s reps=%s cpu=%s lane=%s)\n' \
    "$(wc -l < "$valid_names")" "$rounds" "$reps" "$cpu_pin" "$lane"
valid_files=()
while IFS= read -r name; do
    [ -n "$name" ] && valid_files+=("$work/doc-$name.tsv")
done < "$valid_names"
print_rows "${valid_files[@]}"
printf '\n# pair ratios (median over rounds of the round medians)\n'
print_pairs "${valid_files[@]}"

nref=$(wc -l < "$ref_names")
printf '\n# refusal corpus: %s documents, timed separately; excluded from every\n' "$nref"
printf '# valid-document ratio and aggregate.\n'
section_row refusals "$nref" "timings separate from the valid documents"
while IFS=$'\t' read -r name expected class; do
    [ -n "$name" ] || continue
    run_doc "$name" "$refusals/$name" "$work/refusal-$name.tsv"
done < "$ref_names"
ref_files=()
while IFS=$'\t' read -r name expected class; do
    [ -n "$name" ] && ref_files+=("$work/refusal-$name.tsv")
done < "$ref_names"
print_rows "${ref_files[@]}"
printf '\n# refusal-corpus pair ratios (within the refusal section only)\n'
print_pairs "${ref_files[@]}"

printf '\nrows: %s\nprovenance: %s\n' "$timings" "$prov"
exit 0
