#!/usr/bin/env bash
# J1 harness contract check.
#
#   nix develop --offline -c bash kernel/json/diff/check.sh
#   source /tmp/devenv.sh && bash kernel/json/diff/check.sh
#   REPO=/path/to/checkout LAKE_OVERRIDES=/path/to/overrides.json \
#       bash kernel/json/diff/check.sh
#
# One command, one host.  It runs the shipped scripts and the drivers they
# build; it never calls a C function or reads the harness internals.
#
# ### J1a  the differential is green and its summary is the shipped one
#          (`PUB=78 PREC=536 PDIGEST=10`, `OUT=156 REC=1072 RECORD=2 DIGEST=20
#          DIAG=3 DELEG=4`), and the timing baseline's freeze check passes.
# ### J1b  a seeded golden record word (the `kind` field at `i=0` for
#          `utf8-ee-clean.json`) makes `tape_words --golden` exit 1 and name
#          the document, field and record.
# ### J1c  one flipped byte in the frozen corpus makes `baseline.sh` exit 2
#          with `SETUP: sha256 mismatch` and print no ROW/SAMPLE.
# ### J1d  the timing table keeps the two sections apart: one
#          `SECTION name=valid docs=10` row, one `SECTION name=refusals
#          docs=18` row, valid PAIR rows name only valid documents, refusal
#          PAIR rows name only refusal documents, and no ROW in either section
#          carries a `replay=` field.  The same detector run on a synthetic
#          `replay=1` row flags it (same-run affirmative control).
#
# Exit: 0 when J1a, J1b, J1c and J1d hold; 1 when one fails, including when a
# run-produced fixture the check needs ($work/golden.tsv, $bwork/timings.tsv)
# is missing; 2 on a setup fault (a required tool or repository file is
# absent, or the scratch tree cannot be made).
# One `PASS <id> ...` or `FAIL <id> ...` line is printed per check.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=${REPO:-$(cd "$here/../../.." && pwd)}
work=$repo/.lake/build/json-diff
bwork=$repo/.lake/build/json-baseline

RUNDIR=$(mktemp -d "${TMPDIR:-/tmp}/j1-check.XXXXXX") || {
    printf 'SETUP: cannot create a scratch directory\n' >&2
    exit 2
}
trap 'rm -rf "$RUNDIR"' EXIT

rc_all=0
pass() { printf 'PASS %s %s\n' "$1" "$2"; }
fail() { printf 'FAIL %s %s\n' "$1" "$2"; rc_all=1; }
setup() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

for f in kernel/json/diff/differential.sh kernel/json/bench/baseline.sh \
         kernel/json/diff/tape_words.c \
         probes/bench/flat/corpus/manifest.tsv \
         probes/bench/flat/corpus/refusals/refusals.tsv; do
    [ -f "$repo/$f" ] || setup "absent: $repo/$f"
done
for t in bash awk sed grep sha256sum cp dd od mktemp; do
    command -v "$t" >/dev/null 2>&1 || setup "no $t on PATH"
done
for t in clang leanc; do
    command -v "$t" >/dev/null 2>&1 || setup "no $t on PATH"
done

# --- J1a: differential green, summary counts, baseline freeze passes -------

j1a_out=$RUNDIR/j1a.out
j1a_err=$RUNDIR/j1a.err
bash "$repo/kernel/json/diff/differential.sh" >"$j1a_out" 2>"$j1a_err"
drc=$?
j1a_ok=1
j1a_why=''
if [ "$drc" != 0 ]; then
    j1a_ok=0
    j1a_why="differential exit $drc"
fi
for want in 'PUB=78 PREC=536 PDIGEST=10' \
            'OUT=156 REC=1072 RECORD=2 DIGEST=20 DIAG=3 DELEG=4'; do
    if ! grep -Fq "$want" "$j1a_out"; then
        j1a_ok=0
        j1a_why=${j1a_why:+$j1a_why; }"summary missing: $want"
    fi
done

baseline_out=$RUNDIR/baseline.out
baseline_err=$RUNDIR/baseline.err
ROUNDS=1 REPS=1 bash "$repo/kernel/json/bench/baseline.sh" \
    >"$baseline_out" 2>"$baseline_err"
brc=$?
if [ "$brc" != 0 ]; then
    j1a_ok=0
    j1a_why=${j1a_why:+$j1a_why; }"baseline exit $brc"
fi
if [ "$j1a_ok" = 1 ]; then
    pass J1a "differential exit 0 with PUB=78 PREC=536 PDIGEST=10 and OUT=156 REC=1072 RECORD=2 DIGEST=20 DIAG=3 DELEG=4; baseline exit 0"
else
    fail J1a "$j1a_why"
fi

# --- J1b: seeded golden record word ----------------------------------------

# The bound MISMATCH assertion: exactly one MISMATCH row, and that row's own
# doc, field and detail name the seeded document, field and first record.
# Returns 0 only when the run's output satisfies every part.
bound_mismatch() {
    awk -F'\t' '
        $1 == "MISMATCH" {
            n++
            doc = ""; field = ""; detail = ""
            for (i = 2; i <= NF; i++) {
                if ($i ~ /^doc=/)    { doc = $i;    sub(/^doc=/, "", doc) }
                if ($i ~ /^field=/)  { field = $i;  sub(/^field=/, "", field) }
                if ($i ~ /^detail=/) { detail = $i; sub(/^detail=/, "", detail) }
            }
            row_doc = doc; row_field = field; row_detail = detail
        }
        END {
            if (n != 1) exit 1
            if (row_doc != "utf8-ee-clean.json") exit 1
            if (row_field != "flat-vs-golden.record") exit 1
            if (row_detail !~ /^record 0/) exit 1
            exit 0
        }' "$1"
}

if [ ! -f "$work/golden.tsv" ] || [ ! -f "$work/frozen/manifest.tsv" ] ||
   [ ! -f "$work/corpus-a/manifest.tsv" ] ||
   [ ! -f "$work/corpus-a/delegation.tsv" ] ||
   [ ! -x "$work/tape_words" ]; then
    fail J1b "differential artifacts absent (J1a did not produce them)"
else
    corrupt=$RUNDIR/golden-corrupt.tsv
    awk -F'\t' 'BEGIN { OFS="\t" }
        $1 == "PREC" && $2 == "utf8-ee-clean.json" &&
        $3 == "i=0" && $4 == "kind=0" { $4 = "kind=1"; n++ }
        { print }
        END { exit (n == 1 ? 0 : 1) }' \
        "$work/golden.tsv" > "$corrupt"
    staged=$?
    if [ "$staged" != 0 ]; then
        fail J1b "golden has no unique PREC utf8-ee-clean.json i=0 kind=0 row"
    else
        j1b_out=$RUNDIR/j1b.out
        j1b_err=$RUNDIR/j1b.err
        # The frozen manifest is the driver-shaped one differential.sh writes
        # into $work/frozen; the raw corpus manifest has five columns and is
        # not a driver manifest.
        "$work/tape_words" --golden "$corrupt" \
            --delegation "$work/corpus-a/delegation.tsv" \
            "$work/frozen/manifest.tsv" "$work/corpus-a/manifest.tsv" \
            >"$j1b_out" 2>"$j1b_err"
        trc=$?
        j1b_ok=1
        j1b_why=''
        [ "$trc" = 1 ] || { j1b_ok=0; j1b_why="tape_words exit $trc (want 1)"; }
        if ! bound_mismatch "$j1b_out"; then
            j1b_ok=0
            seen=$(awk -F'\t' '$1 == "MISMATCH" { print; exit }' "$j1b_out")
            j1b_why=${j1b_why:+$j1b_why; }"no single MISMATCH row naming doc=utf8-ee-clean.json field=flat-vs-golden.record detail=record 0 (saw: ${seen:-none})"
        fi
        # Same-run control: the same parser must reject a row whose only
        # difference is the document name.
        near_miss=$RUNDIR/j1b-near-miss.tsv
        printf 'MISMATCH\tdoc=other.json\tfield=flat-vs-golden.record\tdetail=record 0\n' \
            > "$near_miss" || setup "cannot write the J1b near-miss row"
        if bound_mismatch "$near_miss"; then
            j1b_ok=0
            j1b_why=${j1b_why:+$j1b_why; }"near-miss row doc=other.json was accepted (assertion does not bind the document)"
        fi
        if [ "$j1b_ok" = 1 ]; then
            pass J1b "seeded record word -> exit 1, MISMATCH doc=utf8-ee-clean.json field=flat-vs-golden.record detail=record 0"
        else
            fail J1b "$j1b_why"
        fi
    fi
fi

# --- J1c: frozen corpus byte ----------------------------------------------

# The bound SETUP assertion: some stderr line must both begin
# `SETUP: sha256 mismatch:` and name the flipped document on that same line.
# Returns 0 only when such a line exists.
j1c_setup_names_doc() {
    awk '
        /^SETUP: sha256 mismatch:/ && index($0, "config-16k.json") { ok = 1 }
        END { exit (ok ? 0 : 1) }' "$1"
}

# The no-ROW/SAMPLE detector: exit 0 when a line begins ROW<TAB> or
# SAMPLE<TAB>.
j1c_row_or_sample() {
    grep -Eq '^(ROW|SAMPLE)'"$(printf '\t')" "$1"
}

tree=$RUNDIR/minimal
mkdir -p "$tree/kernel" "$tree/probes" ||
    setup "cannot create the minimal scratch tree"
cp -a "$repo/kernel/json" "$tree/kernel/json" ||
    setup "cannot copy kernel/json into the scratch tree"
cp -a "$repo/probes/bench" "$tree/probes/bench" ||
    setup "cannot copy probes/bench into the scratch tree"

doc=$tree/probes/bench/flat/corpus/config-16k.json
[ -f "$doc" ] || setup "absent in the scratch tree: $doc"
orig=$(od -An -tu1 -j 100 -N1 "$doc" | tr -d ' \n')
[ -n "$orig" ] || setup "cannot read offset 100 of $doc"
new=$(( (orig ^ 1) & 255 ))
printf "\\$(printf '%03o' "$new")" |
    dd of="$doc" bs=1 seek=100 conv=notrunc 2>/dev/null ||
    setup "cannot flip offset 100 of $doc"
j1c_out=$RUNDIR/j1c.out
j1c_err=$RUNDIR/j1c.err
ROUNDS=1 REPS=1 bash "$tree/kernel/json/bench/baseline.sh" \
    >"$j1c_out" 2>"$j1c_err"
crc=$?
j1c_ok=1
j1c_why=''
[ "$crc" = 2 ] || { j1c_ok=0; j1c_why="baseline exit $crc (want 2)"; }
if ! j1c_setup_names_doc "$j1c_err"; then
    j1c_ok=0
    j1c_why=${j1c_why:+$j1c_why; }"no SETUP: sha256 mismatch line naming config-16k.json"
fi
# Same-run control: the same parser must reject a SETUP line naming another
# document, even when config-16k.json appears on a separate line.
near_miss=$RUNDIR/j1c-near-miss.err
printf 'SETUP: sha256 mismatch: /x/geo-64k.json (aaaa != bbbb)\nconfig-16k.json\n' \
    > "$near_miss" || setup "cannot write the J1c near-miss stderr"
if j1c_setup_names_doc "$near_miss"; then
    j1c_ok=0
    j1c_why=${j1c_why:+$j1c_why; }"near-miss SETUP line accepted (config-16k.json is not on the mismatch line)"
fi
# Same-run control: the same detector must flag a ROW line.
row_control=$RUNDIR/j1c-row-control.tsv
printf 'ROW\tdoc=x\tarm=y\n' > "$row_control" ||
    setup "cannot write the J1c ROW control"
if ! j1c_row_or_sample "$row_control"; then
    j1c_ok=0
    j1c_why=${j1c_why:+$j1c_why; }"ROW control not flagged (detector does not bind ROW/SAMPLE)"
fi
if j1c_row_or_sample "$j1c_out"; then
    j1c_ok=0
    j1c_why=${j1c_why:+$j1c_why; }"ROW/SAMPLE printed before the refusal"
fi
if [ "$j1c_ok" = 1 ]; then
    pass J1c "flipped corpus byte -> exit 2, SETUP: sha256 mismatch naming config-16k.json, no ROW/SAMPLE"
else
    fail J1c "$j1c_why"
fi

# --- J1d: section separation in the timing table --------------------------

# The no-replay detector: a ROW whose fields include any `replay=` field is a
# violation, named by its document, arm and field.  It takes one table and
# exits 1 when it printed at least one violation.
replay_fields() {
    awk -F'\t' '
        $1 == "ROW" {
            doc = ""; arm = ""
            for (i = 2; i <= NF; i++) {
                if ($i ~ /^doc=/) { doc = $i; sub(/^doc=/, "", doc) }
                if ($i ~ /^arm=/) { arm = $i; sub(/^arm=/, "", arm) }
            }
            for (i = 2; i <= NF; i++)
                if ($i ~ /^replay=/) {
                    printf "ROW doc=%s arm=%s field=%s\n", doc, arm, $i
                    bad = 1
                }
        }
        END { exit (bad ? 1 : 0) }' "$1"
}

if [ "$brc" != 0 ] || [ ! -f "$bwork/timings.tsv" ]; then
    fail J1d "no timing table (baseline exit $brc)"
else
    timings=$bwork/timings.tsv
    valid_names=$RUNDIR/valid-names.txt
    refusal_names=$RUNDIR/refusal-names.txt
    awk -F'\t' 'NR > 1 && $1 != "" { print $1 }' \
        "$repo/probes/bench/flat/corpus/manifest.tsv" > "$valid_names"
    awk -F'\t' 'NR > 1 && $1 != "" { print $1 }' \
        "$repo/probes/bench/flat/corpus/refusals/refusals.tsv" > "$refusal_names"

    nvalid=$(awk -F'\t' '$1 == "SECTION" && $2 == "name=valid" && $3 == "docs=10"' \
        "$timings" | wc -l | tr -d ' ')
    nref=$(awk -F'\t' '$1 == "SECTION" && $2 == "name=refusals" && $3 == "docs=18"' \
        "$timings" | wc -l | tr -d ' ')

    awk -F'\t' -v vf="$valid_names" -v rf="$refusal_names" '
        BEGIN {
            while ((getline line < vf) > 0) if (line != "") valid[line] = 1
            while ((getline line < rf) > 0) if (line != "") refusal[line] = 1
            close(vf); close(rf)
            bad = 0
        }
        $1 == "SECTION" {
            sec = ""
            for (i = 2; i <= NF; i++)
                if ($i ~ /^name=/) { sec = $i; sub(/^name=/, "", sec) }
            next
        }
        $1 == "PAIR" {
            doc = ""
            for (i = 2; i <= NF; i++)
                if ($i ~ /^doc=/) { doc = $i; sub(/^doc=/, "", doc) }
            if (sec == "valid" && !(doc in valid)) {
                print "valid PAIR names non-valid document " doc
                bad = 1
            }
            if (sec == "refusals" && !(doc in refusal)) {
                print "refusal PAIR names non-refusal document " doc
                bad = 1
            }
            next
        }
        END { exit (bad ? 1 : 0) }
    ' "$timings" > "$RUNDIR/j1d.awk.out"
    awk_rc=$?

    replay_out=$RUNDIR/j1d.replay.out
    replay_fields "$timings" > "$replay_out"
    replay_rc=$?

    control=$RUNDIR/j1d-control.tsv
    printf 'ROW\tdoc=j1d-control.json\tarm=native-entry\tstatus=1\treplay=1\n' \
        > "$control" || setup "cannot write the J1d control table"
    control_out=$RUNDIR/j1d.control.out
    replay_fields "$control" > "$control_out"
    control_rc=$?

    j1d_ok=1
    j1d_why=''
    [ "$nvalid" = 1 ] || { j1d_ok=0; j1d_why="valid SECTION rows: $nvalid (want 1)"; }
    [ "$nref" = 1 ] || { j1d_ok=0; j1d_why=${j1d_why:+$j1d_why; }"refusal SECTION rows: $nref (want 1)"; }
    if [ "$awk_rc" != 0 ]; then
        j1d_ok=0
        j1d_why=${j1d_why:+$j1d_why; }$(tr '\n' ';' < "$RUNDIR/j1d.awk.out")
    fi
    if [ "$replay_rc" != 0 ]; then
        j1d_ok=0
        j1d_why=${j1d_why:+$j1d_why; }$(tr '\n' ';' < "$replay_out")
    fi
    if [ "$control_rc" = 0 ]; then
        j1d_ok=0
        j1d_why=${j1d_why:+$j1d_why; }"control table not flagged: $(cat "$control_out")"
    fi
    if [ "$j1d_ok" = 1 ]; then
        pass J1d "SECTION valid docs=10 and refusals docs=18; PAIR rows stay in their section; no ROW in either section carries a replay field; the same detector flags the replay=1 control row"
    else
        fail J1d "$j1d_why"
    fi
fi

exit "$rc_all"
