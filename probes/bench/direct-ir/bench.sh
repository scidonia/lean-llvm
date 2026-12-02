#!/usr/bin/env bash
# Benchmark the direct-IR-linked stage-1 mask kernel against the C-compiled
# kernel of the identical source, inside the validated entry.
#
#   nix develop -c bash probes/bench/direct-ir/bench.sh
#   nix develop -c bash probes/bench/direct-ir/bench.sh --trials 5 --reps 21
#   nix develop -c bash probes/bench/direct-ir/bench.sh --no-build --no-record
#
# The two arms are `leanllvm-native-tape-check` built from the same archive
# recipe and corpus, differing in one archive member: `s1_block.o` (the C
# kernel, `probes/install/direct-ir/selection.env` records its sha256) versus
# `s1_masks.direct.o` (the direct-IR module).  Both time
# `parseBytesNativeTape`, so the work measured is the whole validated entry,
# not the kernel in isolation.  The local comparator is the C-compiled kernel
# in the same executable recipe; simdjson is cited from the repository's
# recorded stage-1 rows and is not rerun on this host.
#
# Order of work:
#   1. `build.sh --both` (unless --no-build), which writes manifest.env;
#   2. validation gate: `--suite` on the four 1 MiB shapes and `--list` on the
#      corpus manifest, each arm compared byte for byte; any divergence exits 3
#      and no ratio is reported;
#   3. alternating paired trials: trial k odd runs C then IR, k even IR then C,
#      each as `taskset -c CPU <exe> --paired --trial k --reps R`;
#   4. per-document and aggregate ratios as the median of the per-trial ratios
#      (IR native median / C native median), with min/max and dispersion.
#
# A ratio below 1 means the IR arm was faster.  Nothing is claimed about a
# difference inside the arm spread.
#
# Output goes to ${OUT:-${TMPDIR:-/var/tmp}/p10-direct-ir}.  A durable copy of
# meta.txt, rounds.tsv, summary.tsv and accept.txt is written to
# probes/bench/direct-ir/run-<UTC-stamp>/ unless --no-record is given; no
# binaries are written into the repository.
set -uo pipefail
export LC_ALL=C
ulimit -c 0 2>/dev/null || true

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=${OUT:-/tmp/p10-direct-ir}
trials=5
reps=21
cpu=0
do_build=1
do_record=1

say() { printf 'bench: %s\n' "$*"; }
die() { printf 'bench: %s\n' "$*" >&2; exit 2; }
fail() { printf 'bench: FAIL: %s\n' "$*" >&2; exit 1; }
gatefail() { printf 'bench: DIVERGE: %s\n' "$*" >&2; exit 3; }

usage() { sed -n '2,40p' "$0" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --trials) [ $# -ge 2 ] || usage; trials=$2; shift ;;
    --reps) [ $# -ge 2 ] || usage; reps=$2; shift ;;
    --cpu) [ $# -ge 2 ] || usage; cpu=$2; shift ;;
    --no-build) do_build=0 ;;
    --no-record) do_record=0 ;;
    -h|--help) usage ;;
    *) die "unknown argument: $1" ;;
  esac
  shift
done
case "$trials" in ''|*[!0-9]*) die "trials must be a positive integer" ;; esac
case "$reps" in ''|*[!0-9]*) die "reps must be a positive integer" ;; esac
[ "$trials" -ge 1 ] || die "trials must be at least 1"
[ "$reps" -ge 1 ] || die "reps must be at least 1"

out_real=$(realpath -m "$out") || die "cannot resolve OUT: $out"
case "$out_real" in
  "$repo"/*)
    case "$out_real" in
      "$repo/probes/install/direct-ir"/*|"$repo/probes/bench/direct-ir"/*) ;;
      *) die "OUT inside the repository must be under these directories: $out" ;;
    esac ;;
esac
out=$out_real
mkdir -p "$out/gate"

for t in taskset awk sed grep sha256sum cmp; do
  command -v "$t" >/dev/null 2>&1 || die "no $t on PATH; run under nix develop"
done

utc_start=$(date -u +%Y-%m-%dT%H:%M:%SZ)

# --- build -----------------------------------------------------------------

if [ "$do_build" = 1 ]; then
  say "building both arms"
  OUT="$out" bash "$repo/probes/install/direct-ir/build.sh" --both >"$out/bench-build.log" 2>&1 || {
    tail -40 "$out/bench-build.log" >&2
    fail "build.sh --both failed"
  }
fi
[ -f "$out/manifest.env" ] || fail "absent: $out/manifest.env"
get() { sed -n "s/^$1=//p" "$out/manifest.env" | head -1; }

c_exe=$out/c/exe.1
ir_exe=$out/ir/exe.1
[ -x "$c_exe" ] || fail "absent C executable: $c_exe"
[ -x "$ir_exe" ] || fail "absent IR executable: $ir_exe"

c_exe_sha=$(sha256sum "$c_exe" | cut -d' ' -f1)
ir_exe_sha=$(sha256sum "$ir_exe" | cut -d' ' -f1)
[ "$c_exe_sha" = "$(get exe_c_1_sha256)" ] || fail "the C executable is not the one build.sh recorded"
[ "$ir_exe_sha" = "$(get exe_ir_1_sha256)" ] || fail "the IR executable is not the one build.sh recorded"

# --- validation gate -------------------------------------------------------

"$c_exe" --suite >"$out/gate/c-suite.txt" 2>&1; c_suite_rc=$?
"$ir_exe" --suite >"$out/gate/ir-suite.txt" 2>&1; ir_suite_rc=$?
[ "$c_suite_rc" = 0 ] || fail "the C arm's --suite exited $c_suite_rc"
[ "$ir_suite_rc" = 0 ] || gatefail "the IR arm's --suite exited $ir_suite_rc"
cmp -s "$out/gate/c-suite.txt" "$out/gate/ir-suite.txt" || {
  diff -u "$out/gate/c-suite.txt" "$out/gate/ir-suite.txt" | head -20 >&2
  gatefail "the arms' --suite rows differ"
}
c_suite_totals=$(grep '^total=' "$out/gate/c-suite.txt" | tail -1)
ir_suite_totals=$(grep '^total=' "$out/gate/ir-suite.txt" | tail -1)
[ "$c_suite_totals" = "total=4 agree=4 diagnostic=0 behaviour=0" ] || \
  gatefail "the C arm's --suite totals are '$c_suite_totals'"

corpus=$out/corpus.txt
{ find "$repo/tests/json/corpus" "$repo/tests/json-adv/corpus" \
       "$repo/tests/json-fair/corpus" "$repo/probes/bench/json" \
       -name '*.json' -print 2>/dev/null | sort; } >"$corpus"
corpus_n=$(wc -l <"$corpus")
[ "$corpus_n" -gt 0 ] || die "no corpus documents found"
corpus_sha=$(sha256sum "$corpus" | cut -d' ' -f1)

"$c_exe" --list "$corpus" >"$out/gate/c-list.txt" 2>&1; c_list_rc=$?
"$ir_exe" --list "$corpus" >"$out/gate/ir-list.txt" 2>&1; ir_list_rc=$?
[ "$c_list_rc" = 0 ] || fail "the C arm's --list exited $c_list_rc"
[ "$ir_list_rc" = 0 ] || gatefail "the IR arm's --list exited $ir_list_rc"
cmp -s "$out/gate/c-list.txt" "$out/gate/ir-list.txt" || {
  diff -u "$out/gate/c-list.txt" "$out/gate/ir-list.txt" | head -20 >&2
  gatefail "the arms' --list rows differ"
}
c_list_totals=$(grep '^total=' "$out/gate/c-list.txt" | tail -1)
ir_list_totals=$(grep '^total=' "$out/gate/ir-list.txt" | tail -1)
say "validation gate: suite $c_suite_totals; list $corpus_n documents $c_list_totals"

# --- paired trials ---------------------------------------------------------

rounds=$out/rounds.tsv
envs=$out/rounds-env.txt
: >"$rounds"
: >"$envs"
for k in $(seq 1 "$trials"); do
  load=$(cut -d' ' -f1 /proc/loadavg)
  steal0=$(awk '/^cpu / { print $9 }' /proc/stat)
  total0=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
  if [ $((k % 2)) = 1 ]; then order="c ir"; else order="ir c"; fi
  for arm in $order; do
    case "$arm" in c) exe=$c_exe ;; ir) exe=$ir_exe ;; esac
    file=$out/trial-$k-$arm.txt
    taskset -c "$cpu" "$exe" --paired --trial "$k" --reps "$reps" >"$file" 2>&1
    rc=$?
    [ "$rc" = 0 ] || { tail -20 "$file" >&2; gatefail "trial $k arm $arm exited $rc"; }
    awk -F'[ =\t]+' -v round="$k" -v arm="$arm" -v order="$order" '
      BEGIN { OFS = "\t" }
      /^ROW / {
        shape = ""; a = ""; med = ""; p25 = ""; p75 = ""; bytes = ""; tok = ""; gate = ""
        for (i = 1; i <= NF; i++) {
          if ($i == "shape") shape = $(i+1)
          else if ($i == "arm") a = $(i+1)
          else if ($i == "bytes") bytes = $(i+1)
          else if ($i == "tokens") tok = $(i+1)
          else if ($i == "median_ns") med = $(i+1)
          else if ($i == "p25_ns") p25 = $(i+1)
          else if ($i == "p75_ns") p75 = $(i+1)
          else if ($i == "gate") gate = $(i+1)
        }
        if (shape == "suite" && gate != "" && gate != "true") {
          print "GATE-FAIL round=" round " arm=" arm > "/dev/stderr"; exit 1
        }
        if (a != "native") next
        if (shape == "suite") {
          print round, order, arm, "suite", "4194304", "-", med, "-", "-"
          next
        }
        print round, order, arm, shape, bytes, tok, med, p25, p75
      }' "$file" >>"$rounds" || gatefail "trial $k arm $arm did not pass its paired gate"
  done
  steal1=$(awk '/^cpu / { print $9 }' /proc/stat)
  total1=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
  printf 'round=%s order=%s load1=%s steal_ticks=%s cpu_ticks=%s loadavg=%s\n' \
    "$k" "$order" "$load" "$((steal1 - steal0))" "$((total1 - total0))" "$(cat /proc/loadavg)" >>"$envs"
done

[ -s "$rounds" ] || fail "no paired rows were collected"

# --- summary ---------------------------------------------------------------

summary=$out/summary.tsv
awk -F'\t' '
  function sortn(a, n,   i, j, t) {
    for (i = 2; i <= n; i++) { t = a[i]; for (j = i - 1; j >= 1 && a[j] > t; j--) a[j+1] = a[j]; a[j+1] = t }
  }
  function med(a, n) {
    if (n == 0) return 0
    if (n % 2) return a[(n + 1) / 2]
    return (a[n / 2] + a[n / 2 + 1]) / 2
  }
  BEGIN {
    nshape = split("dense-1m escaped-1m numeric-1m nested-1m suite", shapeorder, " ")
    OFS = "\t"
    print "scope", "bytes", "tokens", "trials", "c_median_ns", "c_p25_ns", "c_p75_ns", \
          "ir_median_ns", "ir_p25_ns", "ir_p75_ns", "ratio_median", "ratio_min", \
          "ratio_max", "pooled_ratio", "c_GBps", "ir_GBps", "c_ms", "ir_ms"
  }
  {
    round = $1; arm = $3; shape = $4; median = $7 + 0
    if ($5 != "-") bytes[shape] = $5
    if ($6 != "-") tokens[shape] = $6
    key = shape SUBSEP round
    if (!(key in seen)) { seen[key] = 1; order[++n] = key; nord = n }
    if (arm == "c") {
      C[key] = median
      if ($8 != "-") CP25[key] = $8 + 0
      if ($9 != "-") CP75[key] = $9 + 0
    } else if (arm == "ir") {
      I[key] = median
      if ($8 != "-") IP25[key] = $8 + 0
      if ($9 != "-") IP75[key] = $9 + 0
    }
  }
  END {
    for (si = 1; si <= nshape; si++) {
      shape = shapeorder[si]
      n = 0; q = 0; np = 0; ni = 0
      delete cval; delete ival; delete rat
      for (r = 1; r <= nord; r++) {
        split(order[r], p, SUBSEP)
        if (p[1] != shape) continue
        key = order[r]
        if (!(key in C) || !(key in I)) continue
        cval[++n] = C[key]; ival[n] = I[key]
        rat[++q] = (C[key] > 0 ? I[key] / C[key] : 0)
        if (key in CP25) cp25[++np] = CP25[key]
        if (key in IP25) ip25[ni] = IP25[key]
      }
      if (n == 0) continue
      np25 = 0; np75 = 0; ni25 = 0; ni75 = 0
      for (r = 1; r <= nord; r++) {
        split(order[r], p, SUBSEP)
        if (p[1] != shape) continue
        key = order[r]
        if (key in CP25) { acp25[++np25] = CP25[key]; acp75[++np75] = CP75[key] }
        if (key in IP25) { aip25[++ni25] = IP25[key]; aip75[++ni75] = IP75[key] }
      }
      sortn(cval, n); sortn(ival, n); sortn(rat, q)
      sortn(acp25, np25); sortn(acp75, np75); sortn(aip25, ni25); sortn(aip75, ni75)
      cmed = med(cval, n); imed = med(ival, n)
      b = (shape in bytes ? bytes[shape] : 0) + 0
      t = (shape in tokens ? tokens[shape] : "-")
      cp25s = (shape == "suite" ? "-" : sprintf("%d", med(acp25, np25)))
      cp75s = (shape == "suite" ? "-" : sprintf("%d", med(acp75, np75)))
      ip25s = (shape == "suite" ? "-" : sprintf("%d", med(aip25, ni25)))
      ip75s = (shape == "suite" ? "-" : sprintf("%d", med(aip75, ni75)))
      printf "%s\t%d\t%s\t%d\t%d\t%s\t%s\t%d\t%s\t%s\t%.4f\t%.4f\t%.4f\t%.4f\t%.3f\t%.3f\t%.3f\t%.3f\n", \
        shape, b, t, n, cmed, cp25s, cp75s, \
        imed, ip25s, ip75s, \
        med(rat, q), rat[1], rat[q], (cmed > 0 ? imed / cmed : 0), \
        (cmed > 0 ? b / cmed : 0), (imed > 0 ? b / imed : 0), cmed / 1e6, imed / 1e6
    }
  }
' "$rounds" >"$summary" || fail "cannot summarise the rounds"

# --- records ---------------------------------------------------------------

utc_end=$(date -u +%Y-%m-%dT%H:%M:%SZ)
stamp=${STAMP:-$(date -u +%Y%m%dT%H%M%SZ)}
run_rel=probes/bench/direct-ir/run-$stamp

cpu_model=$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)
host=$(uname -srm)
revision=$(git -C "$repo" rev-parse HEAD)
diff_sha=$(git -C "$repo" diff | sha256sum | cut -d' ' -f1)
untracked=$(git -C "$repo" status --porcelain | grep '^??' | sed 's/^?? //' | tr '\n' ',' || true)

citation_a_lines=$(sed -n '243,260p' "$repo/docs/json-arm-a-phase-attribution-after-fix.md")
citation_b_line=$(sed -n '202p' "$repo/docs/json-arm-a-phase-attribution-after-fix.md")

{
  printf 'schema=leanllvm-direct-ir-bench-v1\n'
  printf 'run_dir=%s\n' "$run_rel"
  printf 'utc_start=%s\n' "$utc_start"
  printf 'utc_end=%s\n' "$utc_end"
  printf 'revision=%s\n' "$revision"
  printf 'git_diff_sha256=%s\n' "$diff_sha"
  printf 'untracked=%s\n' "$untracked"
  printf 'revision_scope=probe paths untracked at this revision; the record is reproducible from the working tree, not from committed history alone\n'
  printf 'host=%s\n' "$host"
  printf 'cpu_model=%s\n' "$cpu_model"
  printf 'lean_version=%s\n' "$(get lean_version)"
  printf 'clang_version=%s\n' "$(get clang_version)"
  printf 'leanc_version=%s\n' "$(get leanc_version)"
  printf 'c_compile=%s\n' "$(get c_compile)"
  printf 'ir_compile=%s\n' "$(get ir_compile)"
  printf 'fixture_sha256=%s\n' "$(get fixture_sha256)"
  printf 'module_sha256=%s\n' "$(get module_sha256)"
  printf 'module_digest_lean=%s\n' "$(get module_digest_lean)"
  printf 'selection_sha256=%s\n' "$(get selection_sha256)"
  printf 'c_object_sha256=%s\n' "$(get c_object_sha256)"
  printf 'c_object_size=%s\n' "$(get c_object_size)"
  printf 'ir_object_sha256=%s\n' "$(get ir_object_sha256)"
  printf 'ir_object_size=%s\n' "$(get ir_object_size)"
  printf 'c_archive_sha256=%s\n' "$(get c_archive_sha256)"
  printf 'ir_archive_sha256=%s\n' "$(get ir_archive_sha256)"
  printf 'exe_c_sha256=%s\n' "$c_exe_sha"
  printf 'exe_ir_sha256=%s\n' "$ir_exe_sha"
  printf 'note_linked_executable_bytes=linked executable hashes are not stable across runs; fresh builds reproduce the objects, archives and within-run relinks, not the executable bytes recorded here\n'
  printf 'symbol_c_address=%s\n' "$(get symbol_c_address)"
  printf 'symbol_c_size=%s\n' "$(get symbol_c_size)"
  printf 'symbol_ir_address=%s\n' "$(get symbol_ir_address)"
  printf 'symbol_ir_size=%s\n' "$(get symbol_ir_size)"
  printf 'body_c_object_sha256=%s\n' "$(get body_c_object_sha256)"
  printf 'body_ir_object_sha256=%s\n' "$(get body_ir_object_sha256)"
  printf 'corpus_documents=%s\n' "$corpus_n"
  printf 'corpus_manifest=%s\n' "tests/json/corpus tests/json-adv/corpus tests/json-fair/corpus probes/bench/json"
  printf 'corpus_manifest_sha256=%s\n' "$corpus_sha"
  printf 'suite_c=%s\n' "$c_suite_totals"
  printf 'suite_ir=%s\n' "$ir_suite_totals"
  printf 'suite_rows_equal=1\n'
  printf 'list_c=%s\n' "$c_list_totals"
  printf 'list_ir=%s\n' "$ir_list_totals"
  printf 'list_rows_equal=1\n'
  printf 'trials=%s\n' "$trials"
  printf 'reps=%s\n' "$reps"
  printf 'cpu=%s\n' "$cpu"
  printf 'order=alternating: odd trial C then IR, even trial IR then C\n'
  printf 'ratio_unit=IR_native_median_ns / C_native_median_ns; below 1 means the IR arm was faster\n'
  printf 'ratio_median_unit=median over trials of the per-trial IR/C median quotient (summary.tsv ratio_median)\n'
  printf 'pooled_ratio_unit=IR suite median over C suite median (summary.tsv pooled_ratio)\n'
  printf 'percentile_aggregation=c_p25_ns/c_p75_ns and ir_p25_ns/ir_p75_ns are medians over trials of per-trial percentiles\n'
  printf 'stage1_share=24.3 percent of the held-out call (docs/json-arm-a-phase-attribution-after-fix.md:202)\n'
  printf 'comparator=the C-compiled kernel of kernel/json/s1_block.c in the same executable recipe and corpus\n'
  printf 'comparator_external=simdjson is cited from repository records only; absent on this host and not rerun\n'
  printf 'comparator_citation_a=docs/json-arm-a-phase-attribution-after-fix.md:243-260\n'
  printf 'comparator_citation_b=docs/json-arm-a-phase-attribution-after-fix.md:202 (the stage-1 share row)\n'
  printf 'limit=separate processes per arm; alternation and per-trial pairing mitigate but this is not instruction-level pairing\n'
  printf 'limit=the compiled body, .text and .rodata are byte-identical to the C object; the object files differ only in metadata (the input basename recorded as STT_FILE) and the restored load alignment, so the ratio measures link-path equivalence and is reported as dispersion, not a representation effect\n'
  printf '\n[citation a: docs/json-arm-a-phase-attribution-after-fix.md:243-260]\n%s\n' "$citation_a_lines"
  printf '[citation b: docs/json-arm-a-phase-attribution-after-fix.md:202]\n%s\n' "$citation_b_line"
  printf '\n[round environment]\n'
  cat "$envs"
} >"$out/meta.txt"

{
  printf 'validation_gate=PASS\n'
  printf 'suite_c_exit=%s\n' "$c_suite_rc"
  printf 'suite_ir_exit=%s\n' "$ir_suite_rc"
  printf 'suite_c_totals=%s\n' "$c_suite_totals"
  printf 'suite_ir_totals=%s\n' "$ir_suite_totals"
  printf 'suite_rows_equal=byte-identical\n'
  printf 'suite_c_sha256=%s\n' "$(sha256sum "$out/gate/c-suite.txt" | cut -d' ' -f1)"
  printf 'list_c_exit=%s\n' "$c_list_rc"
  printf 'list_ir_exit=%s\n' "$ir_list_rc"
  printf 'list_c_totals=%s\n' "$c_list_totals"
  printf 'list_ir_totals=%s\n' "$ir_list_totals"
  printf 'list_rows_equal=byte-identical\n'
  printf 'list_c_sha256=%s\n' "$(sha256sum "$out/gate/c-list.txt" | cut -d' ' -f1)"
  printf 'corpus_documents=%s\n' "$corpus_n"
  printf 'corpus_manifest_sha256=%s\n' "$corpus_sha"
  printf 'paired_gate=all_trials_true\n'
  printf 'ratios_reported=yes\n'
  printf 'rounds=rounds.tsv\n'
  printf 'summary=summary.tsv\n'
} >"$out/accept.txt"

if [ "$do_record" = 1 ]; then
  run_dir=$repo/$run_rel
  [ ! -e "$run_dir" ] || fail "record directory already exists: $run_rel"
  mkdir -p "$run_dir"
  cp "$out/meta.txt" "$out/rounds.tsv" "$out/summary.tsv" "$out/accept.txt" "$run_dir/"
  say "record: $run_rel"
fi

say "ratios: IR median / C median; below 1 means the IR arm was faster"
cat "$summary"
printf '\n'
say "outputs: $out/rounds.tsv $out/summary.tsv $out/meta.txt $out/accept.txt"
exit 0
