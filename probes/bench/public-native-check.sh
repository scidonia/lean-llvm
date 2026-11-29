#!/usr/bin/env bash
# Certify the linked unit of the public entry with the mask operation selected.
#
#   nix develop -c bash probes/bench/public-native-check.sh
#
# Asserts, in order:
#
#   0. the build script succeeds (it asserts each adapter object imports the
#      kernel, defines neither it nor the kernel, and defines the counter reader
#      and the presence word; the counted object carries the counters and the
#      release object does not; each executable defines the kernel, the adapter,
#      the counter reader and the presence word);
#   1. every row's native result digest equals the scalar entry's on the same
#      bytes (`out_match=1`), so the selected operation did not change the
#      output;
#   2. an eligible input executes the kernel: `spaces-1m` and the 4 KiB boundary
#      row report a positive `kernel_blocks_warmup`;
#   3. an ineligible input does not: the small rows and the 1 KiB row report
#      zero calls at all (below `nativeSkipMinInput` the skip is `skipFrom`, not
#      an FFI entry), and the 1 MiB documents with no whitespace runs report
#      zero blocks;
#   4. the linked unit's identity: executable and object digests, the target
#      features the objects were compiled at, and the AVX2 instructions the
#      stage-1 unit's body contains;
#   5. the counter configuration: the certification executable links the
#      counted adapter (`counters_compiled=1`, which the assertions above read)
#      and the timing executable links the release adapter
#      (`counters_compiled=0`, counter words zero).  The release adapter keeps
#      no counter state, so concurrent parses share no mutable C state.
#
# Exit status: 0 when all hold, 1 when an assertion fails, 3 when the build or
# an artifact is absent, so a setup fault is never read as a result.
set -euo pipefail

repo=$(cd "$(dirname "$0")/../.." && pwd)
exe=$repo/.lake/build/bin/leanllvm-json-public-native-bench
check=$repo/.lake/build/bin/leanllvm-json-public-native-check
build=$repo/.lake/build/callsite

echo "== build =="
bash "$repo/probes/bench/public-native-build.sh"

for path in "$exe" "$check" "$build/mask_skip.o" "$build/s1_block.o"; do
  [ -e "$path" ] || { echo "SETUP: absent: $path" >&2; exit 3; }
done

echo "== theorem check =="
"$check"

echo "== linked unit =="
artifact=$(sha256sum "$exe" | cut -d' ' -f1)
bytes=$(stat -c %s "$exe")
echo "exe=$exe"
echo "exe_bytes=$bytes"
echo "exe_sha256=$artifact"
sha256sum "$build/mask_skip.o" "$build/s1_block.o"
file "$exe" | sed 's/^/file: /'
echo "machine=$(uname -m) kernel_flags=-O3 -march=x86-64-v3 -mpclmul adapter_flags=-O2 -march=x86-64-v3 -mpclmul"
avx=$(objdump -d --no-show-raw-insn "$build/s1_block.o" |
        grep -cE 'vpcmpeq|vpmovmskb|vpshufb|vpcmpgtb|vpand' || true)
echo "kernel_avx2_instructions=$avx"
[ "$avx" -gt 0 ] || { echo "FAIL: the kernel object has no AVX2 lane instructions" >&2; exit 1; }

rows=$("$exe" --artifact "$artifact" --reps 3)
echo "$rows"

echo "== same output =="
if echo "$rows" | grep -q 'out_match=0'; then
  echo "FAIL: a row's native result differs from the scalar entry's" >&2
  exit 1
fi
echo "$rows" | grep -q 'output_mismatches=0' ||
  { echo "FAIL: the instrument reported mismatches" >&2; exit 1; }

field() { # field <row-scenario> <name>
  echo "$rows" | awk -v s="$1" -v f="$2" '
    $0 ~ ("scenario=" s " ") { for (i = 1; i <= NF; i++) {
      split($i, kv, "="); if (kv[1] == f) { print kv[2] } } }'
}

echo "== eligibility: the kernel runs =="
for s in spaces-1m spaces-4k; do
  blocks=$(field "$s" kernel_blocks_warmup)
  echo "scenario=$s kernel_blocks_warmup=$blocks"
  [ -n "$blocks" ] && [ "$blocks" -gt 0 ] ||
    { echo "FAIL: $s did not execute the kernel" >&2; exit 1; }
done

echo "== ineligibility: the scalar skip, no FFI =="
for s in small-number small-array small-object spaces-1k small-1k-dense; do
  calls=$(field "$s" native_calls_warmup)
  blocks=$(field "$s" kernel_blocks_warmup)
  echo "scenario=$s native_calls_warmup=$calls kernel_blocks_warmup=$blocks"
  [ "$calls" = "0" ] && [ "$blocks" = "0" ] ||
    { echo "FAIL: $s crossed the FFI boundary below the threshold" >&2; exit 1; }
done

echo "== no whitespace runs: no blocks =="
# The dense, escaped and numeric documents' trailing pad is shorter than one
# block.  `nested-1m`'s element is 130 bytes, so its pad can reach 130 spaces:
# that row is eligible for the same reason the spaces rows are, and its blocks
# are reported rather than asserted to be zero.
for s in dense-1m escaped-1m numeric-1m; do
  blocks=$(field "$s" kernel_blocks_warmup)
  echo "scenario=$s kernel_blocks_warmup=$blocks"
  [ "$blocks" = "0" ] ||
    { echo "FAIL: $s classified a block with no whitespace run" >&2; exit 1; }
done
nested_blocks=$(field nested-1m kernel_blocks_warmup)
echo "scenario=nested-1m kernel_blocks_warmup=$nested_blocks (its pad is a space run)"

echo "== counter configuration =="
# The certification executable, whose rows are above, links the counted adapter.
# The timing executable links the release adapter.  The presence word makes each
# an assertion: a zero from the release object is the compiled-out flag, not a
# skip that failed to run.
paired=$repo/.lake/build/bin/leanllvm-json-public-native-paired
[ -x "$paired" ] || { echo "SETUP: absent: $paired" >&2; exit 3; }
cert_present=$(field spaces-4k counters_compiled)
paired_artifact=$(sha256sum "$paired" | cut -d' ' -f1)
paired_rows=$("$paired" --artifact "$paired_artifact" --scenario spaces-4k --reps 1)
release_present=$(echo "$paired_rows" | sed -n 's/.*counters_compiled=\([01]\).*/\1/p' | head -1)
release_calls=$(echo "$paired_rows" | sed -n 's/.*warmup_native_calls=\([0-9]*\).*/\1/p' | head -1)
echo "certification_artifact=$artifact counters_compiled=$cert_present"
echo "timing_artifact=$paired_artifact counters_compiled=$release_present warmup_native_calls=$release_calls"
echo "$paired_rows" | grep -q 'out_match=1' ||
  { echo "FAIL: the timing unit's result differs from the scalar entry's" >&2; exit 1; }
[ "$cert_present" = "1" ] ||
  { echo "FAIL: the certification executable links an adapter without counters" >&2; exit 1; }
[ "$release_present" = "0" ] ||
  { echo "FAIL: the timing executable links an adapter with counters" >&2; exit 1; }
[ "$release_calls" = "0" ] ||
  { echo "FAIL: the release adapter reported a count it cannot have" >&2; exit 1; }

echo "ok: linked unit certified"
