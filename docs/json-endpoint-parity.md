# Parity: the endpoint is 0.92 held-out, measured twice

**30 November 2026 · base `f8d9098` · host `string-attack-01a21253`, EPYC 9B45 @2.695 GHz.**
Start of the day: 3.65x simdjson on the held-out corpus. End: **0.920** and **0.923** on two
independent six-round runs, worst workload 1.083. The gate's bars are held-out <=1.10 and worst
workload <=1.25.

## The endpoint, final build (validate-only, shipped fast fold, clang 21.1.8)

| document | A ns | parse | fold | B ns | A/B |
|---|---:|---:|---:|---:|---:|
| api-64k | 58,583 | 40,426 | 18,158 | 68,207 | **0.859** |
| config-16k | 13,184 | 9,024 | 4,160 | 15,353 | **0.859** |
| escaped-32k | 25,353 | 21,066 | 4,286 | 22,959 | **1.104** |
| geo-64k | 83,320 | 67,847 | 15,473 | 100,390 | **0.830** |
| log-64k | 51,111 | 39,429 | 11,682 | 54,908 | **0.931** |
| unicode-32k | 21,497 | 15,728 | 5,769 | 22,314 | **0.963** |
| **held-out** | | | | | **0.9200** |

Per-round held-out geomeans 0.9226, 0.9218, 0.9146, 0.9176, 0.9545, 0.9515 (median 0.9222).
Second run 0.9230. Shapes: dense-1m 1.083, escaped-1m 0.847, nested-1m 0.630, numeric-1m 0.238.
`escaped-32k` meets its 1.15 sub-bar on the run statistic (1.104, 1.119) with per-round medians
1.114 and 1.130 and one round at 1.172 - a straddling document, recorded as straddling.

## What produced the last 15%

| change | escaped | why it is an identity, not an approximation |
|---|---:|---|
| escape-list block gate | 0.0% on escaped | with `backslash \| ctl == 0` no position can be appended and both carries fall to zero, which is what the skipped call writes; any block with either mask set is called unchanged |
| classifier text inlined, `entry_b8` over one word array | -8.9% (VI) | `s1f_masks`/`s1f_escaped`/`s1f_prefix_xor` unchanged, one TU so masks stay in registers; the proved emitter called once instead of three times |
| table-driven body validator (VT) | -11.5% | a different implementation of the same decision procedure: 256-entry digit and simple-escape tables |
| ASCII documents skip UTF-8 and the prefilter (VA) | -4.2% | every byte < 0x80 is a valid UTF-8 prefix and a complete final character; 0xB7/0xBF are high bytes |

A direct body scan with the escape list removed was measured and lost badly (+22.8% escaped,
+48.7% api): short bodies pay per-body vector setup, so the list's O(1)-per-body property is the
reason it is there.

## The fold, at the truth this time

FNV-1a is a serial `imul` chain of 3 cycles per **tag**; per record, separator records skip the
multiply, which is why 1.07 ns/record looked like the floor. The fold is 1.25-1.62x the per-tag
floor, and the gap is the record load, tag dispatch and separator branch - not arithmetic.
Independent accumulators cannot be combined into the same 64-bit value: FNV-1a is a sequential
recurrence, and interleaved chains are a different function. Changing that changes `Summary.digest`,
the oracle, `expectedSummary`, every pinned corpus digest and every delegation row. **The hash is
unchanged.**

## Trust: what this number does not claim

The endpoint is the **validate-only** build. Inside the proved or certified fragment: the
`s1_block_impl.h` text unchanged, the proved `entry_b8` emitter, and the escape-unit equivalence
`validatePositions_ok_iff` (`f8d9098`). The skips are identities on those words, and the table
validator is the same decision procedure.

**Updated 30 November, after the proof lane.** R1, R2 and the body-level sentence are now
proved in `JsonTapeValidate` under a **corrected premise**: the original statement premised on
`RawBodyClean` is false, with the counterexample `[0x22, 0xFF]` (the masked scan stops at a raw
quote and leaves escape payload bytes in the masked text), so the sentence now stands at
`RawSegmentsClean`.  What the proof lane has since added: `RawSegmentsClean` from the two gates
(`rawSegmentsClean_nil_of_gates`, `segmentPremise`), the source scan at its named lane semantics
(`kBodyScan_reported`), and `tape_flat.c`'s staging universally (`kStage_eq`).  The C refinement
`flatValidateBody_refines` is proved at the pinned body (`flatValidateBody_refines_proof`,
`docs/json-validate-only-obligation.md` §5); the emitted relation is the `FlatValidateBodyArtifact`
premise.
The materialising build selects none of these macros; its 1.88 is that build's own number.  That it
was "the certified default" is **superseded**: the certified route in `docs/contract.md` §7.15
remains `leanllvm_json_pipeline`, and the current certification is the pinned-IR record in
`docs/json-validate-only-obligation.md` (`6c4d68f`): `nativeParserCorrect_IR` from
`nativeRunObservableIR` under the single uninhabited premise `nativeTapeRunBridge`, with
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact` retired from the
certified path. The IR-built six-document gate is green (simdjson held-out geomean 1.0509, worst
`locales-24k` 1.1905); the `649ec5b` pair (1.0556/0.9793, worst 1.2161/1.1095) is that build's
historical measurement, and yyjson was not re-run on the IR build. Installation and route remain
`leanllvm_json_pipeline` until the lane is installed.

**So parity is measured, on a build whose escape unit and body check are proved at their pinned
texts.** Adopting it as the gate endpoint's default is recorded in
`docs/json-validate-only-obligation.md`; the current certification is the pinned-IR record
(`6c4d68f`) — `nativeParserCorrect_IR` from `nativeRunObservableIR` under the single uninhabited
premise `nativeTapeRunBridge`, with the three former assumptions retired — and the IR-built
six-document gate is green (simdjson held-out geomean 1.0509, worst `locales-24k` 1.1905).
Installation and route remain `leanllvm_json_pipeline` until the lane is installed, and the
number does not settle it.

## Instrument

`endpoint-run.sh` recorded the archive hash found on disk, so a later `--check-only` rebuild could
re-lab a run with an archive it did not time. It now refuses (`FLAT_EXPECT_ARCHIVE_SHA`) rather
than record a mismatch, and `build.sh` writes a per-archive sidecar.

**Correction (30 November, later the same day).** The "1.25-1.62x its arithmetic floor"
figure below counts a 3-cycle floor that serial FNV-1a cannot reach: the recurrence is
`xor` then `imul`, 4 core cycles per tag. At the measured core clock the shipped fold is
**0.985x its true floor** - it is already at the arithmetic limit, and only a different
function (independent lanes; 3.80x) is cheaper. See `docs/json-digest-contract-decision.md`.

## Evidence status: what a reader can and cannot check

**Can check.** The per-document table, per-round geomeans and shapes are in this page. The phase
brackets that justified the last changes are in `probes/bench/flat/run-parity/phases5.tsv`. The
build recipe is `probes/bench/flat/endpoint-build.sh` and `build.sh`, and both now pin clang.

**Cannot check, and should know it.**

- **The per-round rows of the two parity runs are not in the tree.** They lived in the worker's
  home directory under `strs/endpoint-final/rows.tsv` and were not copied before the machine was
  released. The committed run headers carry the round boundaries, not the rows.
- **The committed run headers state `archive_sha256=814fa940…`, which is the mislabelled value**
  from the recording defect described below; the correct anchor for those runs is
  `pair_sha256=9e917274…`.
- **The held-out corpus is not in the repository and no generator for it is tracked.** The six
  documents (`api-64k`, `config-16k`, `escaped-32k`, `geo-64k`, `log-64k`, `unicode-32k`) and the
  manifest `768dd008…` were produced on a worker path. This is not new: the earlier gate result at
  3.65 was measured on the same absent corpus. **Every ratio in this record, including this
  page's, is therefore readable but not re-runnable from the tree.**

To close it: commit the corpus (deterministic, with the manifest) or its generator, then re-run
this measurement from a clean checkout and store `rows.tsv` beside the page. Until that exists,
the honest status of these numbers is *measured once, recorded, not independently reproducible*.

**Correction (30 November, later).** The 1.88 quoted here compares *our materialising path* with
simdjson's **parse+walk arm**, which materialises no Lean value. It is therefore not a
delivery comparison: the like-for-like measurement - the same Lean structure built on both
sides, conversion counted on both - is `LeanDelivery`, and its result supersedes this row for
any claim of the form "delivery is slower".

