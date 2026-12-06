# Ours vs simdjson vs yyjson, on one corpus, in one session

> **Superseded (same day, later):** measured before the producer bundle and the emitter; the
> historical `remeasure-2026-12` numbers at `649ec5b` are simdjson 1.0556 and yyjson 0.9793. The
> current certification is the pinned-IR record in `docs/json-validate-only-obligation.md`
> (`6c4d68f`): `nativeParserCorrect_IR` from `nativeRunObservableIR` under the single uninhabited
> premise `nativeTapeRunBridge`, the former `NativeABI`/`CompiledWalkImplementsModel`/
> `FlatValidateBodyArtifact` assumptions retired. The IR-built gate is simdjson held-out geomean
> 1.0509, worst `locales-24k` 1.1905; yyjson was not re-run on the IR build. Installation and
> route remain `leanllvm_json_pipeline` until the lane is installed. The held-out 0.910/0.895 and
> shapes 0.718/0.828 pairs are flat-corpus history at `f01a4a0`, not current-tree numbers.

**30 November 2026 · base `fe46400` · corpus manifest `890bda80…` · host EPYC 9B45, 8 vCPU.**
Three actors, each doing **parse plus the same digest**, gated on the corpus oracle before any
timing: **30 of 30** `(count, digest)` pairs equal the manifest. Every ratio below is from the same
session on the same machine.

## Builds

| actor | compiler | artefact |
|---|---|---|
| ours (validate-only, fast fold) | clang 21.1.8 + Lean 4.35.0 | pair `5f515f88…`; archive `a70d5f01…`; `summaryOfTapeFast` linked, `summaryOfTape` absent |
| simdjson 5.0.5 | clang++ 21.1.8 | `digest-bench` `6d385eb4…`; dispatched **`icelake`** (AVX-512) |
| yyjson 0.13.0 | clang 21.1.8, LTO | `yyjson-arm` `1a0fde61…`; tarball `34e0f62a…` |

## The two populations disagree, and both are true

| population | ours / simdjson | ours / yyjson (digest) | ours / yyjson (full) |
|---|---:|---:|---:|
| **held-out six** | **0.937** | **0.925** | **0.904** |
| **four shapes** | **0.879** | 1.015 | 1.017 |
| held-out six, run 1 | 0.955 | 0.931 | 0.903 |
| four shapes, run 1 | 0.878 | 1.019 | 1.018 |

**Answer to "can we dominate yyjson": on the held-out six, yes — about 7.5% faster like-for-like.
On the shapes, no — 1.5% slower, and the loss is one document.**

## Per document (run 2, ns)

| document | ours | simdjson | yyjson digest | ours/simd | ours/yy-d |
|---|---:|---:|---:|---:|---:|
| api-64k | 67,706 | 73,390 | 78,988 | 0.923 | **0.857** |
| config-16k | 16,394 | 20,280 | 16,314 | 0.808 | 1.005 |
| escaped-32k | 20,235 | 21,272 | 19,630 | 0.951 | 1.031 |
| geo-64k | 106,114 | 125,398 | 105,864 | 0.846 | 1.002 |
| log-64k | 44,146 | 44,572 | 54,888 | 0.990 | **0.804** |
| unicode-32k | 26,139 | 23,020 | 29,860 | **1.136** | 0.875 |
| dense-1m | 1,830,924 | 1,755,160 | 1,237,840 | 1.043 | **1.479** |
| escaped-1m | 1,153,954 | 1,130,784 | 1,374,099 | 1.020 | 0.840 |
| nested-1m | 3,312,390 | 5,421,110 | 4,196,776 | **0.611** | 0.789 |
| numeric-1m | 2,510,076 | 2,734,488 | 2,316,116 | 0.918 | 1.084 |

Worst workload per comparator: simdjson's worst is `unicode-32k` at **1.136**; yyjson's is
`dense-1m` at **1.479**. The shapes geomean is 1.015 because `dense-1m` alone outweighs three wins
(nested 0.789, escaped-1m 0.840, plus numeric 1.084 counted against us).

## What this does not claim

- **The held-out margin is small and not unanimous per round.** Run 2's per-round
  `ours/yyjson-digest` is 0.914, 0.897, **1.046, 1.100**, 0.929, 0.968 — a host-wide transient in
  rounds 3-4 favoured yyjson; run 1 had all six rounds below 1. The aggregate is below 1 in both
  runs; the margin is a few percent, not a tier.
- **Our endpoint is the validate-only build**, whose escape unit is proved
  (`validatePositions_ok_iff`) and whose body check is proved at the pinned body
  (`flatValidateBody_refines_proof`, `docs/json-validate-only-obligation.md` §5), with the
  emitted relation a retired premise.  "The certified default is 1.88" is **superseded**: 1.88
  is the old materialising build's number, the certified route in `docs/contract.md` §7.15
  remains `leanllvm_json_pipeline`, and this lane is the gate endpoint's default. The current
  certification is the pinned-IR record (`6c4d68f`): `nativeParserCorrect_IR` from
  `nativeRunObservableIR` under the single uninhabited premise `nativeTapeRunBridge`, with the
  former three assumptions retired; the IR-built gate is simdjson held-out geomean 1.0509, worst
  `locales-24k` 1.1905, and yyjson was not re-run. Installation and route remain
  `leanllvm_json_pipeline` until the lane is installed.
- **`dense-1m` is a real loss to yyjson** (1.479) and to simdjson (1.043); it is now the worst
  workload and the shape to attack, not a footnote.
- Comparators differ in their boundaries: simdjson retains its parser and copies inside the clock;
  yyjson reuses nothing and frees outside for `digest`, inside for `full`. Both **accept**
  noncharacters our fold refuses; no measured document contains one.
- The corpus differs from the one behind the 0.920 parity page: `nested-1m` reproduces exactly, the
  others are regenerated to the same shapes. Do not compare 0.925 here with 0.920 there as if the
  corpus were identical.

## Artifacts

`probes/bench/run/` and `probes/bench/run2/` (gate tables, rounds, manifests, build logs).

**Correction (30 November, later).** The 1.88 quoted here compares *our materialising path* with
simdjson's **parse+walk arm**, which materialises no Lean value. It is therefore not a
delivery comparison: the like-for-like measurement - the same Lean structure built on both
sides, conversion counted on both - is `LeanDelivery`, and its result supersedes this row for
any claim of the form "delivery is slower".

