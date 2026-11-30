# The Lean fold was overhead per record, and removing it is 5-8x

**30 November 2026 · base `178acea` · host `fold-spike-01a21253`, EPYC 9B45.**
`docs/json-allocation-contract-result.md` left two independent terms. This spike removes the
second: the Lean consumer over packed records, measured at **8-9x the same fold in C**.

## Result (fold only; parse outside the clock, every arm folds the same tape)

| document | records | shipped | F2 (kind byte, unboxed) | x | F2 / C |
|---|---:|---:|---:|---:|---:|
| dense-1m | 489,329 | 3803 µs | **509 µs** | **7.47** | 1.43 |
| nested-1m | 1,048,451 | 7315 µs | **1355 µs** | **5.40** | 1.00 |
| escaped-32k | 5,473 | 46.6 µs | **5.5 µs** | **8.53** | 1.26 |

Paired same-round spread 7.45 (7.07-8.36), 5.41 (5.37-5.45), 8.50 (7.74-9.42); the 2x bar
with 2.7-4.3x margin. Digests equal on all arms and documents (12/0 against the reference
parser). Six rounds, 21 samples, pinned CPU 0, steal 0, constant MHz.

## Why, from generated code rather than inference

- **The shipped fold** (`summaryLoop`) has **138 call sites per body**: `lean_nat_big_add` x28,
  `lean_big_usize_to_nat` x29, `lean_dec_ref_cold` x59, and three small-object allocations -
  a boxed `Nat` index with bounds-checked reads and a rebuilt `Summary` per record.
- **The variant** has **exactly three calls**, all after the loop exits (the returned pair and
  its boxes). Inside: no calls, no allocations, no bounds checks; cursor, count and digest are
  registers; the tag dispatch is a jump table.
- **Read width was never the cost.** The eight byte loads of F1 compile to one `movzbl`,
  because only `&&& 0xF` of the word is used. F2 - reading the kind byte only - ties F1
  (7.47 vs 7.04 on dense). The win is removing the `Nat` index, the per-byte bounds check and
  the per-record `Summary`.
- **The loop shape mattered**: do-notation `while` compiled through the monadic `repeatM`
  machinery and boxed its state; tail recursion on `USize`/`UInt64` scalars does not.
  That was decided before measuring.

## What remains, bounded

Both folds now sit near FNV-1a's serial `imul` dependency (3 cycles per tag): F2 is
1.64x/1.17x/1.61x the dependency floor, C 1.15x/1.16x/1.28x. So at most **1.43x dense and
1.26x escaped** remain to reach C, **1.00x nested**, and nothing beyond the FNV floor. A
branchless tag table is the only plausible residual lever; an unrolled strided reader would not
move a dependency-bounded loop.

## What this does to the tape endpoint

In ratio space the summary is `parse + fold`; the fold's share was about 1.16, now about 0.17:

    arm A, before   2.49 (parse) + 1.16 (fold) = 3.65
    arm A, after    2.49 (parse) + 0.17 (fold) = ~2.66

**The tape endpoint's remaining gap is now almost entirely the producer.** That is the one
claim this spike cannot make: the producer term is `PipelineSpike`'s.

## The obligation before it becomes the shipped fold

`summaryOfTapeKind` is stated as `summaryOfTape t` and replaced at codegen with
`summaryOfTapeKindImpl`; the erased proof is the tape's `16 + 8 * count` size invariant,
derivable from `decodeNativeOut`'s `count := (out.size - 16) / 8`. So the landing is:

1. prove the implementation computes the same `Summary` as the shipped fold (the `@[implemented_by]`
   trust made a theorem);
2. make the shipped `summaryOfTape` the proved statement with the fast implementation;
3. re-measure the tape endpoint under the gate harness, where the expectation is ~2.66x, and
   only then read the endpoint's verdict.

Until step 1 lands, this is a measured implementation beside the proved one - used by the bench,
not by the product.

## Verification and caveats

Per-sample bracket holds two `IO.monoNanosNow` externs (~60-80 ns, common to all arms, ~1% on
escaped-32k); the C arm reads its count back inside its timed core, making Lean/C ratios
conservative. Measured build untouched by diagnostics (exe hash identical before rounds, after
rounds, after analysis). Evidence in `probes/bench/fold/run-main/`.

**Correction (30 November, later the same day).** The "1.25-1.62x its arithmetic floor"
figure below counts a 3-cycle floor that serial FNV-1a cannot reach: the recurrence is
`xor` then `imul`, 4 core cycles per tag. At the measured core clock the shipped fold is
**0.985x its true floor** - it is already at the arithmetic limit, and only a different
function (independent lanes; 3.80x) is cheaper. See `docs/json-digest-contract-decision.md`.

## Decision

The consumer term is **closable by craft**: 5.4-8.5x measured, with the residual bounded by a
known dependency and the next step named. It does not by itself clear the gate - the producer
still carries ~1.85-2.0x - and it is worth landing on its own terms, because a tape a Lean
program may keep is a product, and its consumer should not cost seven times C's.

## Landed, and measured on the endpoint

`5231c45` ships the fast fold with `summaryOfTapeFast_eq : summaryOfTapeFast t = summaryOfTape t`
proved for every `NativeTape` (footprint `[propext, Classical.choice, Quot.sound]`, no `unsafe`,
no `sorry`), and the linked object contains `summaryOfTapeFast` and no `summaryOfTape`.

Endpoint on `fold-landing-01a21253`, six rounds, digests 96/0 and 16/0: **held-out summary
geomean 2.372x** (was 3.675x), parse-only 3.296x, shapes 1.208x.

The attribution is the fold's own share, which fell from about **half** the call to **12.6%**:
api-64k parse 136,962 ns, fold 140,000 -> 19,676 ns, summary ~277,000 -> 156,638 ns.

**Caveat, and it changes how any ratio here must be read.** The same committed producer measures
parse-only 2.494x on one host and 3.296x on another, because the comparator's baseline moves:
simdjson's parse is ~39 us/MiB on the second host and ~55 on the first, while our parse is
unchanged. simdjson dispatches its kernel at runtime, so a ratio is only meaningful beside the
host, the kernel it selected, and a same-session baseline. Cross-host ratios are not
comparisons, even on the same machine type.
