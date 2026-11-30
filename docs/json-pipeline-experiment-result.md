# The software-pipelined producer: measured, and it loses

**30 November 2026 · base `178acea` · host class EPYC 9B45 (8 vCPU, 2.696 GHz) ·
the predeclared bar: the producer 1.5x faster on at least two of the three
documents `dense-1m`, `nested-1m`, `escaped-32k`.**

The fused producer interleaved the stages at instruction level and was 1.35x
slower. This experiment keeps each stage's loop whole and pipelines them:
classify block N+1, then walk block N, from a small reusable position window.
The commit's schedule is not the problem, the scheduling of two stages on one
core is. The bar is missed on all three documents; the best pipelined variant
is still slower than the measured producer, and every step that makes the
pipeline tighter also makes it slower.

## What was built

`kernel/json/tape_pipe.c` is a second producer behind the same ABI
(`leanllvm_json_tape_pipe` beside `leanllvm_json_tape`), over its own copies of
the proved units at the same flags (`-O3 -march=x86-64-v3 -mpclmul -std=gnu11
-falign-loops=64 -falign-functions=64`). `kernel/json/tape_walk_pipe.c` is the
same walk text made resumable across a chunk: the grammar, the certified
stage-2 helpers, the sink and the refusals are the measured text; only the
entry-position source and a saved cursor are new. Stage 1 writes positions into
a window (1 KiB at a one-block chunk, grown only by the chunk) that is rebased
onto the walk's cursor, so the document-long entry array is never staged; the
escape list, UTF-8, the prefilter and the records are unchanged. `PP_CHUNK`,
`PP_SEQ` (stage everything first, one walk call) and `PP_NOCHECK` (omit the
boundary tests in the sequential form) are diagnostic builds.

## Measured

Six rounds x 21 reps per arm per document, one process, pinned to CPU 0, arms
alternating each round. Every round's two arms wrote identical records and
outcomes (`agree=1`, digests below). Steal 0 ticks on cpu0 and on the package
in every round; load 0.15; 2695.948 MHz throughout.

| document | measured ns | pipelined ns | speed-up | round medians (measured) | round medians (pipelined) |
|---|---:|---:|---:|---|---|
| dense-1m | 2 126 642 | 2 782 876 | **0.764x** | 2126612, 2131198, 2124689, 2126672, 2112029, 2137227 | 2790878, 2782096, 2776707, 2788014, 2766763, 2783657 |
| nested-1m | 3 388 205 | 4 196 428 | **0.807x** | 3536176, 3386352, 3377459, 3356837, 3444549, 3390058 | 4186683, 4196628, 4196227, 4168466, 4212031, 4198701 |
| escaped-32k | 55 012 | 68 127 | **0.807x** | 55092, 54853, 54932, 53951, 55373, 56174 | 68062, 68042, 68493, 67431, 68192, 68383 |

**The bar is missed on all three documents: the pipelined producer is between
19% and 31% slower than the committed producer, never faster.** In the bar's
own terms it reaches 0.76x / 0.81x / 0.81x against a requirement of 1.5x on
two of three.

## The chunk sweep: tighter is worse

Each row is a separate build of the same two arms, 4 rounds x 11 reps, arms
alternating, digests equal (24 agree rows per variant). The number is the
speed-up of the variant over the measured arm; below 1.0 is a loss.

| variant | dense-1m | nested-1m | escaped-32k |
|---|---:|---:|---:|
| 1-block chunk | 0.755 | 0.808 | 0.803 |
| 2-block chunk | 0.821 | 0.876 | 0.836 |
| 4-block chunk | 0.873 | 0.908 | 0.886 |
| 8-block chunk | 0.919 | 0.921 | 0.924 |
| 16-block chunk | 0.943 | 0.964 | 0.947 |
| 32-block chunk | 0.975 | 0.945 | 0.962 |
| 64-block chunk | 0.967 | 0.950 | 0.975 |
| sequential (`PP_SEQ`) | 0.960 | 0.953 | 0.956 |
| sequential, no boundary tests (`PP_SEQ PP_NOCHECK`) | 1.031 | 1.157 | 0.990 |

Two facts decide the result. First, the loss shrinks monotonically as the
alternation frequency falls and converges on the sequential figure: the
pipeline is paying a scheduling cost, and the cost is the only thing the
alternation contributes, because the sequential schedule is the best pipelined
schedule. Second, even the sequential diagnostic with the resume machinery
compiled out — no boundary test, no saved state — beats the measured producer
only on `nested-1m`, at 1.157x, and is at parity elsewhere. No point on this
axis comes near 1.5x.

The exception is informative: `seqnc` is not a pipeline, it is the measured
schedule with a walk whose state the compiler can keep in registers. Its
margin over `seq` (1.031 vs 0.960 dense, 1.157 vs 0.953 nested, 0.990 vs 0.956
escaped) is the price of the *possibility* of pausing: a resumable walk must
keep its container stack, cursors and token count live across a return, and
that displaces the grammar's registers.

## Why it loses: the measured mechanism

The probe build (rdtsc brackets, 21 calls; the brackets inflate both terms, so
shares not absolute times) puts stage 1 and the walk at, per call:

| document | stage us | walk us | stage share | fair pipelined ns |
|---|---:|---:|---:|---:|
| dense-1m | 551 | 2143 | 20.5% | 2 782 876 |
| nested-1m | 639 | 3397 | 15.8% | 4 196 428 |
| escaped-32k | 16.5 | 52.2 | 24.0% | 68 127 |

The two terms add; neither is hidden. That is the mechanism: within one core
the classifier and the grammar contend for the same front end, the same issue
ports and the same caches. The out-of-order window can overlap the tail of one
chunk's classifier with the head of the previous chunk's walk, but a chunk's
walk is hundreds to thousands of instructions and the producer is staged in
front of it in program order, so no window spans the pair. The only thing the
arrangement can save is the entry array's store-and-reload traffic, and that
saving is smaller than the I-cache and branch cost of switching between the two
code bodies every 64 to 1024 bytes.

The arithmetic caps the idea independently of the implementation. Stage 1 is
17.8-21.9% of the held-out call in the committed attribution
(`docs/json-arm-a-phase-attribution-after-fix.md`), so an overlap that removed
stage 1 *entirely* would give 1.22x on `nested-1m`, 1.28x on `dense-1m` and
1.27x on `escaped-32k` — below the bar before any overhead is paid. Perfect
overlap is therefore necessary and not sufficient; the bar also needs work
removed from the walk, and this experiment removes none.

## What would have to change

- **Two cores, not a different schedule.** Real overlap of the 16-24% stage
  term needs a producer thread feeding a queue on another core; a single core
  can only serialize it. Even then the dense and escaped documents need about
  another 10-15% off the walk to reach 1.5x.
- **Shrink the walk's per-event core, do not move it.** It is 35.4% of the
  held-out call and 35.2% of `dense-1m` in the committed attribution. The only
  walk-side lever this experiment exposed is the resume state (up to 15% on
  `nested-1m`), which argues for a non-resumable walk: a single-threaded
  producer is better served by the measured schedule plus a leaner walk than by
  any rescheduling of the two stages.
- **The entry-array saving is real but small.** Removing the document-long
  position array did not compensate for the alternation at any chunk size; the
  array's traffic is inside the stage-1 term already measured at 16-24%.

## Evidence

`probes/bench/pipeline/` holds the paired harness, the build and run scripts
and the analysis; `run-20261130/` holds `meta.txt`, `digest.txt`,
`rounds.tsv`, `probe.tsv` and the nine `sweep-*.tsv`. The harness links the
committed producer built from the pristine sources at `178acea` and the
pipelined producer as separate archives; both run the same ABI in one process,
and each round's untimed call checks the arms' records and outcomes before a
timed row is scored.

| artifact | sha256 |
|---|---|
| measured archive | `cfa0c9430c596d071adf63a7f5e494f22b85ae78a5d1d4f448a643ba0b20f72d` |
| pipelined archive | `a5c99a6e2825e2309ede2dbb9160ee39765580c36c6540c5e4b1595e3f2c7563` |
| pair executable | `df3bd7e7b528b55b67f607966004e1cea79898a23156e114557f75375de86251` |
| probe executable | `c4385624f3a1c6f07e0bea6cac5e7a02da84062f339faa05565662352f8fcfd7` |
| `tape_native.c` (measured) | `b27ca8229b437ad85569f39312b993c85b789efd55264a42b1cdd9318083cb8a` |
| `tape_walk.c` (measured) | `f4f00e2abd659b802cffa1c5352aec770ba51ea8e677d2a6ef445907f0abf1e6` |
| `tape_pipe.c` (experimental) | `0bab977681d379e8d5cacbdcb839efcc265b3489b3480c0062765f4d3b9169e0` |
| `tape_walk_pipe.c` (experimental) | `36a0e9abd679077621f469fd7a25b5b51bc8c0cae144679bce28416eb22268e7` |
| `pipeline-bench.c` | `e37f81f22f2d9d070f63203f91b5792ed834b66ff8f48d0acdbadec120ec898d` |

Digests are equal on every document and every round: `dense-1m`
`868b22e35dfaebb1` at 489 329 records, `nested-1m` `2f230641b1f797df` at
1 048 451 records, `escaped-32k` `3c441f6efcb0888c` at 5 473 records. The
measured archive is built from the committed sources and was never relinked
against a diagnostic object; the diagnostic builds are separate archives and
executables. The chunk sweep's builds differ only in the two compile-time
knobs.

The documents are the shapes the gate uses; their digests match the gate's
recorded `dense-1m` `d6ca4515...` and `nested-1m` `c0100892...`.

## Inferences, labelled

- That the two bracketed terms add rather than overlap is read from the
  bracketed sums against the fair call: the sum is within the probe's overhead
  of the fair time on all three documents. The bracket's own cost is not
  separately measured. **[INFERENCE]**
- The 1.22-1.28x perfect-overlap ceilings use the committed phase shares, not
  a share re-measured on this host; the shares are the same shape here
  (16-24% against 17.8-21.9%). **[INFERENCE]**
- The `seqnc` margin is attributed to the saved cursor keeping the walk's
  state out of registers; no assembly was read to confirm the spill count.
  **[INFERENCE]**
