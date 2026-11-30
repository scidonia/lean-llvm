# Stage 1 on a second core: wins above ~100 KiB, loses below

**30 November 2026 · base `6e1e961` · host `stage1-parallel-01a21253`, EPYC 9B45.**
The pipelining experiment showed the single-core schedule cannot remove the stage term. This one
asks whether a second core can, and where the crossover is. It can, and the crossover is a number.

## Result (per-call, arms alternating, six rounds, 29 documents, 145/145 digests agree)

| document | A µs | threaded `T/A` | staged twin `D/A` |
|---|---:|---:|---:|
| dense-1m | 2131.8 | **0.668** | 0.813 |
| nested-1m | 3406.1 | **0.696** | 0.818 |
| escaped-32k | 65.9 | 0.667 | 0.391 |
| api-64k | 101.2 | 0.903 | 0.769 |
| config-16k | 24.1 | **1.754** | 0.759 |

**The policy this measures is per size**: threaded above ~100 KiB, the single-thread batched
producer below. Threaded vs its own staged twin crosses at **100.1 KiB** (dense 105.3, nested
89.2, escaped 106.8); against the measured producer the break-even is 48.6 / 35.9 / 12.9 KiB.
The raw thread on 16 KiB loses 1.75x, so the bar's 16 KiB clause is met by the policy, not by the
thread.

## What the stage term is

Direct `S1/A` bracket: 23.4% dense, 18.9% nested, 23.2% escaped, 26.8% api, 27.7% config. The
concurrency contribution alone (`T/D`) is 0.821 dense (1.22x) and 0.848 nested (1.18x), against
perfect-overlap ceilings of 1.31x and 1.23x. `T/A` exceeds the stage-only ceiling because the
batched entry-word layout also **drops the document-long position array** - `D/A` 0.813/0.818
single-threaded. So a by-product of this experiment is a staging layout improvement that does not
need a thread at all.

## Contract consequence

A per-call pthread pair costs roughly 20-25 µs of wall-clock and pays only above ~100 KiB. A
session that parses smaller documents must select the single-thread path by size or hold a pinned
pair. If a pair is held it must be pinned to **distinct physical cores**: pinning the producer to
the consumer's SMT sibling measured 1.120 (dense) and 1.019 (nested) instead of 0.651/0.689,
erasing the win. The measurement does not justify a pool: the single-thread batched path is faster
for small documents, and creation cost is negligible where the win is hundreds of microseconds.

## Limits

Valid documents only: the derived array walk's refusal paths were not differentially checked (the
29-document check covers acceptance and records; the gap-recovery adaptation is measurement-only).
The probe is C-only, with the caller's record buffer preallocated, so the Lean adapter, tape
allocation and fold are outside these ratios. The measured arm is the committed producer at the
pipeline lane's build hash (`cfa0c943…`); no equality with the older `74af3ba` objects is claimed.
