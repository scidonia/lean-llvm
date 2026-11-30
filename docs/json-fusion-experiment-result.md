# The fused producer: built, measured, and it stops the line

**30 November 2026 · base `1e41630` · host `fused-producer-01a21253`, EPYC 9B45.**
The handoff's one bounded architecture experiment, executed; the bar and the stop rule were
recorded before it in `docs/json-competitive-gate-result.md`.

## What was built

`kernel/json/tape_pos.h` — a block-at-a-time entry-position stream with two deliveries: one
position per `ctz`/`blsr`, and a buffered form using the measured `entry_b8` emitter into a
72-word L1 buffer with an out-of-line refill. `kernel/json/tape_fused.c` — the fused
producer behind the tape ABI: the same classifier, entry word, escape list and walk text,
with fresh records written as each kind and span becomes known, plus
`leanllvm_json_stream`, a **distinct checksum-only streaming API** that writes no tape.
`tape_walk.c` gained a position-source macro layer; the array path is token-identical.
Ablation builds exist for every phase.

## Measured (6 rounds × 21 reps, alternating, steal 0, digests equal 10/10)

| row, held-out geomean | fused / arm A |
|---|---:|
| parse | **1.353** (repeat 1.318) |
| tape + fold | **1.312** (repeat 1.284) |
| stream, distinct API | 1.014 of arm A's tape+fold |

The first position delivery was 2.02× slower; outlining the refill recovered it to 1.32×,
and the buffered block form still loses. **Fusion is slower than the unfused pipeline.**

## Why

The ablation split of the fused call: core 28.6%, tape+fold 24.4%, classification 21.4%,
expander 20.8%, escape list 1.8%, policy 1.0%. Interleaving classification, record emission
and the expander with the grammar costs more than the entry-stream traffic it saves: the
stages lose their tight block loops and their ILP. The walk core stayed where it was.

## The decisive number

**Correction (30 November).** The 1.849× figure below was derived by composition and is
wrong. A direct bracket (`docs/json-allocation-contract-result.md`) puts allocation + copy +
FFI + adapter at **1.9% of the parse** and credits the 1.849× to the **Lean fold**, which is
8-9× the same fold in C. The stop decision stands, for a better-stated reason: the producer
is ~1.9-2.0× and the Lean consumer ~1.8×, independently. It is the `n`-word tape allocation plus the adapter, and it is
producer-independent: **a tape-producing producer cannot reach 1.10 on this host even if its
own code took zero time.**

For the streaming endpoint, the marginal return of removing phases cannot reach the gate
either: it needs about 40% off, its largest phase is 37.9%, and deleting that entire phase
leaves **1.14× simdjson, still above 1.10**.

Against simdjson, same process and host: arm A tape+fold 1.809×, fused tape+fold 2.369×,
fused stream 1.830×. The Lean pair reproduces the gate (3.724× vs 3.650 recorded; worst
4.614 vs 4.673; numeric 0.438 vs 0.456), so the harness is consistent.

## Decision

**Stop this implementation line.** The stop rule asks a fused prototype that misses to name
a measured cost that could close the gap. There is none:

- the tape endpoint is unreachable **at its ABI** before any producer work (1.849×);
- the streaming endpoint has no phase ≥40% and removing its largest entirely still leaves
  1.14×;
- the large phases are the required grammar, classification, record and expander work.

A producer behind this contract cannot be competitive on this host. A different result would
require a different parser architecture — one that does not allocate its output per call and
does not cross an FFI boundary per document — which is a new programme, not another patch of
this one.

## What survives

- **`leanllvm_json_stream`**, the checksum-only streaming API, is a sound distinct endpoint
  at 1.83× simdjson — not a route to 1.10, but a defined product with a measured cost.
- **`numeric-1m` at 0.44×** remains the one priority workload where a proved operation beats
  simdjson, and it is unaffected by this experiment.
- The **certified Lean parser** and its 1.46×-faster entry are untouched by any of it.

## Caveats

`geo-64k` has one slow round (ratio range to ~2.1). The record-ablation build was discarded
— removing stores made the call 20–35% slower, a layout effect — so the tape term is the
paired `F2-summary − F2-stream` difference instead, and `analyze.py` says so.
