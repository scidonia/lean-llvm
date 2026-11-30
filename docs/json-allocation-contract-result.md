# Does the output contract cost us? Measured: no — the consumer does

**30 November 2026 · base `8d21ba3` · host `alloc-contract-01a21253`, EPYC 9B45.**
This experiment overrides an estimate in `docs/json-fusion-experiment-result.md`, which
credits **1.849×** to "the fixed tape wrapper". That figure was derived by composition and it
is wrong: the wrapper is 1.9% of the parse. The correction is below, and it changes what is
left to attack.

## The wrapper, bracketed directly

Held-out six, ns per call, arms through the same Lean collector; the identity closes exactly
on A's parse (394,822 ns).

| component | ns | share |
|---|---:|---:|
| **producer** | **387,319** | **98.1%** |
| record copy | 6,320 | 1.6% |
| allocation | 948 | **0.2%** |
| FFI | 230 | 0.1% |
| adapter | 4 | 0.0% |

A fresh `16 + 8n` ByteArray costs 300–370 ns because the freed block and its pages are
reused in the gate's steady state. **Ownership is not the term.**

## The five arms, against simdjson (paired, 6 × 21)

| arm | parse-only | parse + fold |
|---|---:|---:|
| A — fresh buffer, Lean fold | 2.494 | 3.675 |
| **V1** — retained buffer, Lean fold | 2.501 | 3.676 |
| **V2** — caller-owned buffer, Lean fold | 2.489 | 3.657 |
| **V3** — session arena, **C fold** | 2.487 | **1.852** |

V1 and V2 change *who owns* the bytes and move nothing, because the consumer still folds a
Lean `ByteArray`. V3 changes *who folds* and removes **1.823×** (A/B − V3/B in ratio space);
what remains, 1.852×, is the producer — consistent with the earlier C-side 1.809×.

**The credited 1.8× is the Lean consumer**: folding the packed records and applying
`stepRecord` costs about **140 µs per held-out document, 8–9× the same fold in C**. Its share
of the parse-plus-fold call is 1.02–2.78 per document (geomean 2.03).

## So what is actually left

| term | size | removable? |
|---|---:|---|
| producer (classify, walk, escape, records) | **~1.9–2.0×** | only by a different parser architecture — the fused attempt made it 1.35× *worse* |
| Lean fold over the tape | **~1.8×** | only by not returning a Lean structure — i.e. V3, which is the already-defined streaming endpoint at 1.83× |
| allocation, copy, FFI, adapter | **0.028× combined** | not worth removing |

The two terms are **independent**, and removing either leaves the other above the gate. The
tape endpoint carries both; the streaming endpoint carries only the producer.

## Contract consequence of V3

A single-threaded session owns a C arena grown to the high-water mark and never freed; a call
writes the tape there and returns only `status | count<<8`; the records are valid only until
the next call; a Lean caller holds **no buffer and no Lean-side structure**, cannot retain
the records, and may consume them only through the session's own C fold (or an equivalent C
traversal) before the next call. That is a different product from `Tape` — which a Lean
program can hold, pass around and traverse — and it is in effect the checksum endpoint.

V1 is the Lean-compatible alternative: a reused borrowed buffer plus an explicit count, valid
until the next call. It preserves `Tape`-style traversal and keeps the 1.8× fold. **The cost
is who folds, not who owns.**

## Two Lean-ABI facts measured on the way

- an extern whose result is **unused** is eliminated — `v2_run` had to return a value the
  consumer consumes, or it did not run;
- a **pure** extern applied to constants is hoisted into a `lean_once_cell` — `v3_count 0`
  returned the first document's count forever.

So the smallest *working* ABI threads the result through the consumer; a naked `count` or
`status` return is not enforceable in Lean. Any future contract must account for that.

## Verification

Digests equal on every arm and document: `check` 24 docs 240/0, held-out 60/0, self-check
181/0, shapes 40/0, every timed row `agree=true`. V3 folds through a C replica of the same
`stepRecord`; A/V1/V2 through the Lean `summaryOfTape`. Hashes and host state in
`probes/bench/alloc-contract/`.
