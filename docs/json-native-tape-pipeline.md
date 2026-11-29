# The native tape pipeline behind a Lean entry: measured, and bounded

**29 November 2026 · `LeanLLVM/JSON/ParseNative.lean`, `kernel/json/tape_*.c`,
`probes/bench/NativeTapeCheck.lean`, `probes/bench/native-tape.sh`.**
Entry renamed `parseBytesNativeTape` to avoid the mask-skip entry's `parseBytesNative`.

## What it is

The proved stage-1 units (`s1_block`, `entry`, `utf8`, with the escape expander), the
no-event walk driving a sink, a packed record writer, and an `@[extern]` adapter — behind
`parseBytesNativeTape`, returning a status and a packed buffer of 64-bit records
(`kind | start<<4 | stop<<34`), with no copy: the records are the byte array's tail.

ABI: `leanllvm_json_tape_native(ByteArray, maxInput, maxDepth, maxTokens) -> ByteArray`.
Output `[0..8)` status/reason/found/literal, `[8..16)` offset, then records. Status is
`ParseError`'s four outcomes in its order; a staging allocation failure panics the runtime
rather than inventing a fifth outcome. Input is runtime-owned for the call and released by
the adapter; output is caller-owned. Pure C: no runtime entered, no lock, no state.

## The measurement

Paired against the shipped entry on one host, one process per trial, arms alternating,
`taskset -c 0`, five trials of 21 repetitions, digests checked after the timed region,
`steal = 0` on every round:

| shape | bytes | tokens | shipped ms | native ms | ratio |
|---|---:|---:|---:|---:|---:|
| dense | 1,048,576 | 489,329 | 65.869 | **3.595** | 0.055 |
| escaped | 1,048,576 | 110,377 | 31.527 | **3.941** | 0.125 |
| numeric | 1,048,576 | 74,899 | 22.483 | **1.181** | 0.052 |
| nested | 1,048,576 | 1,048,451 | 146.094 | **8.001** | 0.055 |
| **suite** | 4,194,304 | — | 267.526 | **16.799** | **0.063** |

**15.9× on the suite, 4.20 ms/MiB** against the *unfixed* entry (267.53 ms), two runs
agreeing at 16.05–16.80 ms.

Re-measured on a tree that also carries the byte-level fixes, the shipped arm falls to
167.13 ms and the ratio becomes **9.9×**, with the native absolute unchanged:

| shape | shipped, fixed | native | ratio |
|---|---:|---:|---:|
| dense | 48.84 | 3.71 | 13.2x |
| escaped | 21.61 | 4.05 | 5.4x |
| numeric | 12.40 | 1.16 | 10.5x |
| nested | 84.77 | 8.01 | 10.5x |
| suite | 167.13 | 16.92 | 9.9x |

The two levers are partly additive: the fixes halve the shipped arm on that host and the
native path's cost does not move. Projected onto the gate host's speed ratio (171.93 ms
shipped, ~1.55x faster than this Xeon), the native entry lands at **≈10.9 ms** — the first
measurement inside the 9-11 ms range that closing the competitive gap requires, and a
projection, labelled as one, until a gate-host pair exists.

It did **not** reach the ≈3 ms that the tape producer's 1.4 ns/token implies
(3.60 / 3.94 / 1.18 / 8.00 against 0.72 / 0.39 / 0.46 / 1.43): the sink-driven validating
walk costs ~5–6 ns/token in callback dispatch plus an 8 MiB buffer per call, and the
split between those two terms is **inference, not measurement** — no counter isolated
them.

## The differential

372 documents, **zero behavioural divergences**: identical decision, token count, every
kind and every span on all 372. 317 agree exactly; 55 differ only in the `Reject`
constructor or offset, which `Parse.lean`'s own docstring calls diagnostic. The one
accept/refuse divergence the first run exposed — the reference's noncharacter policy,
absent from the measured walk (13 documents accepted natively) — is closed by a policy
layer in the writer, which only ever refuses where the reference refuses.

## The trust boundary, which is the whole evidence

- **proved units**: `s1_block`, `entry`, `utf8` and the escape arithmetic;
- **not proved**: the walk (its `Rows` is a hypothesis; the refinement obligation is
  stated over a *pinned body*, not this object), the packed writer, separator recovery,
  the closing-quote scan, the noncharacter policy, the reason mapping, the staging
  arithmetic, and the `@[extern]` ABI (observed at build and run);
- **no artifact pin**: the archive and exe are reproducible by the script but no
  certificate binds either.

So the equality claim is a **differential over 372 documents**, and on no other input.
"The walk is proved" is not a claim of this work; the tape's accepts and tokens are the
walk's behaviour as observed.

## Integration notes

- The name collision is resolved: the new entry is `parseBytesNativeTape`; the mask-skip
  entry keeps `parseBytesNative` in `PublicNative.lean`.
- The walk is the Python experiment's sink derivative (`0f34d61`), because the fold
  version at `kernel/json/stage2_noevent.c` drives no sink.
- `lake` does not treat `moreLinkArgs` as an input, so `native-tape.sh` removes the exe
  before rebuilding; otherwise a rebuilt archive leaves a stale binary and misreports.
- The measured shipped arm **was** `parseBytesRev` (65.87 ms dense matches the 65.53
  measured for that entry elsewhere); an earlier note in the lane's report claimed
  `51be2fd` had no `parseBytesRev`, which is false (`Parse.lean:760`).
