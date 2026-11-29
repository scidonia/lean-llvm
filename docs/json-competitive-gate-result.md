# The competitive gate, run: **miss**

**29 November 2026 · source `d9991ad` · host `gate-competitive-01a21253`, EPYC 9B45.**
Gate and thresholds were recorded before the run in `docs/json-competitive-gate.md`.

## Verdict

**Miss.** The Lean native tape is **4.454× slower than simdjson** (held-out geomean of
paired ratios, 6 rounds × 21 reps, arm order alternating, steer 0 every round, load
0.05–0.19). Nine of ten priority workloads exceed the 1.25 ceiling. Per the handoff's
decision table, the long proof is **not funded**; the evidence below chooses the next
implementation change instead.

| document | A ms | B ms | ratio |
|---|---:|---:|---:|
| api-64k | 0.2381 | 0.0570 | 4.179 |
| config-16k | 0.0606 | 0.0128 | 4.765 |
| escaped-32k | 0.1188 | 0.0189 | **6.307** |
| geo-64k | 0.1797 | 0.0835 | 2.151 |
| log-64k | 0.2309 | 0.0464 | 5.015 |
| unicode-32k | 0.1087 | 0.0189 | 5.761 |
| dense-1m | 4.976 | 1.052 | 4.730 |
| escaped-1m | 3.304 | 1.105 | 2.995 |
| nested-1m | 9.599 | 4.017 | 2.389 |
| **numeric-1m** | **1.155** | **2.535** | **0.456** |

Held-out geomean **4.454**; worst workload **6.307**; the only win is **numbers**, where
simdjson takes 2.535 ms/MiB and we take 1.155.

## Where the loss is

**Parsing, not consumption.** Parse-only alone is 3.73× on the held-out set (shapes: 3.29,
2.62, 2.94, 0.31), and A's fold is 32–52% of its summary time against B's 27–45%. Removing
the fold entirely cannot bring 3.73 to 1.10.

The shape of the loss — worst on `escaped-32k` and `unicode-32k`, mildest on `nested` —
points at per-document staging and string work rather than at the record writer: the
native path copies the input into a padded buffer and runs the UTF-8 stage and the walk
per call, where simdjson reuses one parser and one buffer across calls.

## What this settles

- the native pipeline is **9.9× faster than our Lean entry** and **4.45× slower than
  simdjson**; both numbers are now measured on the same kind of host with the same
  observation;
- "competitive with simdjson" is **not** supported for this structural consumer, and the
  gate's own rule forbids funding the long proof until it is;
- our advantage is real where the scanner dominates and simdjson is weak: **numeric**.

## Harness defect found, material

`d9991ad` cannot build its own pair executable as committed: `structural-bench.sh --build`
calls `native-tape.sh --lib-only`, which that script rejects; no `moreLinkArgs` names
`structural_ptr.o` (`undefined reference to leanllvm_bench_bytearray_addr`); and no
`moreLinkArgs` carries simdjson. The lane compiled the archive itself, added the missing
link inputs and made arm order switchable through `STRUCTURAL_ORDER`; the patches are to
be committed, and until they are, **the pair executable is not reproducible from the tree**.

## What the next change should be

Not another fold, and not a proof. The measured candidates, in order of the evidence:

1. **per-call staging**: simdjson reuses a parser and a padded buffer; our native path
   copies and pads per call, and the escaped and unicode documents are where that shows;
2. **the UTF-8 stage** on documents that are mostly strings — `escaped-32k` at 6.3× is the
   worst row;
3. **numbers stay**: the one win, and it is the operation we already proved.

## The fix experiment, predeclared

The diagnosis in flight attributes arm A's parse to per-phase terms; whichever term it names
as largest, the fix is tested under this rule, recorded before the attribution is known.

**Candidate fixes, by the hypothesis each answers**

| hypothesis | candidate |
|---|---|
| per-call allocation of a buffer sized by input | retain one padded buffer and its capacity across calls, as the simdjson adapter does |
| the copy-and-pad itself | parse in place when the tail can be read safely, or pad once per call rather than per parse of a reused buffer |
| walk dispatch per event | a table or fused dispatch, measured against the same walk with only dispatch changed |
| escape list / expand on string-heavy documents | reuse the escape scratch, or fold the expander into the walk |

**Acceptance, before the gate is re-run**

- the change is built as a separate arm, same compiler and flags as the measured one, with
  archive and executable hashes recorded;
- **improvement bar**: arm A's held-out parse time must fall by **at least 20%**, or the A/B
  held-out geomean must improve by **at least 15%**, with **no priority document regressing
  more than 5%**;
- if the bar is met, the full gate is **re-run unchanged** — the same thresholds, the same
  protocol, the same host class — and the verdict is whatever it returns;
- if the bar is missed, the change is reported with its measured delta and the next candidate
  is chosen from the phase table, not from preference;
- a fix that improves the ratio without clearing the gate is recorded as progress with the
  residual named, never as a pass.

**What the rule forbids**: comparing a fixed arm measured on one host against an unfixed arm
measured on another; re-running only the documents that improved; and moving the gate's
thresholds after seeing the number.
