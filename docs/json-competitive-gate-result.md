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

## The fix, and the gate re-run

Three changes, each measured alone before the combination: the noncharacter policy stops
being a second pass (one scan for the surrogate and the noncharacter together, an AVX2
filter on source bodies, and a whole-document skip when no `0xB7`/`0xBF` byte occurs); the
walk delivers the closing quote with the body so the sink stops rescanning expanded bodies;
and the sink calls are macros with the walk included directly, so per-event dispatch is not
a function call and the writer inlines.

| | before | after | bar |
|---|---:|---:|---:|
| arm A held-out parse | 513.3 us | **346.8 us (-32.4%)** | -20% met |
| held-out parse geomean A/B | 3.73 | **2.494** | - |
| gate geomean | 4.454 | **3.650** | <= 1.10 **missed** |
| worst workload | 6.31 | 4.67 | <= 1.25 **missed** |
| worst document regression | - | `numeric-1m` 4.5% *faster* | no document worse than 5% |

Per-candidate deltas confirm the mechanism: the fusion wins exactly on the string-heavy
documents (`unicode` 0.638, `api` 0.751, `log` 0.746) and is worth nothing on string-free
ones; the direct walk wins on event-dense `nested-1m` (0.697); the closing-quote change wins
on the escaped documents (0.763). The re-run is otherwise unchanged - same thresholds, same
protocol, same host class - and its verdict is the one above: **miss**.

**A pre-existing bug fell out of it.** The old scan advanced four bytes on a three-byte lead
that was not `0xEF`, so a noncharacter after a three-byte character was accepted where the
reference refuses (`"\u20AC\uFFFF"`). Refusal checks over 278 documents went from 276
agreeing with 2 behavioural divergences to **278 agreeing, offsets included**.

What remains, now that the three named terms are cheaper, is a re-attribution: the phase
probe measures the revised units, and the next largest term should be named before the next
change rather than guessed.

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

## Decision after the second miss (30 November 2026)

The handoff at `eb3cd9c` records: **hold the full native-body proof; authorise one bounded
architecture experiment.** The numbers that frame it: 3.650 → 1.10 needs about **70%** off
the candidate's end-to-end time; parse-only alone is **1.621×** on held-out and **2.390×** on
escaped, so a free fold on today's producer would still miss; and after the fixes the parse's
time is distributed across the walk core (35.4%), stage 1 (24.3%), record emission (17.7%)
and escape expansion (16.0%) — shares of the *candidate*, not of the gap.

**The experiment**: a block-at-a-time producer that consumes structural positions a block at
a time, carries grammar and string state across blocks, and emits final records as soon as
their kinds and spans are known — removing intermediate writes, rereads and repeated
dispatch across stages. Start on Unicode/escaped and a dense case; keep numeric as a
regression control; support all workloads and policy cases for scoring.

**The gates are unchanged**: the bar of −20% parse or −15% end-to-end with no priority
workload over 5% worse, then the full gate **unchanged**; and only **≤1.10 held-out and
≤1.25 on every priority workload** authorises the long proof, against an equivalent endpoint
with matching outputs.

**And the stop rule, which is the part a future reader needs**: if the fused prototype
improves but still misses, report the remaining gap and the *measured cost that could close
it*; if no such cost is identifiable, **stop this implementation line**. A fusion that is
faster and still 2× away, with nothing measurable left to attack, is an answer, not a
staging point.
