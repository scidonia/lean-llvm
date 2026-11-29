# The competitive position: what each element costs, and how a win is possible

**29 November 2026 · measured at `7a832d3` · benchmarked entry `9d976f8`.**
Every number here is either measured on one host with the arms alternating, or marked
**estimate**. Where a figure is an instance's rather than a machine type's, the text says
so. The artefacts behind the rows are named at the end.

## 1 · The elements

| element | produces | representation | allocations per token | measured ns/token | proof status | on the shipped path? |
|---|---|---|---|---|---|---|
| Lean entry, tape (`parseBytesRev`) | tokens: kind + span | `List Token`: cons + record + a second spine from `reverse` | **3** | **~134** (1206.4 us held-out) | **proved**: `parseBytesRev_eq`, sound and complete | **yes** |
| Lean `decodeTape` + fold | `Value` tree | boxed inductives; copied, unescaped strings; `Nat`/`Int`/`Float` | one node per value, plus strings | **~267** (2407.6 us) | proved: `decodeTape_correct` | on demand |
| C stage-1 units (`s1_block`, `entry`, `utf8`) | masks, entry positions, UTF-8 verdict | flat arrays, SIMD | 0 | ~1.4 ns/token class (12 GB/s) | **proved** per unit | no |
| C tape producer (`TapeBaseline.cpp`) | the same tape as the entry | flat 12-byte records into a caller array | 0 | **~1.56** (0.76 ms per MiB dense) | not proved | no |
| C walk (`stage2_noevent.c`) | sink events | direct, no aggregation | 0 | 20% of the wheel's call | **not proved**; its `Rows` is a hypothesis | wheel |
| Python builder (`module.c`) | CPython objects | `PyDict` / `PyList` / `PyUnicode` / `PyLong` | one per value or container | **~30** (268 us) | **not proved** | wheel |
| yjson 0.3.3 | Python objects | the same C-API objects | one per value | **~14** (129.2 us) | — | competitor |
| simdjson 5.0.5 DOM | flat 8-byte-node tape; strings borrowed | array of nodes | 0 per node (arena) | **~4.7** (42.5 us) | — | competitor |

Two facts carry the whole situation:

- **allocation per token is the discriminator.** Three allocations become zero between
  the Lean tape and the C producer: 134 ns becomes 1.6 ns per token. That single
  difference is the 28x tape gap.
- **the proved and fast element contributes 6% of the Python path.** The element that
  contributes 54% — CPython construction — is unproved. Proof and speed coincide only
  where the work is smallest.

A note on borrowing: the tape already borrows. Tokens are spans into the caller's bytes;
nothing is copied. Lean needs no lifetime discipline for this, because the tape indexes
the input rather than owning part of it. What the tape does not do is stop allocating.

## 2 · The gap, by observation

| observation | ours | best competitor | ratio | like-for-like? |
|---|---:|---:|---:|---|
| flat tape | 1206.4 us | 42.5 (simdjson DOM tape) | **28x** | same class of observation, different representation — boxed list against a flat array |
| Python values | 268 us (wheel) | 129.2 (yjson) | **2.1x** | yes |
| decoded tree (both materialised) | 2407.6 us | 86.6 us (simdjson tree) | **27.7-28.2x** | **yes** - both build an owned tree; an upper bound, since Lean's strings are `List Nat` and its containers are spines |
| scan alone | ~1.4 ns/token | ~4.7 ns/token | **we are ~3x faster** | yes, at the stage boundary |

The 50–57x figure that appeared earlier is **not** in this table, because it divided a
boxed copied tree by a flat tape with borrowed strings. It is a cross-representation
figure and is labelled as one wherever it appears.

## 3 · How a win against yjson is possible

**A win means at most 116 us per held-out document** — ten percent under 129.2.

### (a) Python values, current wheel: 268 us

| lever | saves | after |
|---|---:|---:|
| float fast path (18.8% of the wheel, short-decimal common case) | ~20 us | 248 |
| pre-sized containers (no dict growth) | ~15 us | 233 |
| fused builder (no per-event indirection) | ~5 us | 228 |
| walk at the C producer's rate (54 to 36 us) | ~18 us | 210 |
| staging passes trimmed (16 to 8 us) | ~8 us | **~202** |

**~202 us, still 1.7x behind.** These are estimates, but every one is bounded by a
measured share, and their sum cannot reach 116. Construction is about 104 us of yjson's
129.2; we would have to build the same objects for less than a tuned C builder, which
the profile gives no evidence we can do.

### (b) Python values, construction at yjson's rate

`36 (scan + tape) + 104 (construction) ≈ 140 us` — about 8% behind. Our scan advantage is
roughly 20 us, which is smaller than the tolerance we would need. **A marginal win is
possible only if construction beats yjson's rate by about 20%**, and that has not been
demonstrated on any shape.

### (c) The tape as the product

Our C tape on the held-out corpus is **~36 us** (estimate, scaled from the 0.76 ms per
MiB dense row) against yjson's **129.2** and simdjson's **42.5** — a **3.6x win over yjson
and a 1.2x win over simdjson**, on the observation where our code is native, flat and
allocation-free.

That is not an improvement to be earned; it is what the current artefacts say, with one
caveat: **the 36 us has not been measured on this corpus.** It is a scaling estimate from
the 1 MiB rows, and the first thing to do is replace it with a measurement.

## 4 · The plan this implies

1. **Measure the C tape on the held-out corpus.** One session on one host, the same 24
   documents, arms alternating. This either establishes the 3.6x claim or ends it.
2. **If it holds, compete on the tape.** For a consumer that wants validated spans — an
   Arrow/pandas-style builder, a C++ or Rust program, a database loader — we are faster
   than simdjson's DOM parser and 3.6x faster than yjson's equivalent job. That is a
   defensible product claim today, and the only competitive claim the evidence supports.
3. **For Python objects, aim at parity, not victory.** Fund the float path, pre-sizing and
   the fused builder as one bounded iteration, with a predeclared target of at most 1.2x
   yjson. If it misses, record the miss and stop.
4. **Do not fund**: a builder proof (a CPython object-model formalisation, research scale),
   a native kernel for the scan (2% of the Lean entry), or a SIMD classifier. None of them
   addresses an allocation cost.

## 5 · Thresholds, recorded before the runs they judge

The handoff at `39aab65` asks that each acceptance threshold be written down before the
measurement it governs. These are recorded here, and a run that fails them says so rather
than being reinterpreted:

| trial | threshold | baseline it is measured against |
|---|---|---|
| byte-level fixes (BOM, punctuation, literal prefix) | the suite must fall by at least the sum of the two locally measured levers, within paired noise; no shape more than 2% slower | the current entry's paired rows on the same host, same session |
| a native string-body scan replacing `scanCharsEnd` | at least **5%** lower summed public-entry time, larger than paired noise, with all four existing ceilings retained | the **corrected** scalar entry (i.e. after the byte-level fixes), same host, alternating |
| a packed tape | at least the delta the fair, equal-observation comparison reports, and no shape regressing beyond spread | the list tape with the same downstream observation |
| a competitive claim against a validated native tape | same corpus, comparable acceptance and refusal semantics, both arms validating | our own entry and the candidate on one machine |

A trial that misses its threshold is closed with the measured bound, not retried toward the
number.

## 5 · Open measurements, and what would change this document

| question | lane | what it changes |
|---|---|---|
| C tape on the held-out corpus, measured | pending | turns the 3.6x from estimate into a claim, or kills it |
| the three source fixes at the entry | `EntryFixes` | if they land, the suite's absolute rows drop by up to 48% and the tape ratio in section 2 moves with them |

### Measured since this page was first written

- **The materialised tree, both sides.** simdjson driven to an owned tree (copied
  strings, exact integers, reserved vectors) against our `decodeTape` tree: **27.7x
  and 28.2x** on the held-out documents, two sessions, `steal 0.0%` every round. That
  replaces the 50-57x cross-representation figure as the materialised claim, and it is
  an upper bound on an equal-node-weight comparison - our strings are `List Nat`, its
  are `std::string`, and its containers are reserved vectors where ours are spines.
- **A packed variant, with the write strategy fixed.** The earlier failure was the
  store, not the representation: eight `ByteArray.push` calls per record. A single
  `Array UInt64.push` of the packed word costs **8.45 ns** per record where eight pushes
  cost 26.9, and the equal-observation ratios on one host, two runs, become dense
  **1.450 / 1.409**, escaped **1.152 / 1.149**, numeric **1.079 / 1.064**, nested
  **1.670 / 1.540**, suite **1.480 / 1.401** - **no shape regresses**, so this variant
  satisfies the no-regression threshold that closed the previous one. The eight-push arm
  reproduces the old failure (numeric 0.958 / 0.946), which is the control that says the
  delta is the store.
  **A list-taking caller pays it back**: materialising the view costs 28.6-54.2 ns/token,
  +77.2 ms on the suite, cancelling most of the gain on dense and nested. The measured
  win belongs to the direct fold, not to a `List Token` caller.
  **The bound is now a refusal, not a corruption.** Records are 4-bit kind + 30+30, which
  holds to 2^30-1; the entry refuses above it (`parsePacked_refuses_above_bound`), so a
  caller-supplied `maxInput` above 1 GiB is refused by the packed entry where the list
  entry would accept - a stated divergence rather than the silent span corruption the
  earlier 30-bit analysis found.
  Proved: `view_push`, `fold_eq_foldl_view` for every step and initial state (the view
  appears only on the right), and the adapter composition. **Not proved**: the parser's
  mutual simulation against the reference descent - `SpecV`/`SpecE`/`SpecM` are stated,
  and the digest equality on the corpora is evidence, not that theorem.
- `Array UInt64` is **boxed** in Lean 4.35.0 - one heap object per element - so the
  prototype used `ByteArray` with explicit encoding. An `Array UInt32` carrier may halve
  the push count per token; untested.

### Where the entry's time actually goes

Attribution by callgrind over exactly `parseBytesRev` (no PMU on the instance), plus
measured single-lever A/B swaps, all on the same host:

| rank | cost | share | mechanism |
|---|---|---:|---|
| 1 | punctuation tests via generic `Option` equality | **28.7%** | two `Option`s allocated per test, through a closure; 2.06 M tests on nested |
| 2 | BOM test `bs.take 3 = literal ...` | **15.1%** | `ByteString.take 3` converts the whole input to ~1,048,576 conses to compare three bytes |
| 3 | token tape | **43.7%** of the entry (54.5% nested) | 96 bytes per token: record 24 + span 24 + cons 24 + reverse cons 24 |
| 4 | literal pattern `.toList` per call | 3.4% | 69,904 conversions on dense |
| 5 | string body scan | 6.7% (38.8% of escaped) | ~117 instructions per byte, Nat/boxing-bound |
| 6 | number scan | 4.8% (42.4% of numeric) | ~142 instructions per byte |
| 7 | whitespace skip | **~0 recoverable** | 92 instructions per call, 0-1 bytes skipped; an FFI call costs more than the skip saves |

Two of those are **defects, not design**: the BOM test and the punctuation test allocate
whole-input structures to compare fixed bytes, and the `HasPrefixB` pattern converts
itself on every call. Applied alone, each was measured; together they are **-48.4% of the
suite** (95.95 of 186.03 ms) and nearly additive. They need no new theory: a byte
comparison and three direct reads, each with an equality lemma.

That reorders the plan this page used to argue:

1. **the two byte-level defects** - the largest measured gain available, and the only
   one that is a source fix rather than a representation change;
2. **the packed tape** - 1.28x on the suite, ~1,000 lines with a view;
3. **a native string-body scan** - the only candidate that survives instruction counting:
   38.8% of escaped, and about 63% of escaped *after* the fixes, with a windowed model
   already proved.

The skip is disconfirmed on the way: instruction counts and the mask kernel's paired rows
(+0.1%, -1.2%, -3.1%, -1.4% across the four shapes) say no native whitespace operation can
help this descent.

## 6 · The blunt summary

**We can win, but not at the job yjson does.** We are faster than both competitors at
producing a validated tape — the observation our native code already produces — and we are
slower at turning a tape into Python objects, which is yjson's entire product and where a
tuned C builder has already spent its effort. Choosing the tape as the deliverable turns a
2.1x loss into a 3.6x win without another line of proof; choosing Python objects requires
out-building yjson at construction, which no measurement in this tree supports.

The profile adds one thing this page did not know when it was written: **before any of
that, half of the entry's time is two bugs.** A three-byte check that conses a megabyte and
a byte comparison that allocates an `Option` are worth more than every native experiment in
the repository so far, and they cost an afternoon and two lemma statements.

## Provenance

- Gate rows and paired ratios: `probes/bench/gate-9d976f8/`, `docs/json-public-profile.md`.
- Tape against simdjson DOM, and yjson: `probes/bench/same-machine/`,
  `docs/json-pipeline-performance.md` (the same-output section).
- The wheel's decomposition: `experiments/python-loads/timing/profile/` on `exp/python-loads`.
- C tape producer: `probes/bench/TapeBaseline.cpp`,
  `probes/bench/tape-baseline-transcript.txt`.
- Stage-1 units: `tests/json-units-bench/`, `docs/json-pipeline-performance.md`.
- Packed tape and materialised tree: pending, as section 5 states.
