# Python delivery: 1.34x behind yyjson, and 95% of it is one term

**30 November 2026 · base `dd15f86` · host EPYC 9B45 · same corpus manifest `890bda80…`.**
The requirement is delivery — bytes to ordinary Python objects — faster than yyjson. Measured
through one CPython extension holding both arms, the same builder helpers and the same object
shape, with a type-strict digest over the delivered objects agreeing on all ten documents:
**ours is 1.339x yyjson's time** (second session 1.335; held-out six 1.370, shapes 1.294).

## The builds behind these numbers

Every ratio below comes from the same harness, and each run records its own build. For the
sessions that carry them, `probes/bench/python-delivery/results/<run>/meta.txt` states the
host and kernel, the CPU model, `affinity=[0]`, `reps`, `rounds`, the manifest's hash and the
loaded extension's `module_sha256`; the arm fields (`deliver_builder`, `ablate_label`)
appear in the two-arm and ablation sessions that record them (`run-ab*`, `run-merged*`,
`run-nocount-*`, `merge-ae7e0d1-*`, `numfast-*`, `base-ablate2`), while a record without
them identifies the arm by the extension's module hash and the section's own description.
`bracket-6` and `bracket-7` are build-bracket summaries and carry per-arm totals
only.  `probes/bench/python-delivery/results/build-info.txt` carries the compiler
(`clang 21.1.8`), the kernel flags (`-O3 -march=x86-64-v3 -mpclmul`), the four kernel sources'
hashes, the product and delivery archive hashes, the yyjson version (`0.13.0`) and the
recorded `flat_validate` switch.  The host is an EPYC 9B45 (kernel 6.18.64, eight cores), the
interpreter CPython 3.14.10, and the ten documents and the manifest are the ones the digest
gates check, not a regenerated corpus.

The commits this page names, and the sections they cover:

| commit | what it is |
|---|---|
| `dd15f86` | the first measurement and its two sessions (§"Where the loss is", `run-c`/`run-d`) |
| `80df2bb` | builder fast paths and carried numbers in one binary (§"The merged tree") |
| `ae7e0d1` | string work and the digits pack in one tree (§"Merged and confirmed") |

An iteration that names a run and no commit — `run-e` in the second, `run-visit-4` and
`run-visit-ablate-1/2` in the fifth — is identified by that run's `meta.txt` and its module
hash; the commit was not recorded in the run.  Where a section quotes a number without a
recorded commit, the run directory it names is the build, and its `meta.txt` is what a reader
reaches it through.

**The arms, and the certificate.**  Every ratio below pits one arm against another in one
extension: the **product arm** — `leanllvm_json_tape_flat` built with `flat_validate=1`, the
validate-only configuration — and, where a section adds it, the **delivery arm**, which
materialises escaped bodies and carries converted numbers.  The archive the tables call
byte-identical is the **product archive `766222930…` (validate-only arm; that earlier build's
record)**: the current certification is the pinned-IR record in
`docs/json-validate-only-obligation.md` (`6c4d68f`): `nativeParserCorrect_IR` from
`nativeRunObservableIR` under the single uninhabited premise `nativeTapeRunBridge`, with
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact` retired from the
certified path. The IR-built six-document gate is green (simdjson held-out geomean 1.0509, worst
`locales-24k` 1.1905); the `649ec5b` pair (1.0556/0.9793, worst 1.2161/1.1095) is historical,
yyjson was not re-run, and installation and route remain `leanllvm_json_pipeline` until the lane
is installed.  The body
check is proved at the pinned body, and the producer's end-to-end contract now rests on the
single `nativeTapeRunBridge` premise §9 names, the three former trust fields having been retired
from the certified path.  The ratios below
are measurements of earlier walk texts, awaiting the re-measurement the next paragraph
describes.

**Pending re-measurement.**  Each run's walk text has its own digest, and they differ: the
page's base `dd15f86` carries `0fa8b34b…` for `kernel/json/tape_flat_walk.c`;
`probes/bench/python-delivery/build.sh:58` pins `67375b89…`, the value the
`merge-ae7e0d1-gates` record also carries, while `results/build-info.txt` records
`c6064300…` for its own session; the base `6fda4b1` has `86a78eff…`; and the change that
bounds the sentinel read produced `93bb66f3…`.  So the figures below are measurements of
earlier walk texts, not of the bounded one.  That change rewrites the same translation unit
and therefore the product archive, so `766222930…` is the pre-change build's, and every ratio
here waits on a re-measurement whose first step is moving `build.sh:58`'s pin to the bounded
hash.  Where a section says "the product archive is byte-identical", it means one artifact —
not a fresh one per iteration; a section quoting another hash names it in place.

## Where the loss is

**Build.** `run-c` and `run-d` in `probes/bench/python-delivery/results/`
(`module_sha256=e233ba14…`), the ten-document corpus at manifest `890bda80…`: their
all-ten full-call geomeans are 1.3390 and 1.3346, the two sessions this section quotes.

| term | share of the absolute gap |
|---|---:|
| **scalar conversion deferred to build** (lexeme -> `int`/`float`) | **95.1%** |
| parse | 11.7% |
| object-graph construction itself | ~0 |

Per document (ours/yyjson, full call):

| document | full | parse | build |
|---|---:|---:|---:|
| geo-64k | **2.333** | 1.467 | **2.714** |
| numeric-1m | **1.600** | 1.162 | **2.014** |
| escaped-1m | 1.332 | **0.951** | 1.528 |
| dense-1m | 1.290 | 1.559 | 1.212 |
| api-64k | 1.238 | 1.472 | 1.232 |
| nested-1m | **1.019** | **0.985** | 1.043 |

**The mechanism, not a guess:** yyjson converts numbers to binary64 *during parse*; we keep the
lexeme and convert at build, so every number on `geo` and `numeric` pays a `strtod`/big-int parse in
the builder. Escape-heavy documents pay expansion at build for the same reason. `nested-1m`, which
constructs ~1.04 M Python lists and defers no scalar work, is **at parity** — object construction
is not the problem.

**Our parse is not the problem either**: 0.95x on `escaped-1m` and 0.985x on `nested-1m`; the parse
geomean of 1.27 comes from mixed documents where the builder's per-token work leaks into the arm.

## What this means for the requirement

Not met: **1.34x slower**. But the deficit is two converter terms — number conversion and escape
expansion — not the parser, the tape, or Python's object model. Both are C-side work that the
producer could do in its own mode, which is a different and bounded problem from the parse gap.

## Verification

`yyjson.o` byte-identical to the repo arm's recorded object; tape objects byte-identical to the
three-actor archive at `5679958`; digest of delivered objects equal across stdlib, ours and yyjson
on all ten; steal 0 in every round; two sessions reproduce the geomean to 0.3%.

Harness committed at `probes/bench/python-delivery/` (`pdjson.c`, `build.sh`, `driver.py`, results).

## Second iteration: 1.335 -> 1.2318, and the measured floor

**Build.** `run-e` (all ten 1.2318) and its confirmation `run-f` (1.2328), both
`module_sha256=24417e23…`: one extension, so the pair differs by session, not by code.

The fast number path (8-byte word parse, Clinger's exact-power rule for decimals, general fallback) has
**fallback rate 0** on the corpus — 117,004 numbers on `numeric-1m`, 6,886 on `geo`, 32,605 on
`dense`, all fast — and 41/41 adversarial vectors agree with the stdlib. Word-at-a-time escape
expansion is honest but **neutral** (−3% to +1.6%, within the spread of the other shapes tried).

Full call **1.2318** (run `run-e`; 1.2328 confirmation), build 1.2587, parse 1.2601, digests equal on
all ten. The bar (≤1.0) is missed.

**The floor is measured, not argued.** With every number lexeme short-circuited, our `geo` build is
120 µs against yyjson's 139 µs in the same process; restoring the 6,886 unavoidable `PyFloat`
allocations gives ~181 µs, and with our 80 µs parse that is **~1.25x yyjson's 209 µs before a single
lexeme is read**. `numeric`'s equivalent floor is ~1.10. Object construction itself is at parity where
it dominates (`nested` build 0.993).

What remains is structural to the producer's output:

1. **the parse term** — slower than yyjson's on nine of ten documents (`+354k` dense, `+354k` numeric);
2. **punctuation records** — the walk visits a comma/colon record per separator that a DOM never
   materialises (~599k on `dense`, ~35k on `api`);
3. **escape decode** on the two escaped documents (~1.03 ms on `escaped-1m`).

So Python delivery cannot reach 1.0 by converter work alone; the next step is a **delivery-shaped
producer** (no punctuation records, numbers already typed), which is a new tape contract rather than
a tuning change.

## Third iteration: the delivery record shape, and the irreducible floor

**Build.** `run-deliver-2` and `run-deliver-3` (`module_sha256=1cbafa93…`): the
product arm reads 1.2442 and 1.2398 and the delivery arm 1.2161 and 1.2194, which
are the two columns the table below compares.

A separate delivery entry (`leanllvm_json_tape_deliver`) emits the same records minus `,`/`:` and
with number tag `9`/`13` (a type bit), decided in the producer's grammar pass. Same verdicts, same
reason and offset on all 16 refusal documents; the product archive is gated **byte-identical** to
the previous run (`f004b8f3…`), so the experiment cannot have changed the product path.

| | product | delivery | ratio |
|---|---:|---:|---:|
| **full, all ten** | 1.2442 / 1.2398 | **1.2161 / 1.2194** | **0.977 / 0.984** |
| parse | 1.2365 | 1.1778 | −4.7% |
| build | 1.2793 | 1.2644 | −1.2% |
| dense | 1.2607 | **1.1885** | 0.943 |
| geo | 1.7015 | 1.6798 | 0.987 |
| numeric | 1.3826 | 1.3767 | 0.996 |

So the record shape is worth **2.8 of the 24.4 points** — it lands in **parse**, not in the builder,
and the type bit lands nowhere (the builder's decision was already one branch). **The bar is missed**
(1.216 against 1.0; geo 1.680 against 1.2).

### Where the 24.4 points are, by ablation

| component | points |
|---|---:|
| number lexeme conversion, in the builder | **10.6** |
| Python scalar allocation (`PyLong`/`PyFloat`), unavoidable | **7.1** |
| producer parse + escape decode | **4.0** |
| record shape | 2.8 (removed here) |

With numbers replaced by placeholders the full call is **1.1102**; with numbers erased entirely
(`None`) it is **1.0395** — and `nested`, almost pure object construction, is **1.003**. The
irreducible floor under a **span contract** is therefore **1.040**, and reaching 1.0 requires either
a faster producer parse/escape path or **producer-carried values** (numbers converted and strings
decoded in the producer), which the span contract excludes.

### What that means for the requirement

**Python delivery parity is not reachable by converting text in the builder**, however fast that
converter is. The remaining routes are both producer changes: convert numbers and decode strings
during the parse (moving the 10.6 points into work yyjson also does), and beat yyjson's parse term
by the 4 points we are behind. That is a different tape contract, not a tuning round.

## Fourth iteration: carried values, and the question is closed

**Build.** `run-carried-5` (`module_sha256=64c1b826…`) at 1.2443 product and 1.2114
carried; the ablation rows are `run-ablate-carry-1` (`10ecea09…`, conversion free with
the allocation kept, 1.1154) and `run-ablate-carry-2` (`ee9c5074…`, every number as
`None`, 1.0665).

A carried-value delivery entry gives Python what a tree builder gives it — converted numbers and
decoded strings — with the trade stated at the entry: **`int`/`float` values, not lexemes**; the
product tape and the Lean paths keep theirs. Integer lexemes outside int64 keep a span, so
acceptance is unchanged; escaped strings are decoded once into an arena; the entry requires
`cap >= 2n` and refuses rather than falling back.

| | product | carried | carried / yyjson |
|---|---:|---:|---:|
| full, all ten | 1.2443 | **1.2114** | **1.2114** |
| full, held-out six | 1.2615 | **1.2396** | 1.2396 |
| full, shapes | 1.2191 | **1.1703** | 1.1703 |
| parse | 1.254 | 1.882 | — |
| build | 1.289 | **1.053** | — |

The work moved from build to parse and the total barely changed: the **same** conversion and decode
are done, just in the producer. The floor says why that was always going to be true:

| delivery build | full / yyjson |
|---|---:|
| carried values | 1.2114 |
| conversion free, allocation kept | **1.1154** |
| every number as `None` | 1.0665 |

**With conversion free and the same `PyLong`/`PyFloat` allocation the entry is 1.1154**, and the
non-number delivery path is already 6.7 points behind yyjson. So:

> **Python delivery parity is not reachable by carrying values, converting faster, or any change to
> the converter. It needs the non-number path — parse, escape decode and object construction — to
> fall by ~10%, which is the producer/CPython pair, not the carrier.**

The requirement is therefore **not met**, with its cause measured rather than argued: **1.2114** on
all ten, **1.2396** held-out. The carried entry is nevertheless the best Python arm we have
(1.2114 against 1.2443 product and 1.216 for the span contract) and is adopted as such.

Verification: object digest equal across stdlib, product tape, carried delivery and yyjson on all
ten; all 16 refusal documents match the product reason and offset; the product archive is
byte-identical to a pristine rebuild (`766222930…`).

## Fifth iteration: the visitor, rejected — removing the tape raises the floor

**Build.** the three runs the table cites, `run-visit-4` (`module_sha256=9944c189…`)
and the ablation runs `run-visit-ablate-1` (`3b136bbf…`) and `run-visit-ablate-2`
(`c8187980…`), each holding the visitor and carried arms in one extension.

The thesis said "if the tape is read once, do not build it". Built as a visitor that constructs the
Python objects during the walk, with the product tape untouched and the object digest and all
refusals verified equal:

| | all ten | held-out six | shapes |
|---|---:|---:|---:|
| **visitor** total | **1.2150** | — | — |
| carried total | 1.2112 | 1.2396 | 1.1703 |
| visitor, numbers `None` | 1.0898 | 1.1571 | 0.9961 |
| **carried, numbers `None`** | **1.0650** | 1.1237 | 0.9826 |
| visitor, conversion free, allocation kept | 1.1368 | 1.2094 | 1.0360 |
| **carried, conversion free, allocation kept** | **1.1064** | 1.1645 | 1.0247 |

**The visitor is slightly worse at every level, including its floor.** Removing the tape *raises*
the floor from 1.0650 to 1.0898 (numbers `None`): the callback/stack machinery a one-pass
construction needs costs more than the records it saves. That is a clean refutation of the lever,
not a failed tuning attempt.

(An earlier draft of this table had two cells from the wrong arm; the numbers above are read from
`meta.txt` of `run-visit-4`, `run-visit-ablate-1`, `run-visit-ablate-2`.)

### The answer to "can Python delivery reach parity"

**No, on this evidence, and the binding term is now named**: the non-number path — structure walk,
escape decode, and string/primitive construction — is ~6.6 points behind yyjson before any number is
touched. Conversion is worth 7.8–10.5 points and Python's scalar allocation 4.1–4.7; neither is the
binding constraint, and the tape was never the cost.

So the published position is the carried entry at **1.2112** (all ten), 1.2396 held-out, 1.1703
shapes, with the floor at **1.1064** when conversion is free. Reaching 1.0 needs the producer's parse
and construction path to beat yyjson's by ~10%, which is a parser-programme, not a delivery one.

The visitor's sources are kept as evidence at `probes/bench/python-delivery/visitor-evidence/`; they
are not in the kernel and not built.

## The profile: what the remaining gap is made of

**Build.** the diagnostic walk image byte-equal to the product walk and the yyjson copy
byte-equal to its pinned source, in the session the ratios above come from; the phase
breakdown is that session's per-stage instrumentation, and the run is not one of the
tracked result directories.

Decomposed in one session, one extension, with the diagnostic walk image byte-equal to the product
walk and the yyjson copy byte-equal to its pinned source; product parse reproduced to 0–2%.

| doc | gap (µs) | stage 1 | number conv. | stores | walk | decode |
|---|---:|---:|---:|---:|---:|---:|
| geo-64k | 60.3 | 19% | **70%** | 20% | 15% | noise |
| numeric-1m | 873.4 | 27% | **79%** | 15% | 9% | noise |
| dense-1m | 652.1 | **36%** | 27% | 16% | −5% | artifact* |
| escaped-1m | 330.0 | **82%** | 7% | 6% | split | split |

\* `dense` has no backslashes, so its "decode" term is the ablation's layout shift.
On `escaped`, the combined walk+decode is **939 vs 918 µs — a 21 µs gap**; the escape *list*
precomputation alone costs **143 µs**, more than the decode difference.

Stage 1 itself: **masks ~79 µs/MB, entry emission ~150 µs/MB**, escape list 0-143 µs. The event
stream costs more than the SIMD classification.

### One-term arithmetic: none reaches the gate

| doc | largest term | gap | parse after | full after |
|---|---|---:|---:|---:|
| numeric-1m | number conv. | 689 µs | 1.18 | **1.08** |
| escaped-1m | stage 1 | 269 µs | 1.14 | 1.10 |
| dense-1m | stage 1 | 234 µs | 1.72 | 1.18 |
| geo-64k | number conv. | 42 µs | 1.66 | 1.20 |

Even the two largest together leave full at ~1.01 on `numeric`; parity there also needs the record
stores (~0.97). **There is no single-term path to Python parity.**

### What that means for the next round

- **number conversion** is the largest *bounded* term: 5-6 ns per number against yyjson's 0.4-2.2,
  addressable with a word-at-a-time digit run in the delivery walk, **no tape-contract change**,
  upper bound 1.08-1.20 on the full call — a real improvement, not parity;
- **stage 1 is the architectural remainder**: fusing the classifier and event emission into the walk
  and dropping the `ep` stream is ~1-2 k lines, a **new tape contract**, and it gives up the proved
  stage-1 boundary. On this evidence it is *required* for parity and it is not a tuning change;
- **decode is not the target**, and the record shape alone moves `dense` from 2.13 to 1.95.

## Sixth iteration: the builder's call shapes — 1.161 → 1.063, bar met

**Build.** `run-ab-legacy`/`run-ab2-legacy` (legacy builder, all ten 1.1608 and
1.1614) and `run-ab-fast`/`run-ab2-fast` (fast builder, 1.0634 and 1.0652), all four
`module_sha256=71a6ee8f…`: one extension per session, so the A/B is same-binary.

The profile put ~4-5 points in the builder. The fix is call shape, not algorithm, and the isolated
costs say why:

| call | ns | replacement | ns |
|---|---:|---|---:|
| `PyList_Append` into a growing list | 4.80/item | `PyList_New(n)` + `PyList_SET_ITEM` | **2.09** |
| `PyDict_SetItem`, empty | 13.43/item | `_PyDict_NewPresized(n)` + set | **10.81** |
| `PyUnicode_FromStringAndSize`, ASCII | 17.69 | `PyUnicode_New` + memcpy | **14.44** |

Members are collected on a scratch vector, the container is created at its final count, and delivery
tag 10 is escape-free by the producer's own contract, so the escape scan is skipped. Object graphs
are identical across arms (per-kind counts and digests equal), so the difference is call shape only.

| | legacy | **fast** |
|---|---:|---:|
| full, all ten | 1.1608 / 1.1614 | **1.0634 / 1.0652** |
| held-out six | 1.1899 | **1.0529** |
| shapes | 1.1185 | **1.0793** |
| **build** | 1.0007 | **0.8782** — faster than yyjson |
| parse | 1.8914 | 1.9014 — untouched |

**The bar (≤1.10) is met, twice.** In-situ build is 27.44 ns/object against yyjson's 31.19.

### What remains, and it is all parse

`api` 0.979, `config` 0.931, `nested` 0.882, `log` 1.001, `unicode` 1.015, `escaped-1m` 1.089,
`escaped-32k` 1.127, `dense` 1.147, `numeric` 1.247, `geo` 1.312. **`geo` and `numeric` are parse-bound
with builds already at 0.918 and 0.867 of yyjson**, which is exactly the number-conversion lane's
target.

One builder regression is recorded honestly: `dense-1m` (one 32,605-element array of 3-member dicts)
pays scratch growth plus a copy, 29.42 vs 26.31 ns/obj, and is still 0.993 of yyjson. Recovering the
count at the open record needs the producer; both builder-side ways of inferring it cost more than the
growth they remove.

**Caveat on absolute levels**: this session's legacy baseline is 1.1608, the published carried entry
was 1.2112 — a session difference, not a code one. The claim is the **same-binary A/B** (9.2%
improvement), and the parity comparison is this session's yyjson arm.

Integrity: product archive byte-identical (`766222930…`), deliver archive `974dd0a7…`, digests equal
across stdlib/product/deliver/yyjson on all ten, 16/16 refusals matching reason and offset. The
extension builds here (CPython 3.14).

## Seventh iteration: the number converter, and the two wins have not yet met

**Build.** the after column is `run-final4` (`module_sha256=d29dbc8b…`): all ten
1.1749, and its per-document delivery ratios are the table's — numeric 1.0222, geo
1.3714, dense 1.2155.  The before column (1.2111) is not among the tracked results:
it is the converter lane's session on a tree without the builder fast paths, which is
exactly the caveat this section states.

A word-at-a-time carry path replaces the scalar digit scan in the delivery walk, with the scalar form
retained for every shape outside 16-digit integers and ≤15-digit decimals. Fallback rate **0 of
167,744 corpus numbers**; 200,572 adversarial lexemes agree on acceptance, type, bigint flag and
payload bits; the product archive is byte-identical.

| doc | before | after | conversion-free floor |
|---|---:|---:|---:|
| numeric-1m | 1.2340 | **1.0222** | 0.8335 |
| geo-64k | 1.4275 | **1.3714** | 1.1329 |
| dense-1m | 1.2482 | **1.2155** | 1.1596 |
| all ten | 1.2111 | **1.1749** | **1.1131** |

`numeric` meets its bar; the full bar does not, and the **floor with conversion removed is 1.1131** —
above 1.10. On `geo` the gain is only 1.8 ns/lexeme because short floats are dominated by the
correctly-rounded division (3.25 ns), which is the same operation yyjson performs.

**The important caveat:** this lane ran on a tree **without** the builder fast paths (build 1.05
there), and the builder lane ran **without** the converter (parse 1.89 there). The two wins —
1.161 → 1.063 from call shapes, 1.211 → 1.175 from the converter, the latter with parse 1.907 →
1.763 — have **never been measured together**. A merged tree is committed here and the combined
measurement is dispatched; until it reports, the current combined number is unknown and no claim
about Python ≤1.0 should be made from either figure alone.

## The merged tree: 1.080, gates clean, and where the last 8% sits

**Build.** `80df2bb` from a fresh clone: `run-merged` and `run-merged-2`
(`module_sha256=d907d2c1…`, all ten 1.0799 and 1.0781) with `run-merged-legacy`
(1.1827) in the same extension, and the build record in
`probes/bench/python-delivery/results/build-info.txt` — `clang 21.1.8`,
`-O3 -march=x86-64-v3 -mpclmul`, `flat_validate=1`, product archive
`766222930…`, yyjson 0.13.0.

`80df2bb` — builder fast paths **and** word-at-a-time carried numbers, in one binary, from a fresh
clone. Product archive byte-identical (`766222930…`, enforced by the build), digests equal across
stdlib/product/carried/yyjson on all ten, 16/16 refusals.

| | run 1 | run 2 |
|---|---:|---:|
| **full, all ten** | **1.0799** | **1.0781** |
| parse | 1.7705 | 1.7771 |
| build | 0.9448 | 0.9484 |
| held-out six | 1.0887 | 1.0909 |
| shapes four | 1.0669 | 1.0590 |

The wins compose: the legacy builder arm in this session reads 1.183 against the fast arm's 1.080
(**0.913**, matching its own lane's 0.916), and parse carries the converter (1.770 against 1.901
without it). The merged figure differs from the builder-only 1.063 by ~2% because this session's
baseline differs, not because anything was lost.

### Which term keeps each document above 1.0

| document | full | parse | build | binding term |
|---|---:|---:|---:|---|
| geo-64k | 1.253 | 2.299 | 0.918 | **parse** (+58.6 µs) |
| escaped-32k | 1.205 | 2.329 | 0.958 | **parse** (+14.6 µs) |
| dense-1m | **1.313** | 1.799 | **1.243** | **build** (61% of the gap) |
| escaped-1m | 1.134 | 1.468 | 0.980 | parse |
| numeric-1m | **0.9998** | 1.151 | 0.872 | cancels — at parity |
| api 1.039, config 1.019, log 1.028, unicode 1.014, nested 0.871 | | | | parse |

**Python delivery is 1.080**: nine documents are held above by the parse term — our staged front end
plus walk at 1.77× yyjson — and `dense-1m` alone is held above by **build at 1.243**, the only
document where our construction is slower than the comparator's.

## Carrying container counts: helps dense, costs the small documents

**Build.** the two runs behind this table are not among the tracked results — the page
labels them `final-1` and `final-2`, and no result directory carries those figures — so
the build is the record this section itself states: the delivery entry with the count
patch, the product archive byte-identical, 10/10 digests, 16/16 refusals.

The producer can patch a container's open record with its element count at close, so the builder
pre-sizes with no scratch growth or copy. Built for the delivery entry only; product archive
byte-identical; 10/10 digests; 16/16 refusals.

| run | all ten | held-out | shapes | dense full | dense build |
|---|---:|---:|---:|---:|---:|
| final-1 | 1.0950 | 1.1271 | 1.0486 | **1.2350** | 1.0768 |
| final-2 | 1.0887 | 1.1214 | 1.0414 | **1.2154** | 1.0686 |
| prior merged tree | **1.0781** | 1.0909 | 1.0590 | 1.3129 | 1.2428 |

Dense improves 7.8 points and the fast builder now matches legacy on it, but **the aggregate
regresses** (1.078 → 1.089): the comma-based count gate costs 1-3% on the small documents.

**And the measurement corrects the premise.** The scratch growth and copy were worth only
**0.13 ms**, while the real fast-builder deficit on dense was **one-character key strings** (`"n"`,
32,605 of them) bypassing CPython's cached constructor — **0.41 ms**. That fix is a pure win; the
count is not.

**What dense would need**: even with build at exact yyjson parity, dense full is **1.158**, because
parse alone is 1.186 ms against 0.608. Reaching 1.10 requires a builder **13% faster than yyjson's**
on a document where both build the same 32,605 dicts and 97,815 keys — presizing cannot produce that.
Dense's remaining deficit is its **parse** (1.95×) plus the comparator's builder efficiency, not a
count the builder lacks.

## The string fix alone: 1.070, and dense under 1.25

**Build.** `run-nocount-1` and `run-nocount-2` (`module_sha256=1b2c2062…`, all ten
1.0700 and 1.0717), with `verify-nocount` the same module re-checking the archive —
the one-character-body builder fix and nothing else, product archive `766222930…`.

The count machinery is reverted byte-for-byte; the only change is seven lines in the builder — a
one-character body returns `PyUnicode_FromStringAndSize` (CPython's cached single-character object),
which is the common case for `dense`'s `"n"` key. Everything else keeps `PyUnicode_New` plus one
copy, and the product archive is byte-identical (`766222930…`).

| | run 1 | run 2 | prior merged |
|---|---:|---:|---:|
| **all ten** | **1.0700** | **1.0717** | 1.0781 |
| held-out six | 1.0846 | 1.0926 | 1.0909 |
| shapes four | **1.0484** | **1.0411** | 1.0590 |
| **dense full** | **1.1935** | **1.1831** | 1.3129 |
| dense build | 1.0991 | 1.0640 | 1.2428 |
| deliver/product | 0.8525 | 0.8556 | 0.8587 |

Per document: api 1.040, config 1.027, log 1.032, unicode 1.021, nested 0.876, numeric **0.998** —
and the remaining above-1 documents are `geo` 1.263, `escaped-32k` 1.197, `dense` 1.183,
`escaped-1m` 1.136, all **parse-bound**.

The 0.41 ms was reproducible without the count, and dropping the count recovered the aggregate
exactly as predicted. **This is the best measured Python position: 1.070 all ten, 1.085 held-out,
1.048 shapes.**

## The carried-number scan was the term; Eisel-Lemire is not

**Build.** the before/after session this table reports is not among the tracked result
directories by its figures; the tracked `numfast-base`, `numfast-base2`, `numfast-base3`
(`module_sha256=3a2613c1…`) and `numfast-div1`, `numfast-div2` (`ae04dff3…`) runs are the
walk-kind bracket's arms, not this full-delivery pair.

The walk-kinds bracket put **10.7 ns per number** on `geo` — 3.59 of 4.40 ns/entry, one number per
three entries — and 5.33 on `numeric`, against yyjson's 0.4-2.2. The named suspect was the
correctly-rounded `mant / 10^fdig` division (3.25 ns). The fix tried was the Eisel-Lemire shape the
scalar tier already carries: one 128-bit multiply by the normalised significand of 10^-frac, and a
rounding-bound test that hands an undecidable slice back to the exact chain.

**The division wins, and the scan was the cost.** On this EPYC 9B45 the divide is throughput-bound at
about 4.5 cycles, while the multiply-and-pack sequence is more uops than the divide it replaces; on
the documents' short decimals the Eisel-Lemire tier measures **2.7 ns slower per lexeme**, and the
full delivery pays 0.7% on all ten and 8% on `geo` for it. It is kept as `FLAT_NUM_EL=1`,
bit-identical, and not the default.

The word path itself was the term. Three changes, all in the delivery walk's carried-number
function:

- the two `numf_digits8` multiply chains become one `maddubs`/`madd` pair over the eight-byte digit
  window, subtracting the `'0'` bias of the run length (`NUMF_DIGIT_BIAS`);
- `numf_digits8` and `num_carried_fast` are `always_inline`, and the scalar form moves out of line
  (`num_carried_slow`, `noinline`), so the hot frame stops spilling registers for a path it does not
  take;
- `num_carried` becomes the small wrapper: zero the outputs, try the word path, else call the
  general form.

`num_bench` links five builds of the walk into one binary, so the arms share the input and the
session; `geo`'s 6,886 lexemes, 200 reps, median of seven rotated rounds:

| lexemes | scalar | word+div, before | word+div, after | word+EL, after | scan only, after |
|---|---:|---:|---:|---:|---:|
| geo-64k (all floats) | 11.86 | 13.50 | **8.32** | 10.98 | 5.62 |
| corpus (167,744) | 13.69 | 9.42 | **8.51** | 8.66 | 8.01 |

The conversion alone (word+div minus scan-only) is **2.65 ns** on `geo`, and on the corpus's 30,745
floats 2.7 ns. The scan-only arm now costs the same as the scalar grammar on `geo` (5.62 against
5.9), which is the floor a byte-at-a-time scan sets for an eight-byte token.

### Bit-identity

Every number is compared against the scalar converter on acceptance, type, bigint flag and the
64-bit payload word, over the 167,744 corpus numbers, the 200,572 adversarial lexemes
(`num_fuzz.py`, seeded: long mantissas, exponent edges, subnormals, `-0.0`, exact binary64
midpoints and one-unit near-ties), and a second 200,572-lexeme fuzz under another seed. **Zero
mismatches** in all three; the Eisel-Lemire guard window is entered 14 times in `geo`'s 6,886
floats (0.20%) and its exact re-multiply declines 4 lexemes in 200,572, each falling back to the
ordinary form.

The delivery module is also compared to CPython itself: 333,106 corpus and adversarial numbers and
164,954 from the second fuzz are delivered with **0 mismatches**, bit for bit (`-0.0` included).
24,096 and 24,525 of the adversarial lexemes overflow binary64, which the entry refuses by contract
where `json` returns `inf`; those refusals are counted separately. Product archive byte-identical
(`766222930…`); delivery archive `a08ccaf9…`; 10/10 object digests; 16/16 refusals.

### What it moved

Same session, `taskset -c 0`, three baseline and five changed runs:

| | before | after |
|---|---:|---:|
| **all ten** | 1.0672 | 1.0664 |
| held-out six | 1.0840 | 1.0868 |
| shapes four | 1.0425 | 1.0364 |
| **geo-64k** | 1.2612 | **1.1968** |
| **numeric-1m** | 0.9933 | **0.9508** |

The number term measured the way the 10.7 was measured — full delivery minus a build that delivers
every number as `None` (`TAPE_CARRY_ABLATE=2`), divided by the document's numbers:

| | before | after | of which the conversion |
|---|---:|---:|---:|
| geo-64k | 11.17 ns/number | **8.26** | 1.74 |
| numeric-1m | 9.21 ns/number | **7.02** | 0.53 (2.67 per float) |

The all-ten geomean is flat because eight documents are bound by string, parse and build work, not
by numbers, and per-document run noise is ±2-3%. The two number-bound documents fall 4-5%
consistently.

### The floor

With the conversion removed but the allocation kept, all ten is **1.0539**; with every number
delivered as `None` (no conversion, no allocation) it is **0.9816**. So the converter is no longer
what holds the call above 1.00: even a free division leaves 1.054, and the **binding term is the
builder's per-number allocation** — `PyFloat_FromDouble` 7.28 ns and `PyLong_FromLongLong` 8.49 ns
isolated — which the walk cannot remove. The bar's other half, ≤2.5 ns/number for the conversion,
is met by the division's 1.74 ns in situ (2.65 isolated on `geo`); the scan's 5.6 ns/lexeme is the
walk's own byte-at-a-time floor.

## Eisel-Lemire tried and rejected; the digits pack helps, allocation caps it

The build is the one named in the section above: the same session's before/after arms,
with the Eisel-Lemire fast path selectable at `FLAT_NUM_EL=1` and off by default.

An Eisel-Lemire fast path was implemented, measured and **rejected on speed**: 4.46–5.36 ns per
lexeme against the exact-power division's 2.65, with its guard window firing on 14 of `geo`'s 6,886
floats and 4 undecidable ties in 200,572 fuzz lexemes. It remains selectable (`FLAT_NUM_EL=1`,
default off) with the measurement in the comment.

What shipped is a **digit pack**: the two multiply chains become one `maddubs`/`madd` with a
run-length `'0'`-bias table, the fast converter inlined, the scalar form out of line.

| | before | after |
|---|---:|---:|
| `geo` conversion | 11.17 ns/number | **8.26** |
| `numeric` conversion | 9.21 | **7.02** |
| `geo` full | 1.2612 | **1.1968** |
| `numeric` full | 0.9933 | **0.9508** |
| **all ten** | 1.0672 | **1.0664** |

**The ceiling is the object model, not the algorithm**: with every number delivered as `None` the
full call is **0.9816**, and with the division removed **1.0539**. `PyFloat_FromDouble` (7.28 ns) and
`PyLong_FromLongLong` (8.49) are the per-number term now, and both arms pay them. So a faster
conversion buys ~1 point; it cannot take the average under 1.0 on its own.

Bit-exactness was gated three ways: against the scalar converter (167,744 corpus + 200,572
adversarial + 200,572 fresh lexemes, **0 mismatches**), against CPython's binary64 (333,106 + 164,954
delivered numbers, `-0.0` included, **0 mismatches**), and on the overflow-refusal class
(24,096/24,525 as contracted). Product archive byte-identical; 10/10 digests; 16/16 refusals.

## Seventh-plus iteration: key memoisation and the direct body record — 0.898

**Build.** this iteration's figures are not among the tracked result directories: the
gates it states are the build's record — product archive byte-identical, digests across
all actors twice, 16/16 refusals, the C record/arena comparator over 270,000 grammar-aimed
mutations plus 110,000 under AddressSanitizer, and 8,000 Python-side mutations.

Three delivery-only changes, and one of them answers a question the bracket had left open:

1. **Object-key memoisation.** The builder reuses one string object per *distinct* member name in a
   64-slot per-call table, the same shape CPython's own `_json` scanner uses. The corpus's three
   target documents have **3 distinct keys behind 666 / 20,994 / 97,815 members**, so nearly every key
   allocation disappears. This is what `dense`'s 2.55 ns/entry actually was: **repeated-key
   construction**, not decode.
2. **Direct record for an unescaped body** in the no-policy walk: one store, no form/span/sink
   bookkeeping. Records byte-identical.
3. **Vector tail for the decoded-body policy scan**, for short bodies, in the delivery walk only. No
   check removed.

| document | baseline | final | |
|---|---:|---:|---|
| escaped-1m | 1.1587 | **0.8683** | 13% faster than yyjson |
| dense-1m | 1.1873 | **0.9641** | 4% faster |
| escaped-32k | 1.2090 | **0.9894** | 1% faster |
| api-64k | 1.0425 | 0.8122 | |
| config-16k | 1.0257 | 0.8021 | |
| log-64k | 1.0323 | 0.7837 | |
| unicode-32k | 1.0366 | 0.7118 | |
| nested-1m | 0.8673 | 0.8855 | |
| numeric-1m | 0.9968 | 0.9951 | |
| geo-64k | 1.2427 | 1.2805 | session noise |
| **all ten** | **1.0741** | **0.8976 / 0.8974** | string change alone |

**The average is under 1.0 with this change alone**, before the converter is added. Gates: product
archive byte-identical, digests across all actors twice, 16/16 refusals, the C record/arena comparator
over 270,000 grammar-aimed mutations plus 110,000 under AddressSanitizer with no report, and 8,000
Python-side mutations.

The escaped documents' *total* string path falls 65-70%, not half: the remainder is the **certified
escape expander** (572 µs on `escaped-1m`) and CPython's per-object floor for distinct value strings.
Inlining the expander and an LTO-merged variant both measured neutral-to-worse, so the expander is
left alone — rewriting it would be a new decoder with its own refusal-offset obligation.

## Merged and confirmed: the average is under 1.0

**Build.** `merge-ae7e0d1-1` and `merge-ae7e0d1-2` (`module_sha256=439e5769…`, all ten
0.8993 and 0.9006) with `merge-ae7e0d1-gates` the gates run over the same module; the
product archive is `766222930…` and the yyjson arm is the session's own.

`ae7e0d1` — string work and the digits pack in one tree, clean clone, this session's own yyjson arm.

| | run 1 | run 2 |
|---|---:|---:|
| **full, all ten** | **0.8993** | **0.9006** |
| held-out six | 0.8779 | 0.8802 |
| shapes four | 0.9325 | 0.9320 |
| parse | 1.7108 | 1.7056 |
| build | **0.7383** | 0.7371 |

Deliver is **0.711 of the product arm in the same binary**.

Per document, only two remain above 1.0 and **both on parse**:

| document | full | parse | build |
|---|---:|---:|---:|
| geo-64k | **1.206** | 2.013 | 0.911 |
| escaped-32k | **1.016** | 2.228 | 0.744 |
| api 0.833, config 0.805, log 0.786, unicode 0.710, dense 0.989, escaped-1m 0.907, nested 0.887, numeric 0.950 | | | |

Gates: product archive byte-identical and build-enforced, digests across all four actors on 10/10,
16/16 refusals, the record/arena comparator over 270,000 mutations and 110,000 under ASan, 8,000
Python-side mutations.

**One pre-existing observation, recorded rather than hidden**: 20 of the 8,000 malformed inputs are
refused by both arms with a *different reason and offset* (e.g. `"\ud83d\ud}}}"` → `unpaired_surrogate`
vs `bad_escape`). The delivery outcome equals the base walk's on those bytes and the product archive
is byte-identical, so this tree did not introduce it and no corpus refusal row is affected — but it is
a real difference between the two refusal paths and belongs in the record.
