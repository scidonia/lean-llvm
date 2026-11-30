# The escape documents clear 1.0: the producer stops checking what the materialiser reads

**30 November 2026 · base `f01a4a0` · host EPYC 9B45 (`yjson-arm-01a21253`) · corpus
manifest `890bda80…`.**

`docs/json-lean-delivery.md` left two documents above 1.0, both string work: `escaped-1m` 1.043 and
`escaped-32k` 1.007. This page records where that cost was, the change that removes it, and three
sessions of the delivery pair on the changed tree. Both documents are now below 1.0 in every
session.

## Result

Three sessions of `probes/bench/value-pair.sh --rows` on one executable
(`sha256 251b0a9b…`), six rounds, 21 samples per row, pinned CPU 0. Every round reported
`steal_ticks=0`; load1 was 0.27–0.72.

| session | `escaped-32k` | `escaped-1m` | held-out geomean | shape geomean |
|---|---:|---:|---:|---:|
| 1 (`escape-final1`) | **0.981** | **0.999** | 0.9513 | 0.9332 |
| 2 (`escape-final2`) | **0.990** | **0.990** | 0.9537 | 0.9261 |
| 3 (`escape-final3`) | **0.985** | **0.990** | 0.9526 | 0.9308 |

The per-round ratio on `escaped-1m` ranges 0.976–1.003 across the eighteen rounds; three rounds
land at 1.002–1.003 and the other fifteen below 1.0. `escaped-32k` is below 1.0 in all eighteen
rounds (0.956–0.995). The session rows above are the harness's pooled medians (median A / median
B), not a mean of round ratios.

Correctness on the measured executable: each document's reference, native and simdjson values are
re-verified before it is timed in every session, and `CHECKSUM mode=check docs=10 result=agree` is
session 1's pre-timing gate (`check.txt`). A separate differential over **every `.json` file in the
repository outside `.lake/` — 300 documents**, including the four corpus directories, the flat
corpus with its refusal set and the minimized native-tape refusals — reports `DIFFSUM mode=diff
docs=300 result=agree divergences=0`: acceptance and the whole `ParseError` (constructor, position,
payload) agree with the reference on every refusal (`diff-all.txt`, `diff-all-files.txt`).

## The bracket: 75% of `escaped-1m`'s parse was escape bookkeeping

The bracket ran in **one process and one link** on a diagnostic build whose adapter selected three
delivery entries, so no comparison crosses a link:

- `normal` — the tree's delivery entry: stage 1 builds the escape list, the walk validates each
  body from it;
- `noval` — the list is built, the walk advances its cursor but checks no body;
- `floor` — neither the list nor the validation.

`reps=21`, pinned CPU 0, three rounds. Parse-only medians, µs:

| document | normal | noval | floor | validation | escape list |
|---|---:|---:|---:|---:|---:|
| `escaped-32k` | 13.69 | 10.35 | 6.12 | **3.34** | **4.23** |
| `escaped-1m` | 803.9 | 478.5 | 200.7 | **325.4** | **277.8** |

On `escaped-1m` that is 603 µs of a 804 µs parse (75%); on `escaped-32k`, 7.6 µs of 13.7 µs
(55%). Removing only the validation leaves the ratio at 1.016 on `escaped-1m`; removing both
leaves 0.987. The same-exe six-round A/B (`escape-bracket/old-6.tsv`, `new-6.tsv`) reproduces the
same split: `escaped-1m` 1.048 old against 0.985 new, `escaped-32k` 1.007 old against 0.978 new.

The materialiser's share sits elsewhere and is not the producer's: in the final build, `escaped-1m`
delivery is about 10.33 ms, of which the parse is 197 µs (1.9%) and the shared materialiser 10.13 ms
(98.1%). The same materialiser over the simdjson stream is 9.99 ms. The escape decode inside that
materialiser was measured at about **1.03 ms** (roughly 10% of the call) before this work, and its
loop shape was neutral; the remaining ~88% is the shared construction of the `Value` (boxed
`List Nat` code points, list spines, container nodes), which both arms pay.

## The change

The producer was validating a string body from the escape list and the materialiser was then
decoding the same body — two walks of the same bytes, only our arm paying the first. The delivery
entry no longer checks a body at all:

- its staging is compiled without the escape-list build (`FLAT_ABLATE_ESCLIST=1`), because nothing
  reads the list;
- its walk instances are compiled with `FLAT_NO_ESCLIST=1`, so a body is delivered as its source
  span and no validation is attempted;
- the materialiser's string read, which already ran the reference decoder (`scanCharsEnd`) over
  every body and validated it while copying its code points, now reports the decoder's refusal
  instead of swallowing it (`Option (List Nat)` in `stringOfRecord`), exactly as its number read
  already reported a malformed lexeme.

On a document either parser accepts, the materialiser builds the code-point list it always built;
the change is visible only on a body the reference refuses, and there the caller replays the
certified parser and returns its `ParseError`. Both arms run the same materialiser and pay the same
read, so the pair stays like-for-like: the simdjson arm's stream still carries the separators and
the same vocabulary, and its string read is unchanged.

`parseBytesNativeTapeDelivery`'s contract now says what it does: it does not check string bodies or
number lexemes; the consumer's read does, and acceptance of the entry alone is wider than the
reference by design. The certified entry, the record layout, the certified tape and the value a
valid document produces are untouched.

## Why the ratio is not the fold, and not a relink

`docs/json-fold-placement.md` shows `summaryOfTapeFast` moving 25% with its link position. That
function is **not linked into the delivery executable**: `nm` on
`leanllvm-json-value-pair` finds zero symbols matching
`summaryOfTape`/`summaryOfTapeFast`. The delivery pair times parse, materialise and the simdjson
stream, not the summary fold, so the fold's placement cannot enter these ratios. Both arms are in
**one process and one link**, and the executable hash is identical in all three sessions.

The bracket's old/new arms are likewise one process and one link (the diagnostic adapter's
environment switch selected them); `escape-bracket/` keeps their raw rows. What moves between the
bracket build and the final build is the link, and that is why the final sessions, not the bracket,
are the number reported above.

The fold analogue inside this executable is the shared materialiser, and the two arms cannot
disagree about its placement: in the measured executable (`251b0a9b…`),
`lp_LeanLLVM_LeanLLVM_JSON_ValuePair_materialise` is at `0x2c1f0` (mod 64 = `0x30`) and
`…_buildValue` at `0x28a80` (mod 64 = `0x00`), one copy in one link, entered by both arms. Its
measured cost is the builder row above (10.13 ms on `escaped-1m`, 98.1% of the call). The
executable's load bias is page-aligned, so these are also the run-time residues. The producer
entries the bracket compares are separate functions, but the fold over their output is the same
code at the same address.

## The remaining term

The producer is now 148 µs faster than the simdjson stream on `escaped-1m` (197 against 345 µs),
and the ratio is set almost entirely by the shared materialiser, whose 10.1 ms is identical code
on both arms. The residual `escaped-1m` spread — session medians 0.990–0.999, three of eighteen
rounds at 1.002–1.003 — is the materialiser reading two differently allocated record buffers; the
two arms' builder medians differ by 0.4–1.4% with identical record contents. That is the floor this
change reaches: further producer work cannot move it, and the materialiser's meaning is fixed for
this comparison. The bar — both documents at or below 1.0 — is met on the sessions' medians.

## Evidence

- `probes/bench/value-pair/escape-final{1,2,3}/` — `summary.txt`, `rows.tsv`, `meta.txt` per
  session; session 1 also has the pre-timing `check.txt`, the 300-document differential
  (`diff-all.txt`, `diff-all-files.txt`), corpus `sha256.txt` and `sums.txt`.
- `probes/bench/value-pair/escape-bracket/` — the same-exe ablation rows (`normal`, `noval`,
  `floor`) and the six-round old/new rows (`old-6`, `new-6`), with `bracket.txt` joining them.
- Reproduce: `nix develop -c env KERNEL_CC=clang CXX=clang++ SIMDJSON_DEV=… SIMDJSON_LIB=… bash
  probes/bench/value-pair.sh --build --all`; the corpus manifest is pinned by the harness.
