# The native tape pipeline behind a Lean entry: measured, and bounded

**3 December 2026 · base `e96e8d7` · `LeanLLVM/JSON/ParseNative.lean`,
`kernel/json/tape_*.c`, `probes/bench/NativeTapeCheck.lean`,
`probes/bench/native-tape.sh`.**
Entry renamed `parseBytesNativeTape` to avoid the mask-skip entry's `parseBytesNative`.

**What the entry reaches at this base.**  `parseBytesNativeTape` is one `@[extern]`
call: `nativeTapeRun` (`ParseNative.lean:119`), and the adapter defines
`leanllvm_json_tape_native` as a wrapper over `leanllvm_json_tape_flat`
(`kernel/json/tape_abi.c:139-145`).  So the Lean entry runs the **flat** producer, and
a re-run of `probes/bench/native-tape.sh --check-only` on this tree measures that
entry.

**What this page records.**  The pipeline described in §"What it is", and the
measurements and the differential below, are the materialising lane's — the
sink-driven walk in `kernel/json/tape_native.c`, which reached the entry at `3d76486`,
the tree that recorded them.  They are that tree's record, not a description of what
this checkout runs: the per-shape rows and the 372-document differential cannot be
re-measured from here, because the entry no longer reaches that producer.

**The gate endpoint's default lane.**  It is the validate-only configuration of the
flat producer: `FLAT_VALIDATE=1`, which `probes/bench/flat/endpoint-build.sh` builds,
whose derived switches `native-tape.sh` turns into the configuration named in §"The
trust boundary", and which the script refuses to leave unless the caller declares the
build a deviation.  **The body check is proved at the pinned body**
(`flatValidateBody_refines_proof`, `docs/json-validate-only-obligation.md` §5).  The
release's entry contract is `NativeContract.NativeParserCorrect` along the IR route:
`nativeParserCorrect_IR` (`JsonTapeNativeIR.lean:317`) from `nativeRunObservableIR`
(`:271`) under the single premise `nativeTapeRunBridge` (`:65`).  The bridge is a `Prop`
definition with no inhabitant; it equates the extern `leanllvm_json_tape_native` run
through `nativeTapeRun` with the Lean composition `nativeTapeRunIR`, the producer's
outcome packed by `packedObject`, and so carries the pinned `.ll`'s translation to
machine code, the FFI binding and Lean↔C ABI, the runtime's allocation, libc and
intrinsic semantics, and the linked entry's fidelity to the composition.
`NativeRunObservable Limits.default` is itself uninhabited in the tree.  The release artifact is
capture `20261206T061544Z-PUeeyL` (manifest `e93b7e58…`), IR-built archive `17988660…` and
executable `0c7258e8…` at sources `248b8d4`; on the frozen corpus `remeasure-2026-12` (manifest
`7f78a824…`, driver `73a25a05…`) it scores simdjson at geomean 1.0509 with worst document
1.1905, both inside the gate, and yyjson was not re-run on this artifact (the `0.9793` at
`649ec5b` is its predecessor's historical value).  Its identifiers and gate rows are recorded in
`docs/json-competitor-remeasure.md`'s top section and `docs/json-validate-only-obligation.md` §9,
with installation and route remaining `leanllvm_json_pipeline` until the lane is installed; the
materialising lane this page describes is not thereby certified.

The old bundle is retired from the certified path: `NativeRunTrust` and its fields
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact`, with the
residual C equalities `flatStageC_eq_kStage`, `flatWalkC_eq_walkRun` and
`nativeTapeRun_packs_producer`, are the superseded C-built route at `649ec5b`.  A page
that still presents them as the certified path's premises is stale until restated for
the IR route.

Each measurement below names the build it was taken on.  Where a row's tree, host or
compiler is not in the record, its section says so, and a projection is labelled as
one.

## What it is

At `3d76486`, the tree this section describes: the proved stage-1 units (`s1_block`,
`entry`, `utf8`, with the escape expander), the
no-event walk driving a sink, a packed record writer, and an `@[extern]` adapter — behind
`parseBytesNativeTape`, returning a status and a packed buffer of 64-bit records
(`kind | start<<4 | stop<<34`), with no copy: the records are the byte array's tail.

ABI: `leanllvm_json_tape_native(ByteArray, maxInput, maxDepth, maxTokens) -> ByteArray`.
Output `[0..8)` status/reason/found/literal, `[8..16)` offset, then records. Status is
`ParseError`'s four outcomes in its order; a staging allocation failure panics the runtime
rather than inventing a fifth outcome. Input is runtime-owned for the call and released by
the adapter; output is caller-owned. Pure C: no runtime entered, no lock, no state.

The entry returns the packed result on success. On a refusal it returns the reference
parser's `ParseError` for the same bytes: the producer's status decides *whether* to
refuse, and the scalar entry names *which* refusal and where (below). A success never
calls the scalar entry, so the replay is not on the timed path.

## The measurement

**Build.** `kernel/json/tape_native.c` over the proved stage-1 units, compiled at
`-O3` by `clang` — `probes/bench/native-tape.sh`'s defaults — and linked behind
`parseBytesNativeTape` from the tree this section is a record of (`3d76486`, the
commit that wrote it), where that entry reached `tape_native.c`.  The run's
per-trial rows were not committed and the recipe captures no build line, so the tree
is named by that commit and the compiler by the recipe's default rather than by a
recorded version.
**Configuration.** One host, one process per trial, arms alternating,
`taskset -c 0`, five trials of 21 repetitions, digests checked after the timed
region, `steal = 0` on every round; the documents are the four 1 MiB shapes and the
suite is their sum.  The host is unnamed in the record — the page calls it "this Xeon"
and only its ratio to the gate host (about 1.55×) is stated — so these absolute
milliseconds belong to a machine the page does not identify.

Paired against the shipped entry on that host, on the unfixed shipped arm:

| shape | bytes | tokens | shipped ms | native ms | ratio |
|---|---:|---:|---:|---:|---:|
| dense | 1,048,576 | 489,329 | 65.869 | **3.595** | 0.055 |
| escaped | 1,048,576 | 110,377 | 31.527 | **3.941** | 0.125 |
| numeric | 1,048,576 | 74,899 | 22.483 | **1.181** | 0.052 |
| nested | 1,048,576 | 1,048,451 | 146.094 | **8.001** | 0.055 |
| **suite** | 4,194,304 | — | 267.526 | **16.799** | **0.063** |

**15.9× on the suite, 4.20 ms/MiB** against the *unfixed* entry (267.53 ms), two runs
agreeing at 16.05–16.80 ms.

Re-measured on a tree that also carries the byte-level fixes — same host, same
configuration, native arm unchanged — the shipped arm falls to 167.13 ms and the
ratio becomes **9.9×**.  That tree's commit is not in the record; the run is the
same recipe with the fixes applied to the shipped arm only:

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

**Build.** `probes/bench/native-tape.sh --check-only` on the `3d76486` tree:
`tape_native.c` and the walk compiled by `clang` at `-O3`, linked behind
`parseBytesNativeTape` — which reached them there — and driven by
`probes/bench/NativeTapeCheck.lean` over the 372-document corpus.  Its rows are not
committed, so this section names the recipe rather than a captured build line.  On
this base the same command measures the **flat** entry (the adapter maps
`leanllvm_json_tape_native` onto `leanllvm_json_tape_flat`), so these rows are that
tree's differential, not this checkout's.

372 documents: identical decision, token count, every kind and every span on all 372.
Before the replay below, 317 agreed exactly and 55 differed in the `Reject` constructor
or offset; after it, all 372 return the reference's refusal verbatim. The one
accept/refuse divergence the first run exposed — the reference's noncharacter policy,
absent from that build's walk (13 documents accepted natively) — is closed by the scan
the entry now runs: the sink checks a source body behind the `any_hi` prefilter, and the
walk checks every body the expander decodes. **That scan is reduced to the named lane
semantics** (§"The trust boundary"): `twBodyScan_nonchar_iff` and
`twBodyScan_surrogate_iff` (`JsonTapeBodyScan.lean:985,994`) state the policy reading,
`findGeF_spec` (`:1429`) proves the 32-byte candidate finder — block and
`TW_BODY_VECTOR_TAIL` phases — equal to the sequential scan, and
`kScanFrom_reported`/`kBodyScan_reported` (`:1850,1954`) carry that to the kernel's own
return.  The only premise left is the vector tail's 31 readable bytes past the body,
which `tape_bodyscan.h` makes the caller's guarantee; `TW_BODY_VECTOR_TAIL` is off by
default and this build does not set it.  So on the policy's decisions the evidence here
is the model, the kernel's equality to it at the lane semantics, and this differential.

## The 55 refusals, by first semantic cause

Every one is a refusal: no decision, token count or span differed. Counts are documents.

| cause | n | reference | producer |
|---|---:|---|---|
| invalid UTF-8 in a string | 18 | `badUTF8` at the first bad byte | `badUTF8` at the document length |
| invalid UTF-8 that ends the document | 2 | `unterminatedString` at the opening quote | `badUTF8` at the length |
| invalid UTF-8 outside a string | 1 | `unexpectedByte` at that byte | `badUTF8` at the length, before the walk |
| malformed number | 16 | `badNumber` at the lexeme's first byte | `badNumber` at the first offending index |
| malformed literal | 4 | `badLiteral` at the lexeme's first byte | `badLiteral` at the first differing byte, or the keyword's length |
| scalar followed by a non-whitespace byte | 3 | the valid prefix parses, then `trailingData` at the next byte | the run includes it: `badNumber` or `badLiteral` at that byte |
| `\u` escape truncated by the document | 3 | `unterminatedString` at the opening quote | `badEscape` at the backslash |
| `\u` escape with non-hex digits | 2 | `badEscape` at the first hex digit | `badEscape` at the backslash |
| high surrogate in a body with no closing quote | 2 | `unpairedSurrogate` at the escape | `unterminatedString` at the opening quote |
| missing comma between members or elements | 4 | `expectedCloseBracket`/`expectedCloseBrace` at that byte | `expectedComma` at the same byte |

The UTF-8 rows are the whole-document stage: it answers one error bit and no position,
and it runs before the walk, so it names the length rather than the first bad byte and
can lift a later byte over an earlier syntax refusal. The number, literal and
scalar-trailing rows are the walk's scalar gap: it is delimited by the next entry
position, and its checks report the byte that failed rather than the construct's start.
The escape rows are the expander naming the escape it decoded where the reference's
scanner names the construct, and letting truncation win only when the whole document
ends. The separator rows have the same offset under a different constructor: the
reference's element and member tails stop at a non-comma, and their caller expects the
closer.

## The repair: reference replay on the refusal path

`parseBytesNativeTape` keeps the producer's success and, on any non-zero status, calls
`parseBytes l input` once and returns its `ParseError`. Reason, payload, offset and the
precedence between syntax and the limits are then the reference's by construction. The
producer's own word survives only as the fallback for a refusal the reference does not
share; its noncharacter policy stays, because it is part of what keeps the decisions
equal. A writer patch per row was rejected: the UTF-8 rows need the first bad byte *and*
parse order, the scalar rows need the reference's lexeme boundary and trailing-data rule,
and the escape rows need the scanner's construct position and its truncation precedence.
The one cheap writer change — naming the expected closer instead of `expectedComma` —
would still have left 51 rows and the same replay.

Soundness rests on one property of the entry: the producer accepts exactly the
documents the reference accepts. The entry reaches the replay only on a producer
refusal, so that property is what makes a reference error exist to return. At
`Limits.default` it is `ProducerSound`'s `decides` field, proved by `producerSound`
(`NativeEntry.lean:1570`): the producer accepts exactly the documents the reference
accepts,

    (∃ ws : List UInt64, producer Limits.default bs = .ok ws) ↔
      (∃ t : Tape, parseBytes Limits.default (ByteString.literal bs) = .ok t)

from which the entry's refusal observation follows at `Limits.default`:
`parseBytesNativeTape Limits.default bs = .error e ↔ parseBytes Limits.default bs = .error e`.
On the
372-document corpus and on 136 refused documents in the row measurement below, the
decisions agree. Two release-scope conditions bound the statement: the producer refuses
a container beyond `min(maxDepth, 520)` nesting and an input of `2^30` bytes or more,
so a configuration above either is outside it; `Limits.default` is inside both, and
the decision is proved for `Limits.default` and for no other limit tuple.

The replay costs a reference parse on rejected inputs only. `NativeTapeCheck.lean`'s
`--reject-cost` measures it, on the same build and host as the differential above:
on the 372-document corpus plus one appended 1 MiB refused document, 136 refusals
totalling 1,049,629 bytes cost 20.40 ms of replay in 23.30 ms of refusal. The 135 corpus refusals are tiny and together cost 0.02 ms; the single 1 MiB
document costs 20.38 ms of replay in 23.26 ms of refusal. The same-host paired success
rows are unchanged: the native suite median was 14.90/14.78/14.95 ms before and
14.60/14.90/14.78 ms after, three trials each, `steal = 0` on every round.
`probes/bench/native-tape-errors/` keeps the minimized documents: one for every row
above, plus two the corpus does not contain and the replay also canonicalises (an
escaped noncharacter after a body byte, and a lone surrogate after a length-changing
escape). All 16 were `diagnostic` before the replay and agree after it;
`native-tape.sh --check-only` gates them as a separate manifest, so the 372-document
series stays comparable.

## The trust boundary, which is the whole evidence

**The gate path.**  The endpoint the competitive gate measures is built by
`probes/bench/flat/endpoint-build.sh`, which builds `FLAT_VALIDATE=1` — the gate
endpoint's default lane — and refuses a configuration outside that lane unless the
caller declares the build a deviation.  `native-tape.sh` derives that
switch into one configuration: `FLAT_VALIDATE_ONLY=1`, `FLAT_BODYVAL_TABLE=1`,
`FLAT_PADDED_BASE=1` (the walk's base is the staged padded window; the number path's
sixteen-byte loads need it, and the walk's sentinel read is bounded in either arm),
`FLAT_EMPTY_WALK=1` and `FLAT_FAST_NUM=1`; the last needs
the padded base and `tape_flat_walk.c` refuses to compile it otherwise (`#error`).
Eight switches are the lane's and the guard checks each: those five, plus
`FLAT_EMIT_AUTO=1`, `FLAT_RUNTIME_NOESC=0` and `FLAT_PROBE_ANCHOR=0`.
On that path the units that carry the claim are:

- **stage 1**: `s1_block`, `entry`, `utf8`, and the escape expander's arithmetic;
- **the producer's staging, universally**: the compiled block loop's model is the
  document's — `kEntryWords_eq` (`JsonTapeProducer.lean:433`) for the entry stream,
  `kEscapePositions_eq` (`:613`) for the escape list, `kAnyHi_eq` for the prefilter,
  and `kStage_eq` (`:642`) composing them for every document and limit, with
  `gate_order_witness` (`:680`) the document that separates the gate's order from
  the symmetric one;
- **the escape unit**: `validatePositions_ok_iff` and `validateBody_ok_iff` — the
  validator refuses exactly what the expander refuses and the policy passes, for
  every position list and cursor (`JsonTapeValidate.lean:451,466`);
- **the body at the segments**: `bodyObligation_of_rawSegments`
  (`JsonTapeValidate.lean:1356`) and `segmentPremise`
  (`JsonTapeSegment.lean:506`);
- **the document's transfer**: `utf8Chars_of_stringAt_span` and
  `bodySentence_at_span` (`JsonTapeSegment.lean:767,816`), with
  `bodyReads_of_document_between_quotes` at the reading level;
- **the source-body scan, reduced to the named lane semantics**: `candWord` with
  `umin_ed_eq_iff` and `BitLanes.cttz`, the finder's equality `findGeF_spec`
  (`JsonTapeBodyScan.lean:1429`) over the block and `TW_BODY_VECTOR_TAIL` phases,
  the loop's `kScanFrom_reported` (`:1850`) and `kBodyScan_reported` (`:1954`), and
  the policy verdicts on the kernel's return (`kBodyScan_nonchar_iff`,
  `kBodyScan_surrogate_iff`, `:1961,1969`) against `escapeCodePoints`
  (`twBodyScan_nonchar_iff`, `twBodyScan_surrogate_iff`, `:985,994`).  The emitted
  intrinsics are read as lane words — the named reading `BitLanes` records for
  every intrinsic call the tree's kernels bind — so no scan-specific obligation is
  left; the vector tail's 31 readable bytes past the body stay the caller's
  guarantee (`tape_bodyscan.h`), and this build leaves `TW_BODY_VECTOR_TAIL`
  at its default, off;
- **the walk, universalized**: `step_rank` (`JsonTapeProducer.lean:1244`) and
  `step_k_le` (`:1270`) bound a run's fuel by its start's rank and keep the cursor
  inside the stream, and `NativeWords.decode` (`:1193`) carries a token view to the
  buffer's extent, its record count and its tags; `producer_native_refinement`
  (`:1324`) is the producer theorem those feed, and `NativeWords` is inhabited by
  `nativeWords_of_run` (`NativeEntry.lean:481`) from `NativeRunRefines`;
- **the records**: `validateOnly_body_record_eq` and `walkRefinement_spec`
  (`JsonTapeWalkRefine.lean:272`) — the validated body's record is the committed
  one, word for word;
- **the native entry's contract**: `NativeContract.NativeParserCorrect` with
  `nativeParserCorrect_IR` (`JsonTapeNativeIR.lean:317`) from `nativeRunObservableIR`
  (`:271`) under `nativeTapeRunBridge`, the producer's agreement at `Limits.default`
  decided by `producerSound` (`NativeEntry.ProducerSound.decides`), and
  `decodeNativeOut_hides_no_false_refusal` (`NativeEntry.lean:325`) — a producer
  refusal the reference does not share surfaces as the producer's own word, never
  dressed as a reference error.

**The reduced surface, now the entry's route.**  `NativeRunObservable` is the bundle the
entry contract consumes: an acceptance's zero status, header-plus-records extent and
record-tail token view, and a refusal's non-zero status.
`nativeParserCorrect_of_observable` reaches `NativeParserCorrect` from it together with
`producerSound`; `nativeRunObservableIR` proves it at the IR composition, and
`nativeRunObservable_default_of_bridge` yields it at `nativeTapeRun` under the bridge.
The reduction drops exact record-word equality, the accept header's zeroing, and the
refusal classification/allocation shape from the entry's hypotheses.  The bundle has no
in-tree inhabitant at `nativeTapeRun`: the bridge is the only certified-path route to it
there, while the retired C-built route at `649ec5b` reached the same bundle from
`NativeRunTrust` through `nativeRunObservable_of_trust`
(`JsonTapeNativeObservable.lean:124`); neither premise is inhabited.  That route is retired
from the certified path, as are the residual C equalities `flatStageC_eq_kStage`,
`flatWalkC_eq_walkRun` and `nativeTapeRun_packs_producer`.

**Refused.**  Everything not in that list is a claim this build does not carry: the
single premise `nativeTapeRunBridge`, which has no inhabitant and which carries the
compiled code's fidelity to the model rather than proving it; `NativeRunObservable` at
`nativeTapeRun`, which has none either; a refusal's offset; the decision for a limit
tuple other than `Limits.default`; and the `@[extern]` ABI (observed at build and run).
The emitted text is read through the tree's pinned bodies and the
`s1_masks_refines`/`entry_*_refines`/`escape_positions_satisfies` units.  Two behaviours carry no number here: the walk's sentinel
read, which is bounded — at each of its six end-of-input states (`value`,
`obj_first`, `obj_key`, `expect_colon`, `arr_first`, `after_value`)
`kernel/json/tape_flat_walk.c` compares the sentinel position and refuses without
loading `doc[n]`, so the shipped arm reads the caller's bytes alone
(`NativeEntry.BuildReads.shipped`) — and a record-stream codec being compared
against the build caches.  Neither carries a figure here.

**The artifact premise.**  The superseded C-built route's artifact record is the pinned
fixture `probes/install/ir/json-tape-validate.ll`, from `kernel/json/tape_flat_walk.c`
at `dcfcb07`, source sha256 `67375b89…`; the guarded measured build's walk hashed
`93bb66f3…` at `649ec5b`; the archive was `7ed80100…`, the executable
`leanllvm-json-structural-pair` (3,919,248 bytes, sha256 `5f2d5316…`), and the corpus
manifest `7f78a824…`.  That record is the C-built route's, labelled superseded, and is not the
release artifact.  The release artifact is the IR-built archive `17988660…` (235,632 bytes) and
executable `0c7258e8…` (3,915,056 bytes) from capture `20261206T061544Z-PUeeyL` at sources
`248b8d4`; its heldout gate scored simdjson at geomean 1.0509 with worst document 1.1905, and
yyjson was not re-run on it.  The archive, executable, link command and per-document rows are
recorded in `docs/json-competitor-remeasure.md`'s top section; the equation between the linked entry
built from the pinned IR and the Lean composition is `nativeTapeRunBridge`, not a
theorem.  `flatValidateBody_refines_proof` proves the body check at the pinned text.

**Pre-guard build.**  The earlier build at `736fa4a3…` had archive `dae46dc0…` and executable
`45f91dde…`; those are its values, not the release artifact.

So the accept/token claim is a **differential over 372 documents**, and on no other
input; the refusal claim is the reference's own error by construction once the
producer's agreement holds — `ProducerSound.decides` at `Limits.default`, proved by
`producerSound`. "The walk is proved" is not a claim of this work; the tape's accepts
and tokens are the walk's behaviour as observed.

The three deliberate differences from a strict reference read — a limit outcome carries
no validity claim, the Python delivery yields values rather than lexemes, and a memoised
key is a shared object — are stated with their evidence in
`docs/json-proof-obligations.md`. The first is visible here: a producer limit outcome is
replayed through the reference; where the replay also refuses, its constructor is
returned, and where it accepts, the producer's
`inputTooLong`/`depthExceeded`/`outOfCapacity` stands as itself, never wrapped in
`invalid` (`ParseNative.lean:175`).

## Integration notes

- The name collision is resolved: the new entry is `parseBytesNativeTape`; the mask-skip
  entry keeps `parseBytesNative` in `PublicNative.lean`.
- The walk is the Python experiment's sink derivative (`0f34d61`), because the fold
  version at `kernel/json/stage2_noevent.c` drives no sink.
- `lake` does not treat `moreLinkArgs` as an input, so `native-tape.sh` removes the exe
  before rebuilding; otherwise a rebuilt archive leaves a stale binary and misreports.
- The measured shipped arm **was** `parseBytesRev` (65.87 ms dense matches the 65.53
  measured for that entry elsewhere); a note claimed
  `51be2fd` had no `parseBytesRev`, which is false (`Parse.lean:760`).
