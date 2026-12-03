# What stands between the fast entry and a certified one

**29 November 2026 · `origin/main` `6cef723`.** Sources: the `Rows` re-check at `51be2fd`
(the walk modules did not move again after it), `docs/contract.md` §7.6, and the native
pipeline's own boundary statement.

Two things are easy to confuse because both are called "the proof": **the entry's
equality** (proved, and unchanged by today's work) and **the native object's refinement**
(not proved). This page separates them and lists the remainder.

## What is proved

- the public entry's soundness and completeness, and `parseBytesRev_eq` — whole-result
  equality for every limit configuration and byte array, errors included;
- the stage-1 units against their IR: `s1_masks_refines`, `entry_pos8_refines`,
  `entry_b8_refines`, `utf8_stage_refines`;
- the string-body law and its key-leaf lifting (`StringBodyStop`, `ParseRevStringStop`);
- everything downstream of the walk's `Rows`: `Step`, `Premises`, both `Satisfies`
  conjuncts, the loop's recursion and completion, the four-class dispatch, the class
  tables, the reference-run terminal and spec, the instance.

## What `Rows` is

One field, not a list (`JsonStage2NoEventWalkPremises.lean`, at `51be2fd`):
`∀ K k s, Head → Trace → Row`, where a `Row` is a priced cycle-closing segment or a
terminal exit with full evidence. "Assembling `Rows`" means inhabiting that function at
every head.

## What remains, and it is a finite list

`stage2NoEventWalkRows_assembled_discharged` takes eight producer supplies. From the
re-checked scope:

| supply | state |
|---|---|
| `hstring` | from the parse via `stringAt_bodyCodePoints` and `stage2NoEventWalkRecordsSupply_of_parse` |
| `hcloserOther` | parent-closer arm |
| `D` **bracket descend** | **the largest remaining piece**; `%sp = 0` is supplied by `RowsZeroDescend`/`RowsZeroBrace`, the general descend is not |
| `htrail` | brace trail |
| `hbraceCloser` | brace closer |
| `hbraceDescend` | brace descend |
| `hbraceTrail` | brace trail, second arm |
| `hvalue` | value route |

The list is the shape of the work, not a measurement: no lane has sized the general
bracket descend, and that is the first thing a certification lane should do.

## The other gap: the native entry is not admitted as a `Tape`

`parseBytesNativeTape` returns its own packed result. The contract's route is
`Tape.ofPacked input buf = ⟨input, view input buf⟩`, which keeps all 241 theorems that
mention `Tape` true verbatim. Admitting the native entry through it needs **one**
refinement theorem, `PackedRefines` — stated in `docs/json-tape-contract.md` and
`TapeLayout.lean`, **not proved**.

The refusal half no longer rests on the differential: the entry replays `parseBytes` on
any producer refusal, so the reason, payload, offset and syntax-versus-limit precedence
are the reference's by construction once the producer refuses exactly what the reference
refuses. That partition is proved at `Limits.default`: `ProducerSound.decides` in `producerSound`
(`NativeEntry.lean:1570`), with two release-scope bounds (`maxDepth ≤ 520`, input below `2^30`)
outside it. Token counts and spans remain the 372-document differential, and `PackedRefines`
is what would turn the entry's packed result into a `Tape` theorem.

## The artifact set is recorded, and its relation is a premise

The benchmark record names one build at `649ec5b`: the six object hashes, the native archive, the
executable and the corpus manifest (`docs/json-competitor-remeasure.md`; the sign-off's table in
`docs/json-validate-only-obligation.md` §9). What no theorem establishes is the equation between
the pinned body and that measured object, the `FlatValidateBodyArtifact` premise; no certificate
binds the proved IR to the objects. The trust ledger's L1/L2/L3 shape is ready for that record.
Certification is at `649ec5b`, conditional on `NativeABI`, `CompiledWalkImplementsModel` and
`FlatValidateBodyArtifact`; the measured gate is met (simdjson 1.0556, yyjson 0.9793 against 1.10;
worst documents 1.2161 and 1.1095 under 1.25), with installation and route remaining
`leanllvm_json_pipeline` until the lane is installed; the artifact relation and the emitted-level
model remain premises; the C refinement and the producer's decision are no longer among the
reasons.  A finer premise is recorded in `JsonTapeNativeObservable.lean`: the entry contract
follows from `NativeRunObservable` plus `producerSound`, which drops exact record-word equality,
accept header zeroing and the refusal classification/allocation shape from the hypotheses; the
premise is not inhabited, and the residual C equalities (`flatStageC_eq_kStage`,
`flatWalkC_eq_walkRun`, `nativeTapeRun_packs_producer`) remain unproved. The sign-off is
`docs/json-validate-only-obligation.md` §9.

## What closing this would take, in order

1. size the general bracket descend (the only unsized item);
2. discharge the eight supplies, largest first;
3. prove `PackedRefines` and admit `parseBytesNativeTape` as `Tape.ofPacked`;
4. pin the artifact: IR, object, linked symbol, compiler flags;
5. state the release evidence as the handoff requires — generic proof, paired speed, and
   the artifact record — on **one** release candidate.
