# What stands between the fast entry and a certified one

**29 November 2026 · `origin/main` `6cef723`; the certification section restated at
sources `248b8d4`.** Sources: the `Rows` re-check at `51be2fd` (the walk modules did not
move again after it), `docs/contract.md` §7.6, and the native pipeline's own boundary
statement.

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

## The entry contract, and its one premise

The certified path is the IR route. The public entry's contract is
`NativeContract.NativeParserCorrect`, reached as `nativeParserCorrect_IR`
(`JsonTapeNativeIR.lean:317`) from `nativeRunObservableIR` (`:271`) under the single
premise `nativeTapeRunBridge` (`:65`). `nativeRunObservable_default_of_bridge` turns the
bridge into `NativeRunObservable Limits.default`, and
`nativeParserCorrect_of_observable` consumes that with the proved producer agreement
`producerSound`. The contract's axiom pin is `[propext, Classical.choice, Quot.sound]`;
the bridge's own pin is `[propext, Quot.sound]`.

`nativeTapeRunBridge` is a `Prop` definition with no inhabitant in the tree. It states
that the extern `leanllvm_json_tape_native`, as `nativeTapeRun` runs it, equals
`nativeTapeRunIR` at every input and limit word triple, where `nativeTapeRunIR` is the
Lean composition
`packedObject (producerOfOutcome (producer (limitsOfWord …) input.data.toList))`.
The one premise therefore carries four things at once: the pinned `.ll`'s translation to
machine code, the FFI binding of `leanllvm_json_tape_native` and the Lean↔C ABI, the
runtime's allocation, libc and intrinsic semantics, and the model-fidelity equation that
the linked entry computes the composition. `NativeRunObservable Limits.default` is itself
uninhabited in the tree. The bridge is the only certified-path route to it; the retired
`NativeRunTrust` bundle also implies it through `nativeRunObservable_of_trust`
(`JsonTapeNativeObservable.lean:124`), but neither premise is inhabited.

What that leaves unproved is exact: the bridge, and so the equation between the proved
composition and the compiled object. The measured gate is behavioural evidence about the
IR-built artifact over the frozen corpus and shapes; it is not evidence for the bridge and
does not stand in for it. The artifact's identifiers and gate rows are recorded in
`docs/json-competitor-remeasure.md`'s top section and
`docs/json-validate-only-obligation.md` §9. The release artifact is capture
`20261206T061544Z-PUeeyL` (manifest `e93b7e58…`), IR-built archive `17988660…` and executable
`0c7258e8…` at sources `248b8d4`; on the frozen corpus `remeasure-2026-12` (manifest
`7f78a824…`, driver `73a25a05…`) its heldout gate scores simdjson at geomean 1.0509 with worst
document 1.1905, and yyjson was not re-run on it.

The old bundle is retired from the certified path: `NativeRunTrust` and its fields
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact`, together with
the residual C equalities `flatStageC_eq_kStage`, `flatWalkC_eq_walkRun` and
`nativeTapeRun_packs_producer`, belong to the C-built route at `649ec5b`, which is
superseded. A page that still presents them as the certified path's premises is stale
until restated for the IR route.
The emitted-body theorem keeps `FlatValidateBodyArtifact emit` as its own conditional
premise where that theorem is stated; that condition is not a premise of the release.

## What closing this would take, in order

1. size the general bracket descend (the only unsized item);
2. discharge the eight supplies, largest first;
3. prove `PackedRefines` and admit `parseBytesNativeTape` as `Tape.ofPacked`;
4. establish the bridge: the pinned IR's translation to machine code, the extern binding
   and ABI, the runtime semantics, and the linked entry's fidelity to the composition;
5. state the release evidence as generic proof, paired speed, and the artifact record, on
   **one** release candidate.
