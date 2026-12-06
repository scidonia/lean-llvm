# LLVM IR Certification for the Native JSON Tape Entry

## 1. Decision

The certified artifact becomes the **LLVM IR that is compiled into the linked
object**, not the C source. C remains in the repository for provenance and for
regenerating the IR; the release build reads the pinned `.ll` files and never
compiles the C.

The claim this plan can close is:

> The IR implementing `leanllvm_json_tape_native`, built into the release
> archive and linked behind the Lean entry, terminates on the admitted input
> domain and returns the observable result `NativeParserCorrect` states.

What this plan does **not** close without further work: the IR-to-machine-code
backend, the runtime/libc/intrinsic semantics, and the replacement of the Lean
definition by the linked symbol. Those are named and bounded at the end, not
hidden inside "the C is proved".

## 2. Current state

Proved and in the tree:

- `ProducerSound` and the model contract `NativeParserCorrect`
  (`LeanLLVM/JSON/Refinement/NativeEntry.lean`).
- `NativeParserCorrect` from `NativeRunObservable` plus `ProducerSound`
  (`JsonTapeNativeObservable.lean`).
- The policy dispatch equivalence and the kernel body-scan identity in the
  model (`JsonTapePolicyDispatch.lean`).
- Per-unit model refinements and pinned fixtures for the stage-1 kernels
  (`s1_masks_refines`, `entry_pos8_refines`/`entry_b8_refines`,
  `utf8_stage_refines`) and the validate-only body
  (`flatValidateBody_refines_proof`).

Not proved as model equations, and retired from the certified path:

- `flatStageC_eq_kStage`
- `flatWalkC_eq_walkRun`
- `nativeTapeRun_packs_producer`

Still open: an inhabitant of `NativeRunObservable Limits.default`, because
`nativeTapeRunBridge` has no Lean inhabitant. `NativeRunObservableFor nativeTapeRunIR`
is inhabited and `NativeParserCorrect` follows conditionally on the bridge;
termination is proved by `JsonTapeIRTermination.lean`. The linked object's identity
is recorded by the C1 build and fixture hashes, not proved from a source-identity
theorem.

The extern symbol is `@[extern "leanllvm_json_tape_native"] opaque nativeTapeRunNative`
and `nativeTapeRun` is a definition built on the proof-visible `nativeTapeRunIR`
(`LeanLLVM/JSON/ParseNative.lean`); the extern link is the single `nativeTapeRunBridge`
premise.

## 3. Scope

### In scope

- The shipped configuration of the native tape entry, including every object in
  the certified archive that the entry can reach.
- IR capture, an IR-only build, link assertions, object hashes and certification.
- Behavioral proofs of the reachable IR functions against the existing Lean
  models, including termination and the input/output frames.
- A proof-visible entry definition with the linked symbol attached as its
  runtime implementation, or an explicit bridge premise if that is retained.
- Replacing the current three-field trust bundle on the certified path with the
  narrower IR/FFI boundary.

### Out of scope

- A verified LLVM backend, linker, loader or libc.
- Zero-trust CPU semantics for the target intrinsics; they are modeled or named
  as architecture trust.
- Certifying macro variants that are not in the shipped archive. They are
  either removed from the archive or explicitly excluded from the claim.
- Re-proving the stage-1 kernel mathematics; the existing model proofs are
  consumed. What is new is the IR-to-model relation for their release bodies.

## 4. The certified build pipeline

### 4.1 Freeze the configuration

The build is configuration-dependent. For every configured translation unit,
record:

- source path and `sha256`;
- the full compiler invocation, including all `-D` macros;
- clang version, target triple, data layout and CPU features;
- the emitted `.ll` and its `sha256`;
- the object and its `sha256`;
- the archive and linked executable hashes.

The shipped configuration is the one `probes/bench/native-tape.sh` derives. The
plan does not assume a single TU: the recording must cover `s1_block`, `entry`,
`escape`, `utf8`, `tape_native` (which includes `tape_walk`), `tape_flat`, the
walk instances (`nopol`, `pol`, `empty`, delivery variants as linked),
`tape_abi`, and any other archive member the reachable call graph names.

The certified kernel flags currently recorded are:

```
-O3 -march=x86-64-v3 -mpclmul -std=gnu11
-falign-loops=64 -falign-functions=64 -I <repo>/kernel/json
```

with the adapter at its own `-O2` line. The capture step records the exact
per-object flags rather than restating this summary.

### 4.2 Capture the IR

Add a capture route that:

1. reads the configuration from one manifest;
2. invokes clang with `-S -emit-llvm` and the same flags/macros as the object
   build;
3. writes immutable `.ll` files under a versioned directory;
4. emits a machine-readable manifest of source hashes, commands, compiler
   identity and IR hashes.

The capture route is a build input only when the IR is regenerated. The release
does not read the C.

### 4.3 Build from IR

The release build:

1. compiles each pinned `.ll` to an object;
2. archives the objects;
3. removes the previous executable before linking;
4. links the archive behind the Lean entry;
5. asserts the symbol `leanllvm_json_tape_native` is present in the archive and
   in the executable;
6. records the object, archive and executable hashes.

A build that compiles any of the certified C TUs is rejected. A regeneration is
allowed only through a separate check that compares the regenerated IR hash with
the pinned hash.

### 4.4 Reachability gate

Before proof work, compute the call graph of the linked entry over the archive.
Every reachable object is in scope. Every unreachable object is either removed
from the archive or explicitly marked uncertified. This prevents proving a
function that the entry cannot call while leaving a live fallback unproved.

## 5. Proof architecture

### 5.1 Make the entry proof-visible

Replace the proof target:

- Define `nativeTapeRunIR` (or an equivalent IR-level composition) in Lean.
- Attach `leanllvm_json_tape_native` as its runtime implementation using the
  supported extern mechanism.
- Prove the contract about `nativeTapeRunIR`/`nativeTapeRun`.

The FFI replacement is one named premise, not a hidden trust. If the project
later adopts a verified backend/extraction, this premise is the place it
discharges.

### 5.2 Layer 1: the adapter (`tape_abi.c`)

Obligation: the adapter produces the observable object.

- bound checks and the `inputTooLong` header-only refusal;
- one allocation with the observable capacity;
- header status word;
- record writes and the returned extent;
- input ownership (`lean_dec`) and no aliasing of the input;
- the no-record refusal shape where observable.

This layer yields the status, extent and token view the observable bundle needs.
It is the smallest layer and should be proved first as a vertical slice.

### 5.3 Layer 2: staging (`tape_flat.c`)

Obligation: the staging entry, including its dispatch, computes `stage`/`kStage`.

- the block loop over 64-byte blocks, with an invariant linking the entry
  stream, masks and UTF-8 accumulator to the model's cumulative state;
- composition of the stage-1 kernel contracts for `s1_block`, `entry`,
  `escape`, `utf8`;
- the dispatch branch: the IR must compute `dispatchedHi`; the model equivalence
  is already proved, but the IR-to-model branch equality is new;
- BOM, input-bound, allocation-failure and tail paths;
- memory frame for the input and the scratch/staging areas.

This reuses the existing kernel refinements where their pinned bodies match the
release IR. Any difference between the fixture and the release IR is a gate
failure, not an assumption.

### 5.4 Layer 3: the walk (`tape_flat_walk.c`)

Obligation: `flatWalkC_eq_walkRun`.

- define the simulation relation between C locals and `WSt`: phase, cursor and
  span, container stack, output prefix, escape positions, record count;
- prove one loop iteration preserves it and corresponds to `step`;
- prove the guarded/unguarded body-scan behavior under `hi`, consuming the
  policy scan lemma;
- prove the six end-of-input states and the sentinel reads are in bounds under
  the shipped input frame;
- lift by induction on the decreasing measure/fuel to `walkRun`.

This is the largest layer. It should be attempted only after the adapter and
staging vertical slices establish the IR extraction and proof style.

### 5.5 Layer 4: composition and termination

Compose:

```
adapter (packing)
  -> staging (stage)
  -> walk (walkRun)
  -> returned observable object
```

The composition theorem yields `NativeRunObservable Limits.default` (or a
general-limit version) and therefore `NativeParserCorrect`.

Termination is a separate obligation, not a consequence of a total Lean
function:

- staging block index strictly increases to `nblk`;
- walk cursor/stack/fuel measure strictly decreases, with the six refusal
  states terminal;
- the adapter is straight-line and bounded by `n`;
- the limits imply the loop bounds.

Prove the IR has enough fuel for every admitted input and reaches accept or
refuse, rather than only that some fuel value gives a result.

### 5.6 Layer 5: the artifact premise

`FlatValidateBodyArtifact` (`JsonTapeValidateLoopRun.lean:1813`) is a Lean
function equality between `emit` and the pinned body; it is not an
object-identity theorem. Two options:

- Prove it for the parsed release IR of the validate body, if that body remains
  on the certified path.
- If the IR proof of the full entry reaches `NativeRunObservable` directly,
  remove this premise from the certified path and keep the old theorem for
  compatibility.

Do not describe the measured object as proved by `FlatValidateBodyArtifact`; the
object-to-IR step is the backend premise named in §7.

## 6. Formal statements to add

Names are indicative; the exact statements are fixed before proof work.

```lean
-- The IR-level function, defined from the pinned IR or an IR composition.
def nativeTapeRunIR (input : ByteArray) ... : ByteArray

-- Packing: the adapter's output shape, status and records.
theorem nativeTapeRunIR_packs_producer :
  PacksOutcome (nativeTapeRunIR input ...) (producer l input.data.toList)

-- The observable bundle, by construction from packing.
theorem nativeRunObservable_IR : NativeRunObservable Limits.default

-- Entry contract, now from the IR bundle.
theorem nativeParserCorrect_IR : NativeParserCorrect

-- Termination: a bound from the limits and a run that reaches an outcome.
theorem nativeTapeRunIR_terminates ... :
  ∃ fuel, runFuel fuel ... = some result ∧ fuel ≤ bound l input
```

Each theorem gets an axiom pin at the repository's ceiling and a negative or
concrete control where a hypothesis could be vacuous.

## 7. Trust boundary after this plan

| Boundary | Status |
|---|---|
| C source | provenance only; not a release input |
| C -> IR, on regeneration | reproducible check, not trusted if hashes match |
| Pinned IR -> object | trusted backend (`llc`/assembler), or a separate verified-backend project |
| Object -> linked symbol | trusted linker/loader |
| FFI replacement of `nativeTapeRunIR` | one explicit premise |
| Lean runtime (`lean_alloc_sarray`, `lean_dec`) | trusted external contract |
| libc (`malloc`, `memcpy`) | modeled contract or trusted |
| CPU intrinsics | architecture model, named as trust |
| Lean LLVM IR semantics | model fidelity premise, as with every refinement in the tree |

The plan removes the C algorithms and the three-field bundle from the trusted
path. It does not claim a zero-trust binary.

## 8. Gates and acceptance criteria

**G0 — Inventory and reachability.** Every reachable archive object is listed;
unreachable objects are removed or marked. IR capture and manifest exist for the
shipped configuration. No proof work starts before this is settled.

**G1 — IR-only build.** The release archive is built from pinned `.ll` files; no
C TU is compiled; symbol assertions pass; IR, object, archive and executable
hashes are recorded; regeneration of the IR from C is available as a separate
check.

**G2 — Adapter slice.** The adapter IR refines the packing observable; the
proof is green with pins; a negative control (wrong extent/status) is rejected.

**G3 — Staging slice.** The staging IR refines `kStage`; dispatch branch and
all refusal paths are covered; the existing kernel contracts are consumed
rather than restated.

**G4 — Walk slice.** The walk IR refines `walkRun`; the input frame and the six
sentinel states are proved; a control document exercises the guarded and
unguarded paths.

**G5 — Composition and termination.** `NativeRunObservable` is inhabited from
the IR; `NativeParserCorrect` follows; termination is proved under the limits.

**G6 — Certification.** The certification/measurement route is run at the final
revision against the IR-built archive; the certification record names IR
hashes, object hashes and the remaining trust boundary. Documentation describes
the IR as the certified artifact and the C as provenance.

A gate is not met by a differential test, an unoptimized side build, or a proof
about a different IR.

## 9. Risks

- **The release IR is outside the modelled fragment.** `-O3` may vectorize
  loops, introduce intrinsic calls or unmodelled memory operations. Mitigation:
  extend the parser and semantics explicitly, or define and prove a verified
  IR-to-IR transformation to a proof-friendly form and measure that form.
- **The walk simulation is large.** Mitigation: adapter first, then staging,
  then walk; keep the state relation and per-step lemma in separate modules.
- **Macro variants multiply the work.** Mitigation: certify only the shipped
  reachable configuration; remove or exclude the rest rather than proving every
  experiment.
- **The FFI bridge can be mistaken for a proof.** Mitigation: name it once,
  record it in the trust boundary, and do not present the external replacement
  as verified.
- **Backend trust remains.** Mitigation: state it in the release record; treat
  verified backend or object validation as a separate project.
- **Fuel semantics can trivialize termination.** Mitigation: require an
  explicit bound and a proof that the run reaches its outcome within it.

## 10. Sequence

1. G0 inventory, reachability, IR capture manifest.
2. G1 IR-only build and hash assertions.
3. Refactor the entry to a proof-visible definition with the extern
   replacement premise.
4. G2 adapter proof.
5. G3 staging proof, consuming the kernel contracts and the dispatch lemma.
6. G4 walk proof.
7. G5 composition and termination; derive `NativeRunObservable` and
   `NativeParserCorrect`.
8. G6 certification re-run and documentation update; retire the C equality
   names from the certified path.

Steps 4–6 are independent enough to run as separate proof lanes after G1, but
they share the IR extraction and state-relation vocabulary, so those are fixed
first.

## 11. Decisions to record before implementation

1. **Ship configuration.** Which archive members are reachable and therefore
   certified; what is removed or excluded.
2. **IR level.** Prove the release `-O3` IR directly, or first define and prove
   a transformation to a proof-friendly IR. The latter needs its own
   equivalence proof and a re-measurement.
3. **FFI representation.** Proof-visible definition plus extern replacement, or
   an explicit bridge theorem/premise.
4. **Backend.** Accepted compiler/runtime trust, or a separate verified
   backend/object-validation project.
5. **Legacy artifact theorem.** Keep `FlatValidateBodyArtifact` on a side path,
   or remove it from the certified route once the IR proof reaches the
   observable.
