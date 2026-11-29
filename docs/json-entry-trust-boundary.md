# The public JSON entry: what is proved, what is trusted

**Base `9354f85`.** This page is the release claim's boundary, not a second
correctness argument. For each step between the soundness theorem and a running
executable it states what is proved, what is assumed, and the observation that
would show the assumption false. It deliberately does not say the selected
artifact is proved: it says exactly which term is proved, which equality is
proved, which digests bind the bytes, and where proof stops.

## 1. The entry and the two theorems

`LeanLLVM/JSON/Parse.lean:390` defines

```lean
parseBytes (l : Limits) (bs : Bytes) : ParseResult
```

with `Limits.default` = 1 MiB input, 128 levels, 1 Mi tokens
(`Parse.lean:34-35`). The public statements are in `LeanLLVM/JSON/Public.lean`:

- `parseBytes_sound` (`Public.lean:28`): every accepted tape is over the caller's
  bytes and decodes to a `ValidDocument`; every `.invalid` refusal proves no
  value satisfies `ValidDocument` on those bytes. No premise.
- `parseBytes_complete` (`Public.lean:39`): every `ValidDocument bs v` inside the
  three limits is accepted and decodes to `v`. Premises are the input's own
  facts only.
- `parseBytes_default_sound` / `parseBytes_default_complete`
  (`Public.lean:54,64`) read the same two at the frozen configuration.

`ValidDocument bs v` is `RfcText bs v ∧ Policy v` (`LeanLLVM/JSON/Spec.lean:486`):
the RFC 8259 grammar relation (`Spec.lean:471`) narrowed by the character policy
(`Spec.lean:482`). It is a `Prop` over a relation, not a boolean; no decidability instance is
declared, and the parser is the only executable route to it.

The axiom footprint is pinned, and `sorryAx` is refused by the pin build
(`probes/abi/build.sh:143`): `parseBytes_default_sound` and
`parseBytes_default_complete` are checked in `probes/abi/PinCheck.lean:13-16`,
and `parseBytesRev_eq` in `LeanLLVMTest/TokenAssembly.lean:36-38`. All report
`[propext, Quot.sound]`.

## 2. The table

| # | Step | Proved | Assumed | What would falsify it |
|---|---|---|---|---|
| 1 | Theorem at the Lean term | `parseBytes_sound`/`_complete`, `accepted_is_rfc_text`, `rfc_text_accepted_on_policy`, `parseRef_not_invalid_on_valid` (`Correct.lean:2731,4076,4141,4155,4176`); footprint as above | The kernel and the three approved axioms; `RfcText`/`Policy` are the intended reading of RFC 8259/3629/7493 (`contract.md` row 2) | A footprint that grows beyond `[propext, Quot.sound]`, a `sorryAx`, or a released document whose accepted tape decodes outside `RfcText` — the last would contradict a kernel-checked theorem, so it would falsify a row below rather than row 1 |
| 2 | `@[implemented_by parseBytesRev]` (`Parse.lean:692`) | `parseBytesRev_eq (l) (bs) : parseBytesRev l bs = parseBytes l bs`, every input (`ParseRevCorrect.lean:567`, from `parse_rev_agree:97`); soundness/completeness restated at the replacement (`ParseRevPublic.lean:20,30`) | That Lean's compiler substitutes the call. `@[implemented_by]` is a compiler directive; the kernel proves the two definitions equal, not that code generation uses one for the other | The pin's recorded call symbol (`abi_parse_symbol`, `probes/abi/build.sh:181,271`) naming the reference symbol rather than the replacement; or a run where the two descents disagree. Note the pin's shape check is `l*parseBytes*` (`build.sh:182-184`), so it would accept either symbol; the field's value, not the pattern, is the evidence |
| 3 | Lean C backend, assembler, linker | Nothing about machine code | `leanc`, its backend and the linker preserve the function's meaning (`contract.md` rows 8/9, ledger L2) | A verified pin whose object bytes are reproduced yet whose behaviour on a pinned row differs from the Lean model; a rebuild at the same pin producing different bytes (the pin requires byte equality, `probes/abi/README.md:61-64`) |
| 4 | Lean runtime and `ByteArray` ABI | Nothing; no theorem mentions the runtime's layout | The `lean_sarray_object` layout and `lean_sarray_size`/`lean_sarray_cptr` are as the adapter uses them; the input is immutable for the call (`probes/bench/mask_skip.c:22-31`); the compiler and runtime come from the flake, pinned by `toolchain_revision` and `CC=leanc` (`probes/abi/lib.sh:23-35`) | A linked caller that passes a `ByteArray` the runtime lays out otherwise (crash or wrong indexes); a toolchain whose runtime changes layout while keeping `toolchain_revision` |
| 5 | `@[extern]` mask kernel (the optional native selection, **not** in the release entry) | `maskSkip_eq` (`JsonSkipMask.lean:314`): the pure model equals `skipFrom`; `maskSkipNative_eq` (`SkipNative.lean:47`) is that law at the extern's pure body; `maskSkipSelected_eq` (`SkipNative.lean:61`) both selection arms; `parseBytesNative_eq` (`PublicNative.lean:33`) and its two theorems (`:43,54`) | That `leanllvm_json_mask_skip`'s compiled body (`probes/bench/mask_skip.c`) computes `maskSkip`. The extern's pure body is the model; the C object is a separate artifact | A native row whose tokens differ from the scalar entry's (the check requires `out_match=1`); `kernel_blocks=0` on an eligible row (`probes/bench/public-native-check.sh`, assertions 2-3); an adapter object that defines the kernel instead of importing it (`public-native-build.sh:53-70`) |
| 6 | The stage-1 C kernel | `s1_masks_refines` (`JsonS1MasksSteps.lean:3888`) relates the pinned fixture body to `specSpace64`, the word the adapter reads at `%o + 24` | That the fixture is the C text: capture plus per-item normalisation (`probes/install/ir/json-s1-masks.strip.tsv`, `.rewrites.tsv`), and `#guard decide (parseModule …)` (`JsonS1MasksIR.lean:269`) | A red `source-identity.sh` or `ir-identity.sh` at unit `s1`; a fixture whose `#guard` fails; a measured-text change not named by `s1-extra:` (`kernel/json/README.md:99`) |
| 7 | C object identity | Nothing semantic | `source-identity.sh` (tokens) and `ir-identity.sh` (lifted bodies compared with `llvm-diff`) establish that `kernel/json/s1_block.c` is the measured text modulo the named exclusions (`kernel/json/README.md:64-87`) | A token diff, a lifted-body diff, or an exclusion list that hides a changed function; the arms' own mutation controls must redden |
| 8 | Link and load | Nothing | The symbol the caller's emitted C names is the symbol the region object defines (`build.sh:174-188`); the loader maps that object | A link whose response file omits one of the three objects (checked), or a duplicate definition that shadowed the region's symbol at load |
| 9 | Digests and rebuild | Nothing | The 59-field pin (`probes/abi/lib.sh:132-192`) and the verifier that re-reads each field from a file or a tool; the artifact set is the claim's identity | Any of the tamper controls in `probes/abi/check.sh:68-159` being accepted, or a second build publishing a different pin (`check.sh` step 5) |

The pin's field count is **59** at this tree, counted from the array itself (`probes/abi/lib.sh`). An earlier record described it as 52 fields; the array is the authority and the tamper controls are what make the count checkable.

### What the equality does and does not do

`parseBytesRev_eq` quantifies over every `l` and every `bs` and equates the two
Lean *terms*. It is what licenses reading `parseBytesRev_sound` and
`parseBytesRev_complete` as the public theorems. It does not say that the
compiler emits a call to `parseBytesRev` at a `parseBytes` use site (that is
`@[implemented_by]`'s job, and it is compiler behaviour), and it does not say the
emitted C computes either term. Those are rows 2-4. It also does not say the two
terms cost the same: the replacement exists because they do not, and the
performance claim is measured, never derived from the equality.

## 3. The `@[extern]` kernel in detail

The native skip is a *candidate selected entry*, not the shipped one: the
release's `parseBytes` runs the scalar `skipFrom`. `parseBytesNative`
(`PublicNative.lean:27`) is the same parser at `maskSkipSelectedOp`, and its two
contract theorems are the public ones transported by `parseBytesNative_eq`.

What the theorem gives is a statement about the **Lean model**: `maskSkip`
(`JsonSkipMask.lean:248`) is proved equal to `skipFrom` on every byte string and
cursor, and the selection picks it only when the document is at least
`nativeSkipMinInput` and a full block fits (`SkipNative.lean:37,54`). What no
theorem states is that `mask_skip.c` computes `maskSkip`.

The object's relation to the model rests on four observed things, none a proof:

1. **Certification by comparison.** `public-native-check.sh` requires each row's
   native output digest to equal the scalar entry's (`out_match=1`), requires a
   positive `kernel_blocks` on eligible rows, zero calls below the selection
   threshold, and zero blocks on 1 MiB documents with no whitespace run,
   and checks that the certification executable links the counted adapter while
   the timing executable links the release adapter (no counter state). The
   recorded run has 11 rows and 0 mismatches
   (`probes/bench/public-native-paired-transcript.txt`).
2. **The pin of the C unit.** The adapter is compiled against
   `kernel/json/s1_block.c` at the measured line, and the build asserts that the
   adapter imports `leanllvm_json_s1_masks` and defines neither it nor a second
   copy (`public-native-build.sh:53-70`).
3. **The identity arms.** `kernel/json/identity/source-identity.sh` and
   `ir-identity.sh` certify that the unit's text is the measured text modulo the
   named deletion (`s1-extra:` names `s1f_escaped` and the wrapper), and that the
   lifted code agrees.
4. **The refinement of the unit's body.** `s1_masks_refines` is about the pinned
   fixture AST, not the built object; the capture and `#guard` pin are what make
   the fixture the text the C was built from.

Falsifying observations: a native row differing from the scalar one (adapter or
kernel wrong); a kernel-block count on a row with no full block (selection
wrong); an object whose counter symbol set differs (build linked the wrong
object); a pinned fixture whose `#guard` fails (the refinement is about other
bytes).

## 4. Which digests bind the claim

The released-claim artifact is the executable `leanllvm-public-pin`, bound by
`probes/abi/`:

- **Sources and proofs:** `module_source_sha256` (`LeanLLVM/JSON/Public.lean`),
  `region_source_sha256` (`Parse.lean`), `caller_source_sha256`, and the olean
  digests of the first two.
- **Code:** the emitted C and object digests for all three translation units, the
  compiler and driver recorded for each object, and the link driver/command.
- **Link set:** `link_rsp_sha256`, `link_inputs_sha256` (a digest over the object
  set), and `link_object_count`.
- **Target:** triple, data layout, `target_features=none`, `cflags`, ELF class,
  machine, ELF-notes digest.
- **Behaviour:** the committed input and its digest, and the program's stdout.
- **Toolchain:** `toolchain_revision` from `probes/install/toolchain-id.sh`.
- **Theorem:** the two theorem names, their axiom list, and a digest of the
  check's output.

`verify.sh` compares each field to a file or a tool read now, re-derives each
object from its pinned C under the recorded command, and relinks the executable
to identical bytes. The tamper controls change the executable, olean, emitted C,
region object, module source and link response file one at a time, plus a
recorded compile command, and require a refusal each time.

What the pin does **not** bind: a source commit (it binds file paths and file
digests, so the same bytes from another commit are indistinguishable);
declarations, call-site assumptions or external contracts (`contract.md` §6); and
the native entry's objects at all — `mask_skip.o` and `s1_block.o` appear only in
the probe's printed digests and transcript (`public-native-check.sh` output and
`public-native-paired-transcript.txt`), not in a verified pin.

## 5. What the claim is, exactly

At the term: the theorem. At the replacement: the theorem transported by a
kernel-checked equality. At the bytes: a pin that says this executable is the
compilation of this module's emitted C, linked with this object set, under this
toolchain, and that it answers its committed input. At the C object formerly
outside the proof: finite observed agreement plus source and IR identity.

It is not a theorem that the running machine code implements the Lean function,
nor that every C object in the route was proved. The pin's role is to make the
artifact identity exact, so the unproved step is named (compiler, runtime, ABI,
C semantics) rather than hidden in "the build".
