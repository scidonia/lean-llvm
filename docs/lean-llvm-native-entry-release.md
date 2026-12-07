# The native entry's release record: the theorem, the pinned IR, the archive and the route

**6 December 2026 · base `4269e61` · worker `lean-prover-01a2475b` (asia-south1-a,
on-demand).** This page is the release record for the exported native entry
`leanllvm_json_tape_native`: it joins the composed entry theorem at the public limit tuple,
the pinned IR module set and the archive built from it, the installed client route with its
observed output, and the measured comparator rows with their own sources. It states what the
theorem proves, what it assumes, and what remains open, so that the release's claim can be
read in one place without over-reading any of its parts.

The claim is that, for every input within the reference's public limits and every executable
producer linked to the model by `ProducerLink`, the exported entry returns an object past the
caller's frame whose decoded outcome is the reference parser's outcome — and that this
statement, the build that checks it, the pinned artifact and the exercised client route are
the finite set on which the release rests. Nothing here adds a tool: every value on this page
was produced by `lake build` on the release tree, by the capture and client route already in
the tree, or was recorded earlier and is cited at its own revision.

## 1. The claim and its finite basis

The theorem is

```
entry_contract (P : AbiProducer) (m : Mem) (inPtr n a0 next' : Nat)
    (hIn : AbiInput m inPtr n)
    (hframe : inPtr + 24 + hIn.capacity ≤ a0)
    (hn : n < 2 ^ 64) (hptr : inPtr < 2 ^ 64)
    (hfit : AbiProducerFits P n)
    (hlink : ProducerLink P Limits.default hIn.inputBytes)
```

in `LeanLLVM/JSON/Refinement/JsonTapeEntryOutcome.lean:228`. It concludes, for one control
step of `nativeEntryFunction` from `tapeEntryState inPtr maxInput maxDepth maxTokens a0 m`,
that a pointer `p = a0 + 48` is returned with `objectBytes m' p = some out`, and that `out`
decodes to exactly one of three outcomes:

| class | premise | decoded outcome |
|---|---|---|
| gate / over-limit | `Limits.default.maxInput < n ∨ 2 ^ 30 - 1 < n` | the reference's `.error .inputTooLong` |
| accepted | gate open and `P.status = 0` | a `NativeTape` whose tokens, input and count are the reference's tape value, with `NativeWords t P.records` |
| producer refusal | gate open and `P.status ≠ 0` | the reference's own `ParseError`, replayed by `parseBytes`; no producer diagnostic |

The finite basis is: `entry_contract` and the axioms it reports; the two executed-document
rows `entryDoc_object` (`:171`) and `entryDoc_object_control` (`:199`), whose reference side
is the compiled `#guard` at `:163` because `parseBytes` does not reduce in the kernel; the
proof build of the module on the release tree, which checks the module's 15 `#guard_msgs`
axiom pins; the capture and IR-built archive recorded in §11; and the client route `NC1` in
`tests/native-client/native-client.contract.md` whose focused command is
`nix develop -c bash tests/native-client/check.sh`. No further premise is introduced by this
record, and no script, harness or validation tool is added to the tree by it.

## 2. The narrowing

`ProducerLink` (`JsonTapeEntryOutcome.lean:108`) is the one premise the release takes in
place of a walk refinement. It is a `Prop`-valued structure with two fields:

- `decides : P.status = 0 ↔ ∃ ws, producer l bs = .ok ws` — the executable producer's status
  word decides acceptance exactly as the model's `producer` does;
- `records : ∀ ws, producer l bs = .ok ws → P.records = ws` — on acceptance the executable's
  records are the model's.

The module header states its boundary without softening it: there is no universal walk
refinement in this tree from the executable producer to the model's `producer` / `walkRun`
(`WalkSim` is conditional on its interface, and `producer`/`walkRun` are the model), so this
module does not claim one; `ProducerLink` is assumed, not proved from the IR, the C adapter or
the walk. The header also states that the module does not prove the executable producer's
relation to `producer`/`walkRun`, does not identify the compiled object with the pinned IR,
and does not claim the walk's universal refinement. It inherits the trust ledger of
`JsonTapeEntryTheorem`: the backend, the loader, the allocation/dec discipline, the
`AbiProducer` behind the indirect call, and `flat_validate_body`'s contract at the validator
call.

## 3. The term, the call chain and the axiom pin

`entry_contract` is assembled from the landed results, not re-derived:

| component | anchor | what it supplies |
|---|---|---|
| `entry_accept_exit` | `JsonTapeEntryTheorem.lean:568` | the exported symbol's accept arm: one control step, pointer at `a0 + 48`, `PackedResult out P.refusal`, the record words, and the status-zero decode |
| `tapeEntry_refusal_exit` | `JsonTapeEntryOverLimit.lean:309` | the refusal exit at the exported symbol, with the gate-refusal packed result and the `.inputTooLong` decode |
| `entry_overLimit_refusal` | `JsonTapeEntryTheorem.lean:460` | the gate arm at the exported symbol: `.inputTooLong` whenever the limit is below the input length |
| `producerSound` | `NativeEntry.lean:1570` | the model producer is sound at `Limits.default` without a premise: staging refusals, the walk's decision, the staged records and the refusal status |
| `stagedTokensAgree_default` | `JsonTapeValueResumeUniversal.lean:5901` | accepted producer records decode to the reference tape's tokens at the default limits |
| `recordToken_eq_tokenOf` | `JsonTapeProducer.lean:1139` | the entry's record decoder is the record module's token constructor |

The entry edge is `leanllvm_json_tape_native` → `run_tape_entry`, and the adapter's `%4`
parameter is substituted by `leanllvm_json_tape_flat`: the substitution is recorded at
`LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean:453`, and the symbol's `declare` is
`probes/install/ir/tape-native-entry.ll:59`, with target triple
`x86_64-unknown-linux-gnu` and data layout
`e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128` at
`.ll:52-53`.

The axiom pins are these, checked by the build (§12):

| declaration | reported axioms |
|---|---|
| `ProducerLink` | `[propext, Quot.sound]` |
| `entry_contract` | `[propext, Classical.choice, Quot.sound]` |
| `entry_guard_false_ub` | `[propext, Classical.choice, Quot.sound]` |

All are at or below the refinement ceiling `[propext, Classical.choice, Quot.sound]`. The
`ub` class is named with its scope in the module header: `entry_guard_false_ub` (declared in
`JsonTapeEntryTheorem`, footprint pinned in the axiom report at
`JsonTapeEntryOutcome.lean:393-461`) returns
`some .ub` in two control steps when the escape-list guard fails, conditional on that guard's
call environment, register file and entry state. It is not an outcome of the adapter entry —
`entry_accept_exit` and `entry_overLimit_refusal` return — and no claim is made that every
remaining input is `ub`.

## 4. Adapter handoff shapes

The adapter allocates the returned object once, in one of two shapes, and returns no pointer
into the input or into any other object:

- **fast path** — `lean_alloc_sarray(1, 16, 16 + 8*cap)`, header and records written in
  place, the object's size set to `16 + 8*count`;
- **`inputTooLong` pre-check** — the header-only `lean_alloc_sarray(1, 16, 16)`, with only
  the two header words written and no record buffer.

Ownership is the ABI's: the input is passed owned by the Lean runtime and released after the
last read, and the returned object is owned by the caller. A staging allocation failure
panics the runtime rather than reporting a failure — `parseBytes` has no such outcome, and
returning one would put a non-parse result in a parse result's type. The adapter enters no
other runtime code, takes no lock, and keeps no state between calls
(`kernel/json/tape_abi.c:1-60`).

The Lean side states the same object as `PackedResult`
(`LeanLLVM/JSON/Refinement/NativeEntry.lean:260`): size `tapeHeaderBytes + tapeRecordBytes *
r.count`, and the status, reason, found, lit and offset words read back from the header. The
memory side is `objectBytes` (`JsonTapeAbiIR.lean:682`), which reads the size word at
`o + 8` and the object's bytes from `o + 24`. The layout is two 64-bit header words — the
outcome word `status | reason << 8 | found << 16 | lit << 24` and the refusal's offset — then
one little-endian 64-bit record per token in document order (`kernel/json/tape_abi.c`).

## 5. Boundary predicates

The entry's hypotheses are the adapter's interface, stated once each:

- `AbiInput m inPtr n` (`JsonTapeAbiIR.lean:953`) — the caller's `ByteArray` object at
  `inPtr`: 2-byte aligned, tag `0xF8000000`, size word `n`, refcount 1, capacity word, the
  data bytes over `[inPtr + 24, inPtr + 24 + n)`, and `n ≤ capacity`;
- `AbiProducerFits P n` (`:967`) — the producer's fit record: `P.count = P.records.length`,
  `P.count ≤ n`, status not 5, the four header bytes below 256, the offset and count below
  `2 ^ 64`;
- `PaddedInputFrame bs window` (`NativeEntry.lean:181`) — the `FLAT_PADDED_BASE=1` arm: the
  walk's base is `producerWindow bs`, the before/document/after zeros, so the window provides
  the zero at `n` and the walk compares that position without loading it;
- `ShippedReadFrame input mem` (`:203`) — the `FLAT_PADDED_BASE=0` shipped arm: every read at
  `[0, input.size)` is the caller's byte, and the relation says nothing about a byte past the
  frame because the sentinel position is never loaded.

The frame premise of the theorem, `inPtr + 24 + hIn.capacity ≤ a0`, is the caller's own: the
object is allocated past the input's frame.

## 6. Byte transport modes

`kernel/json/tape_abi.c`'s header states the two input-memory relations the walk may be built
under, selected by `FLAT_PADDED_BASE`:

- **base 0 (shipped).** The walk reads `doc[0, n)` only. `tape_flat.c` writes the sentinel
  value `n` into the entry stream and the arm keeps the caller's document as its base, but at
  each of the six end-of-input states the walk compares the sentinel position with `n` before
  loading it, so those states refuse without indexing `doc[n]`. The shipped recipes compile
  base 0 (`probes/bench/native-tape.sh`), and the Lean relation is `ShippedReadFrame`.
- **base 1.** The walk reads a padded window of `TAPE_PAD_BEFORE` zero bytes, the document,
  and `TAPE_PAD_AFTER` zero bytes; the sentinel is the window's first trailing zero. The Lean
  relation is `PaddedInputFrame`.

Beyond the in-frame reads the entry makes earlier (the staging copy, the noncharacter
prefilter and the BOM check), the post-walk caller reads are two: `found`, which is
`data[offset]` only when `offset < n`, and the literal discriminator, which scans backwards
from `min offset (n - 1)` and stops at index zero.

The two public byte-delivery entries are distinct and stay distinct:

- `parseBytesNativeTape` (`LeanLLVM/JSON/ParseNative.lean:252`) — the certified entry: one
  call to `leanllvm_json_tape_native`, decoded by `decodeNativeOut`; the producer checks
  string bodies and number lexemes, so its acceptance is the reference's;
- `parseBytesNativeTapeDelivery` (`:282`) — the wider delivery entry over
  `leanllvm_json_tape_native_delivery`: it does not check string bodies or number lexemes,
  and those checks belong to the consumer on that path (the materialiser's `stringOfRecord`
  and `numberOfRecord`), which replays the reference for the certified error.

`entry_contract` is about the former. The delivery entry is not covered by it, and the
release pin's entry module does not contain the delivery wrapper.

## 7. Object typing

`NativeTape` (`ParseNative.lean:88`) is `input`, `buffer` and `count`: the caller's bytes,
the packed tape, and the record count. `decodeNativeOut` (`:187`) reads the header's two
words; status zero returns
`{ input, buffer := out, count := (out.size - 16) / 8 }` without consulting the reference,
and a non-zero status replays `parseBytes` on the same bytes, returning the reference's error
verbatim and falling back to the producer's own word only when the reference accepts.

The token view is `NativeTape.tokens` (`:114`), and its algebra is in `JsonTapeProducer.lean`:
`NativeWords t ws` (`:1158`) names the count, the extent `16 + 8 * t.count` and the record at
every counted offset; `NativeWords.tokens_eq` (`:1170`) says a packed tape whose records are
`ws` exposes exactly `ws` decoded by `recordToken`, in document order; and
`recordToken_eq_tokenOf` (`:1139`) identifies the decoder with `tokenOf`. The object is
exactly `16 + 8 * count` bytes: the status word, the offset word and one 64-bit record per
token.

`NativeWords` is stated in `JsonTapeProducer` as an open buffer-shape premise, with no
inhabitant constructed there and nothing in that module tying it to
`parseBytesNativeTape`'s allocation. The composed theorem does not assume it: the accept arm
of `entry_contract` concludes `NativeWords t P.records` from the executed adapter run, whose
`PackedResult` fixes the extent and whose record writes fix the words.

## 8. Lean entry wiring

`nativeEntryFunction` (`JsonTapeEntryIR.lean:252`) is the parsed body the release pin carries:
one block, `entry`, whose single instruction is a call
`%5 = run_tape_entry(%0, %1, %2, %3, @leanllvm_json_tape_flat)` returning `%5`. The
execution side is `entryCallsAt` (`JsonTapeEntryOverLimit.lean:59`), which gives that one
call target its adapter body, whose own `%4` is the `AbiProducer` the theorem is given, and
`tapeEntryState` (`:73`), which seeds the entry's registers and memory.
`entryCallsAt_run_tape_entry` (`:82`) supplies the one control step and the return: the call
resolves to the adapter body under the given producer and the step returns. That single step
is what every arm of `entry_contract` elaborates, so the gate, accept and refusal arms share
one entry wire. The returned pointer's `p = a0 + 48` fact is the arms' exits' — `entry_accept_exit`
and `tapeEntry_refusal_exit`, cited in §3 — not this step's conclusion.

## 9. The reference's public content limits

The theorem is stated at `Limits.default` (`LeanLLVM/JSON/Parse.lean:36`), the public route's
limit tuple:

| field | value |
|---|---|
| `maxInput` | `1048576` (1 MiB) |
| `maxDepth` | `128` |
| `maxTokens` | `1048576` (1 Mi tokens) |

The gate compares the input's length with `maxInput` and with the entry's own bound
`2 ^ 30 - 1` (`nativeInputBound`, the one constant the Lean entry and the C entry name: a
record holds 30-bit offsets). The theorem also carries the pointer/length premises the ABI
needs — `n < 2 ^ 64` and `inPtr < 2 ^ 64` — and the caller's frame premise
`inPtr + 24 + hIn.capacity ≤ a0`. At `Limits.default` no further limit premise remains:
`producerSound`, `walkDecidesLikeReference_default` and `stagedTokensAgree_default` are
unconditional there.

## 10. Measured IR and call inventory

The release entry module is `probes/install/ir/tape-native-entry.ll`: a fresh emission of
`kernel/json/tape_abi.c` with clang 21.1.8 plus the adapter's `define` block as the committed
`probes/install/ir/tape-abi.ll` text. The pin in `JsonTapeEntryIR.lean` covers three parsed
modules, the exported symbol, the target triple and data layout, the eighteen live call
symbols reachable from the export, and each call's resolution — a parsed definition in one of
the three modules, a named external contract, or a modelled intrinsic
(`releaseCalls`, `JsonTapeEntryIR.lean:408`; `releaseManifest`, `:428`). The `%4`
substitution is recorded as `("%4", .contract "leanllvm_json_tape_flat")` and checked against
the bytes the adapter's call site witnesses. `checkRelease` re-parses the pinned bytes and
rejects a digest, length, census, call set or pinned body that disagrees with its record, a
call with no resolution, a substitution the bytes do not witness, and a target layout that
disagrees. The proof is structural and decidable; no semantic refinement is claimed by that
module.

The capture on this release tree measured the artifact (§11):

- 13 pinned modules and 13 IR compiles, 0 C compiles;
- the archive's 13 members are all reachable, none unreachable;
- the entry `leanllvm_json_tape_native` is `T` in `tape_abi.o` at offset
  `0000000000000000`, and the entry's only relocations are `.text.run_tape_entry` and
  `leanllvm_json_tape_flat`;
- external undefined symbols:
  `__memcpy_chk __stack_chk_fail free lean_alloc_object lean_dec_ref_cold
  lean_internal_panic_out_of_memory lean_notify_assert malloc memcpy memset`;
- intrinsics named by the pinned IR: `llvm.ctlz.i64 llvm.ctpop.i32 llvm.ctpop.i64
  llvm.cttz.i16 llvm.cttz.i32 llvm.cttz.i64 llvm.lifetime.end.p0 llvm.lifetime.start.p0
  llvm.memcpy.p0.p0.i64 llvm.memset.p0.i64 llvm.trap llvm.umax.i64 llvm.umin.i32
  llvm.umin.i64 llvm.usub.sat.v32i8 llvm.x86.avx.ptestz.256 llvm.x86.avx2.pshuf.b
  llvm.x86.bmi.pdep.64 llvm.x86.pclmulqdq llvm.x86.sse2.pmadd.wd
  llvm.x86.ssse3.pmadd.ub.sw.128`.

## 11. Artifact identity

Two bodies of artifact values appear on this page and are kept apart: the values observed on
this release tree in this run, and the values the recording page recorded at its own sources
(`248b8d4`). The kernel tree and `probes/bench/native-tape.sh` are byte-identical between
`248b8d4` and `4269e61`, which is why the recorded measurement describes this artifact's
inputs; the digests below are still each labelled with the run that observed them.

### Captured on the release tree in this run

| item | value |
|---|---|
| capture | `20261206T233306Z-8lOQsM` |
| capture manifest sha256 | `e197dad85a73dfa1fc9e3afda278ec7cf438e1b08e31a3770d3d56816968b7ff` |
| `SHA256SUMS` | `63db4fa5bbe0d22b5c89d97831a93e718fa3f51a48a3054ad2a39d297173e72a`, 15 entries, `sha256sum -c` OK |
| pinned modules | 13 `ir/*.ll` texts |
| IR compiles / C compiles | 13 / 0 |
| IR-built archive | `17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562`, 235,632 bytes, 13 members |
| C-built archive (contrast; also the relink variant) | `7ed801002e252d0d248001b6da6fde996b57a67d9ed8cb2333ec9ebbc48e747d` |
| defining member | `tape_abi.o`, `leanllvm_json_tape_native` as `T` at offset `0` |
| link-map binding | `libnative_tape.a(tape_abi.o)` ← `ParseNative.c.o.export (leanllvm_json_tape_native)` |
| client executable, first build | `6bddf4c31840b5e1f4359616643cf5328e4cc9552427880e6cbac9ee1836d6f2` |
| client executable, after the archive change | `ee26e7d4dd84373147bc49580c838fac62a9645a30ecc9c8f6ad755d5f0e0c30` |
| client executable, after restoring the pinned archive | `6bddf4c31840b5e1f4359616643cf5328e4cc9552427880e6cbac9ee1836d6f2` |

The 15 `SHA256SUMS` entries are the ones the capture writes
(`probes/bench/native-tape-ir.sh:211`): `manifest.tsv`, the C-built archive
`archive/libnative_tape.c-built.a`, and the 13 pinned module texts `ir/*.ll`.

The IR-built archive is not byte-identical to the C-built one: 11 of the 13 per-member hashes
differ, and `s1_block.o` and `tape_abi.o` are byte-identical. The measured claim is about the
archive's identity and behaviour, not object equality with the C build.

### The recorded release artifact (at sources `248b8d4`, from the recording page)

| item | value |
|---|---|
| capture | `20261206T061544Z-PUeeyL`, worker `lean-prover-01a2475b` |
| capture manifest | `e93b7e582df4db922d45d6a5dce7bd0742303ae04a83f71b5f8caac541350e33` |
| `SHA256SUMS` | `db75ecbba0122e8381da04c580c687992b9e242f065c551f304a6816028cff3d`, 15 entries, `sha256sum -c` OK |
| measured executable | `leanllvm-json-structural-pair`, `0c7258e82b39c2f6d16dd71040dd259ed325748e18eb883a0587383dfadab93b`, 3,915,056 bytes |
| adapter archive | `libll_simdjson_lean.a` `88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc` |
| `structural_ptr.o` | `ea8b4463083d995ff4b92df35198d5480d6cc988a318befe46c488a6c6951c69` |
| corpus | `remeasure-2026-12`, manifest `7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`, six documents, 208,896 bytes |
| driver manifest | `73a25a05014d60829b2085266b5ec7721f7ed8801d9e7987ad3af6613b305f9a` |
| compiler | clang 21.1.8; Lean 4.35.0 |
| pre-timing check | `CHECKSUM mode=check docs=6 agree=36 mismatch=0` |

The measured `leanllvm-json-structural-pair` and the client route's `native_client` (under
`tests/native-client/.lake/build/bin/`) are different executables with different digests;
the client's identity is the PASS line's (§14), and the structural-pair digest is the
recording page's, not this route's. The recording page's IR-built archive carries
`17988660…`, the same digest this run's capture produced, so the measured executable was
linked from the archive identity recorded above.

## 12. The proof build gate and its cross-reference

The gate the release names is the default target,

```
nix develop -c lake build
```

run on the release tree at `4269e61`: exit 0 with
`Build completed successfully (2732 jobs).` The release-cone build, the target that carries
the release theorem and that the gate build includes, is

```
nix develop -c lake build LeanLLVM.JSON.Refinement.JsonTapeEntryOutcome
```

run on the same release tree at `4269e61`: exit 0 with
`Build completed successfully (713 jobs).`, and no axiom-pin mismatch. The module's 15
`#guard_msgs` pins are checked by the release-cone build, and the gate build includes that
module, so a `sorry` in a pinned declaration would have added `sorryAx` to its reported
axioms and failed the pin. The declarations are reported as:

| pinned declaration | axioms |
|---|---|
| `ProducerLink` | `[propext, Quot.sound]` |
| `entryDocInput` | none |
| `entryDocInput_mem` | none |
| `entryDocW` | none |
| `entryDocSRet_frame` | `[propext, Quot.sound]` |
| `entryDocSummary` | `[propext, Quot.sound]` |
| `entryDoc_object` | `[propext, Classical.choice, Quot.sound]` |
| `entryDoc_object_control` | `[propext, Classical.choice, Quot.sound]` |
| `entry_contract` | `[propext, Classical.choice, Quot.sound]` |
| `entryContractWitnessP` | none |
| `entryContractWitnessModel` | `[propext, Quot.sound]` |
| `entryContractWitnessFits` | none |
| `entryContractWitnessLink` | `[propext, Quot.sound]` |
| `entry_contract_witness` | `[propext, Classical.choice, Quot.sound]` |
| `entry_guard_false_ub` | `[propext, Classical.choice, Quot.sound]` |

The cross-reference is `docs/json-certification-gap.md:65-80`: the certified path's contract
is `NativeContract.NativeParserCorrect`, reached as `nativeParserCorrect_IR` from
`nativeRunObservableIR` under the single premise `nativeTapeRunBridge`, a `Prop` definition
with no inhabitant in the tree; `NativeRunObservable Limits.default` is itself uninhabited.
The relation between the two records is explicit and must not be read the other way:

- `entry_contract` proves the adapter entry's outcome from `ProducerLink`;
- it does not inhabit `nativeTapeRunBridge`, and it does not replace the
  `nativeParserCorrect_IR` route the gap page records;
- the measured gate is behavioural evidence about the IR-built artifact over the frozen
  corpus and shapes, not evidence for the bridge, and it does not stand in for it.

The one premise still carries the pinned `.ll`'s translation to machine code, the FFI binding
of `leanllvm_json_tape_native` and the Lean↔C ABI, the runtime's allocation, libc and
intrinsic semantics, and the model-fidelity equation that the linked entry computes
`nativeTapeRunIR`. None of those is proved here.

## 13. The measured comparators

The measurement is the recording page's (`docs/json-competitor-remeasure.md`), sources at
`248b8d4`, on the frozen `remeasure-2026-12` corpus and the same host session. The
simdjson rows below are that record's. On 7 December both comparators were re-run on this
release tree at `70e5cde` in a single session on the same CPU model; that session's rows
are in the subsection below, and the yyjson row this record previously lacked is present.

### simdjson 5.0.5 (pair arm B)

Unit: nanoseconds per call; the ratio column is the median of the six round ratios, so it is
not exactly the quotient of the medians beside it.

| document | A-native-tape ns | B-simdjson ns | A/B |
|---|---:|---:|---:|
| catalog-48k | 56,496 | 53,247 | 1.0691 |
| settings-12k | 15,981 | 15,284 | 1.0406 |
| escapes-24k | 19,427 | 17,682 | 1.1061 |
| coords-48k | 92,654 | 104,732 | 0.8863 |
| sessions-48k | 53,238 | 50,850 | 1.0370 |
| locales-24k | 24,010 | 20,439 | **1.1905** |

Geomean **1.0509**; worst document `locales-24k` **1.1905**; the aggregate passes the 1.10
bar and the worst document passes the 1.25 per-workload ceiling.

### 7 December: both comparators on this release tree

A single session at `70e5cde` re-ran the frozen six documents through all three actors on
one host (INTEL XEON PLATINUM 8581C, 8 vCPU, Linux 6.18.64): the pair executable
`390a8fcd…` linked against the IR-built archive `17988660…` (byte-identical to §11's) and
the adapter `88e89139…`; simdjson 5.0.5 as pair arm B; yyjson 0.13.0 built from the pinned
tarball (`34e0f62a…`) with clang 21.1.8 (`8e19b82b…`). Six rounds alternated the arms in
`ab`/`ba` order, one process per trial pinned to CPU 0, 21 timed repetitions per row. The
pair's 216 rows all report `agree=true`; the pre-timing check reported
`CHECKSUM mode=check docs=6 agree=36 mismatch=0` and the self-check 59/0. Ratios are the
per-round paired ratios' medians over the six rounds.

| document | A-native ns | B-simdjson ns | A/B | yyjson ns | A/yy |
|---|---:|---:|---:|---:|---:|
| catalog-48k | 55,912 | 53,704 | 1.0451 | 59,164 | 0.9506 |
| coords-48k | 92,718 | 104,017 | 0.8965 | 91,258 | 1.0343 |
| escapes-24k | 19,252 | 17,166 | 1.1273 | 18,686 | 1.0315 |
| locales-24k | 23,979 | 20,440 | **1.1778** | 26,769 | 0.8911 |
| sessions-48k | 52,360 | 50,214 | 1.0361 | 56,819 | 0.9150 |
| settings-12k | 15,572 | 15,230 | 1.0194 | 13,833 | **1.1279** |

Against simdjson: geomean **1.0465**, worst document `locales-24k` **1.1778** — pass.
Against yyjson: geomean **0.9885**, worst document `settings-12k` **1.1279** — pass. The
session's executable hash `390a8fcd…` is this host's relink of the same archive and adapter,
both identical to §11; the executable hash in §11 remains the 6 December session's artifact.
The `0.9793` geomean recorded at `649ec5b` is that predecessor's value and is not used here.

### Oracle, control and session

The frozen corpus oracle's per-document `(count, digest)` pairs are the output of its
independent Python tree walk over the parsed document
(`docs/json-competitor-remeasure.md`, section "The gate, before any timing", lines 225-242).
They are values the corpus was verified against, not a measurement or re-measurement on this
tree, and not rows of any measured arm. The corpus manifest,
`7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`, is the same manifest the
release record cites in §11; the release's own pre-timing check on it reported
`CHECKSUM mode=check docs=6 agree=36 mismatch=0`.

| document | count | digest |
|---|---:|---|
| catalog-48k | 6,495 | `0x024aa277a9c43b59` |
| settings-12k | 2,121 | `0xde7c4cf3dfd0aeb2` |
| escapes-24k | 1,282 | `0x078487b96ccf8b65` |
| coords-48k | 8,466 | `0x55e017c8c6ec78b5` |
| sessions-48k | 6,158 | `0x34694a5aeddba805` |
| locales-24k | 2,450 | `0xb3066c0b78afd75f` |

- Before any timed call the digest oracle ran `CHECKSUM mode=check docs=6 agree=36
  mismatch=0`; across the run, 216 heldout rows carried 0 mismatches and 180 rows carry
  `agree=true`, none `false`.
- The negative control is the `649ec5b` predecessor's and is labelled with that revision: the
  U+FDD0 twin was refused (`status=1 reason=9 offset=52 count=0 digest=7ecbf74019b8f8f9`)
  and the U+00B7 twin was accepted (`status=0 count=4591 digest=757ab66618aa929b`).
- Session record: INTEL XEON PLATINUM 8581C, 8 vCPU, 62 GB, KVM; six rounds alternating the
  arms in ab/ba order, one process per trial pinned with `taskset -c 0`, 21 timed repetitions
  per row, steal 0.

The per-document rows and the full artifact table are in
`docs/json-competitor-remeasure.md`'s top section; the corpus population is in the page's
`## The population` section (`docs/json-competitor-remeasure.md:439`), and the oracle table
is in its `### The gate, before any timing` section (`:235-241`).

## 14. The advertised route

The route the release advertises is the client contract `NC1` in
`tests/native-client/native-client.contract.md`, whose focused command is

```
nix develop -c bash tests/native-client/check.sh
```

run on the release tree with `NATIVE_TAPE_IR_REVISION=4269e61`. It exited 0 and printed:

```
stage 1: clean client build
stage 2: link map and the defining archive member
stage 3: the executable on both fixtures
stage 4: archive change relinks
stage 5: an unchanged archive leaves the executable and map alone
stage 6: restoring the pinned archive
PASS: revision=4269e61 manifest_sha256=e197dad85a73dfa1fc9e3afda278ec7cf438e1b08e31a3770d3d56816968b7ff archive_sha256=17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562 baseline_exe_sha256=6bddf4c31840b5e1f4359616643cf5328e4cc9552427880e6cbac9ee1836d6f2 relink_exe_sha256=ee26e7d4dd84373147bc49580c838fac62a9645a30ecc9c8f6ad755d5f0e0c30 restored_exe_sha256=6bddf4c31840b5e1f4359616643cf5328e4cc9552427880e6cbac9ee1836d6f2 map_row=.lake/link/libnative_tape.a(tape_abi.o) <-                               /home/sa_109093299163291667573/lanes/n6/.lake/build/ir/LeanLLVM/JSON/ParseNative.c.o.export (leanllvm_json_tape_native)
```

On 7 December the same focused command was re-driven on `main` at `794e816` (this record's
own commit). It exited 0 with all six stages and reported

```
PASS: revision=794e81641c732f34528e90fe348ed09d01d39516 manifest_sha256=f950064a966a3c4ff51630817b9d3ee25f90a57d6b9465c1589e50f74bab260a archive_sha256=17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562 baseline_exe_sha256=82a02f27e3d060edddc7d02e30ab3ed6a243864cc85d46f313b8a1ec51d718b8 relink_exe_sha256=6c0a62eaea912513919b58c84e2402ebddfbe6915d578776d29304eed7bc8ab2 restored_exe_sha256=82a02f27e3d060edddc7d02e30ab3ed6a243864cc85d46f313b8a1ec51d718b8 map_row=.lake/link/libnative_tape.a(tape_abi.o) <- …/ParseNative.c.o.export (leanllvm_json_tape_native)
```

The manifest differs from the 6 December run because a fresh capture was taken there
(`20261207T200542Z-Q6Q5CC`); the pinned archives are unchanged (`17988660…` and the C-built
`7ed80100…`). The executable hashes are that host's links, and the map row's elided prefix
is the local client's `.lake/build/ir`. The two fixture rows below printed identically.

The route invokes the installed executable directly on the tracked fixtures and observes:

- `{"a":1}` → `status=ok count=5 extent=56 tokens=5` and `kinds=2,10,5,9,3`, exit 0.
  `NativeClient.lean` prints `status=ok` only when the native tape's tokens equal the
  reference `parseBytes` tokens; a mismatch prints `status=diverged` and exits 1, so this row
  is the semantic-equality observation, not a count alone;
- `{"a":1` → `status=error kind=invalid reason=expectedCloseBrace offset=6`, exit 0 — the
  refusal row, byte-for-byte the reference's.

What the six stages establish, in order: a clean client build against the pinned archive
(capture selected by the archive digest `17988660…`, a capture not carrying it being a setup
failure); the link map and the defining member, with `leanllvm_json_tape_native` global text
`T` in `tape_abi.o`; both fixtures on the installed executable; an archive change to the
C-built variant relinking the executable and leaving both document rows unchanged; an
unchanged archive leaving the executable and map untouched; and restoring the pinned archive
reproducing the first executable's digest. The restored digest equalling the baseline is what
attributes the archive-change difference to the archive rather than to linker
nondeterminism.

## 15. Cross-references

- **The recording page** — `docs/json-competitor-remeasure.md`: the artifact table, the
  heldout rows, the corpus, the protocol and the predecessor's labelled rows, at sources
  `248b8d4` and `649ec5b`.
- **The walk contract** — `docs/json-tape-walk-ir-result.md`: the shared relation `WalkSim`
  (`LeanLLVM/JSON/Refinement/JsonTapeWalkIR.lean:52`) and the fourteen proved cutpoints with
  their axiom pins; the string cutpoint is
  stated over `WalkSim` and `walkCutFunction`. `WalkSim` is conditional on its interface, and
  the walk's universal refinement from the executable producer to the model is not claimed
  there or here.
- **The packed-tape contract** — `docs/json-tape-contract.md`: the record layout decision, the
  token view and its laws, and `PackedRefines`, stated and not proved; the entry's packed
  result becoming a `Tape` theorem is what that page leaves open.
- **The certification gap** — `docs/json-certification-gap.md:65-80`: `nativeTapeRunBridge`
  uninhabited, `NativeRunObservable Limits.default` uninhabited, and the measured gate
  explicitly not evidence for either.
- **The public contract and trust boundary** — `docs/lean-llvm-public-contract.md` and
  `docs/json-entry-trust-boundary.md`, unchanged by this record.

## 16. What this record does not claim

- No proof of `nativeTapeRunBridge`, and therefore no replacement for
  `nativeParserCorrect_IR`: the certified route is unchanged and still conditional on that
  premise.
- No universal walk refinement from the executable producer to the model's `producer` /
  `walkRun`; `ProducerLink` is assumed, not proved, and says only what §2 states.
- No identity between the compiled object and the pinned IR. The archive digest is an
  artifact identity; the IR module digests pin the inputs, not the machine code's equality
  with them.
- No proof that the walk's guard-false class is confined to the executed inputs; the `ub`
  statement is conditional on its call environment, register file and entry state, and no
  claim is made that every remaining input is `ub`.
- The yyjson and simdjson rows in §13's 7 December subsection are that session's; the
  recording page's rows remain its own sources, and the `649ec5b` yyjson row is the
  predecessor's and is not used.
- No claim that `entry_contract` covers the delivery entry `parseBytesNativeTapeDelivery`;
  it is about `parseBytesNativeTape`.
- No claim that the measured comparator rows were re-observed here: they are the recording
  page's values at its sources, and the tree identity that makes them describe this
  artifact's inputs is stated in §11.
- No new executable, script, harness or validation tool is part of this record; the release
  claim is the theorem, the pin set, the artifact digests and the exercised route named above.
