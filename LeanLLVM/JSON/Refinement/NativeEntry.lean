/-
The native entry's execution, defined.

`parseBytesNativeTape` (`LeanLLVM/JSON/ParseNative.lean`) is one call to
`leanllvm_json_tape_native` and the adapter's packed object.  This module writes
down that execution at the observation the entry exposes, instead of leaving the
opaque `nativeTapeRun` unconstrained:

* the **input-memory relation**, at the two `FLAT_PADDED_BASE` arms.  The
  shipped recipes compile `FLAT_PADDED_BASE=0` (`native-tape.sh`'s default and
  `tape_flat_walk.c`'s), where the walk's base is the caller's `doc`: it reads
  `doc[0, n)` only, because each of the six end-of-input states compares the
  sentinel position `n` with the document's length and refuses without loading
  `doc[n]`; `ShippedReadFrame` states the caller-byte relation, and the sentinel
  needs no byte.  The alternative `FLAT_PADDED_BASE=1` arm reads the staged
  `producerWindow` (three zero bytes, the document, 128 zero bytes), which
  provides the window's zero at `n`; the walk compares that position without
  loading it, as it does in the shipped arm.  `PaddedInputFrame` is that
  branch.  `WalkBase` and `BuildReads` select the arm and say which build each
  branch describes;
* the **header**, on every outcome: the packed object's size is
  `16 + 8 * count` and its first two words are the status word (status, reason,
  found, literal) and the offset (`PackedResult`, `statusOf`, `reasonOf`,
  `foundOf`, `litOf`, `offsetOf`), which are exactly `decodeNativeOut`'s reads;
* the **returned status**, `producerHead`'s word for the producer model's
  outcome, and the **owned result buffer**: the adapter's allocation on the
  fast path is `lean_alloc_sarray(1, 16, 16 + 8*cap)`, and the `inputTooLong`
  pre-check allocates the header-only `lean_alloc_sarray(1, 16, 16)`.  Both
  write `16 + 8 * count` (`count = 0` on the pre-check) and both are the
  adapter's own object.  The runtime and allocation statement that ties the C
  object to `PackedResult` is `NativeRunRefines`; `ByteArray` carries no pointer
  identity, so the ownership half (the input is `lean_dec`'d and the output is
  the fresh allocation) is named there rather than invented as a Lean
  predicate.

From that relation the module proves what the entry's contract needs:

* `nativeWords_of_run` builds the packed buffer's token view `NativeWords` that
  `producer_native_refinement` consumes, deriving the extent from the header's
  allocation rather than assuming it;
* `parseBytesNativeTape_extent` gives the decoded `NativeTape`'s extent on every
  successful outcome;
* `decodeNativeOut_replays_reference` and
  `decodeNativeOut_hides_no_false_refusal` show the refusal replay: a
  reference refusal is returned verbatim, and a spurious producer refusal
  (status non-zero while the reference accepts) surfaces as the producer's own
  word, never as a reference error.  `decodeNativeOut_outcome_iff` states the
  exact agreement hypothesis under which the entry's outcome shape is the
  reference's;
* `nativeParserCorrect_of_sound` (and its decomposed-parts form
  `nativeParserCorrect_of_parts` via `producerSound_of_parts`) inhabits
  `NativeParserCorrect` from the allocation relation `NativeRunRefines` alone.
  The producer/reference agreement is now the theorem `producerSound`, assembled
  from `stageRefusesLikeReference_default` (the gate's three refusals are
  reference refusals), N5's `walkDecidesLikeReference_default` and
  `stagedTokensAgree_default`, and `JsonTapeOutcome.modelRefusalStatus`;
* `stageRefusesLikeReference_default` is the staging gate's refusal branch, and
  its UTF-8 case rests on `parseBytes_ok_utf8Chars` and
  `utf8Chars_kUtf8Verdict`.  The first is the grammar-span invariant
  `validDocument_utf8Chars` read through `parseRef_sound`; the second is the
  DFA's verdict completeness, `utf8Chars_klStage_zero` plus the tail walk
  `kTailComplete_of_utf8Chars`.

The one premise this module does not supply is named exactly:

* `NativeRunRefines` — the C adapter's allocation and packing are
  `PackedResult` for the producer model's outcome, and the input is consumed.
  This is the runtime assumption; the allocations that own the buffer are the
  fast path's `lean_alloc_sarray(1, 16, 16 + 8*cap)` and the pre-check's
  header-only `lean_alloc_sarray(1, 16, 16)` in `kernel/json/tape_abi.c`, whose
  `lean_sarray_set_size(out, 16 + 8*count)` is `PackedResult.extent`.

The module is one module because the entry contract's construction is one proof
cone: the packed-object and replay facts, the producer agreement and its gate
and UTF-8 lemmas, and the entry theorem are stated and used together, so their
evidence belongs with the contract it supports.  `Classical.choice` enters the
pins only through `walkDecidesLikeReference_default` and
`stagedTokensAgree_default`; `modelRefusalStatus` is choice-free.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.TapePacked
import LeanLLVM.JSON.Refinement.NativeContract
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonTapeOutcome
import LeanLLVM.JSON.Refinement.JsonTapeValueResumeUniversal
import LeanLLVM.JSON.Utf8
import LeanLLVM.JSON.Refinement.JsonUtf8Fused
import LeanLLVM.JSON.Refinement.JsonUtf8Spec
import LeanLLVM.JSON.Refinement.JsonUtf8Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.JSON.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The input-memory relation

The walk's base is selected by `FLAT_PADDED_BASE` in
`kernel/json/tape_flat_walk.c`.  The shipped recipes compile it at `0`
(`probes/bench/native-tape.sh`'s default, and the header's own default), so the
walk's base is the caller's `doc`; the alternative arm (`1`) reads the staged
window.  `BuildReads` is that choice, and the two structures below are its
relations.

The shipped arm reads `doc[0, n)` only.  Its entry stream ends in the sentinel
position `n`, and each of the six states that would read a position (`value`,
`obj_first`, `obj_key`, `expect_colon`, `arr_first`, `after_value`) compares it
with the document's length first: at `n` the state refuses without a load, so
the walk never touches `doc[n]`.  `ShippedReadFrame` is the caller-byte
relation; the sentinel requires no memory.  The `FLAT_PADDED_BASE=1` arm reads
the staged window, which provides the window's zero at `n`; the walk compares
that position without loading it. -/

/-- The three zero bytes the staged window carries before the document
(`TAPE_PAD_BEFORE`), used by the `FLAT_PADDED_BASE=1` arm. -/
def tapePadBefore : Nat := 3

/-- The zero bytes the staged window carries after the document
(`TAPE_PAD_AFTER`); the classifier reads a whole sixty-four-byte block. -/
def tapePadAfter : Nat := 128

/-- The `FLAT_PADDED_BASE=1` window: the caller's document with the adapter's
zero padding on both sides.  `kernel/json/tape_flat.c` allocates exactly this
window (`TAPE_PAD_BEFORE`, the `memcpy` of the document, `TAPE_PAD_AFTER`
zeroes); the classifier, escape list and walk read it in sixty-four-byte
blocks. -/
def producerWindow (bs : List UInt8) : List UInt8 :=
  List.replicate tapePadBefore 0 ++ bs ++ List.replicate tapePadAfter 0

/-- The window is the input plus the two padding extents. -/
theorem producerWindow_length (bs : List UInt8) :
    (producerWindow bs).length = tapePadBefore + bs.length + tapePadAfter := by
  simp [producerWindow, tapePadBefore, tapePadAfter, Nat.add_assoc]
  omega

/-- A byte the padded-base entry reads from the leading padding is the staged
zero. -/
theorem producerWindow_padBefore {bs : List UInt8} {i : Nat}
    (hi : i < tapePadBefore) : (producerWindow bs).getD i 0 = 0 := by
  unfold producerWindow tapePadBefore at *
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simpa using hi)]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> rfl

/-- A byte the padded-base entry reads inside the document is the caller's
byte. -/
theorem producerWindow_caller {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    (producerWindow bs).getD (tapePadBefore + i) 0 = bs.getD i 0 := by
  unfold producerWindow tapePadBefore at *
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp

/-- A byte the padded-base entry reads from the trailing padding is the staged
zero; in particular the window's byte at the sentinel index `n` is zero. -/
theorem producerWindow_padAfter {bs : List UInt8} {j : Nat}
    (hj : j < tapePadAfter) :
    (producerWindow bs).getD (tapePadBefore + bs.length + j) 0 = 0 := by
  unfold producerWindow tapePadBefore tapePadAfter at *
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega)]
  have hidx : 3 + bs.length + j - (List.replicate 3 0 ++ bs).length = j := by
    simp
    omega
  rw [hidx, List.getElem?_replicate, ite_eq_left hj]
  rfl

/-- The `FLAT_PADDED_BASE=1` input-memory relation: the walk's base is the
staged window, which provides the window's zero at `n`; the walk compares that
position and never loads it.  This is the alternative build; the shipped
recipes compile `FLAT_PADDED_BASE=0` and use `ShippedReadFrame`. -/
structure PaddedInputFrame (bs : List UInt8) (window : List UInt8) : Prop where
  /-- The window is the padding, the document and the padding. -/
  window_eq : window = producerWindow bs

/-- Inside the document, the window byte is the caller's byte. -/
theorem PaddedInputFrame.caller {bs window : List UInt8}
    (h : PaddedInputFrame bs window) {i : Nat} (hi : i < bs.length) :
    window.getD (tapePadBefore + i) 0 = bs.getD i 0 := by
  rw [h.window_eq]
  exact producerWindow_caller hi

/-- Outside the document, the window byte is zero padding. -/
theorem PaddedInputFrame.padding {bs window : List UInt8}
    (h : PaddedInputFrame bs window) {j : Nat} (hj : j < tapePadAfter) :
    window.getD (tapePadBefore + bs.length + j) 0 = 0 := by
  rw [h.window_eq]
  exact producerWindow_padAfter hj

/-- The `FLAT_PADDED_BASE=0` (shipped) input-memory relation.  The caller's
frame is `[0, input.size)`, and every in-frame read is the caller's byte.  The
sentinel position `input.size` is compared with the document's length, never
loaded, so the relation says nothing about a byte past the frame. -/
structure ShippedReadFrame (input : ByteArray) (mem : List UInt8) : Prop where
  /-- Reads at `[0, input.size)` are the caller's bytes. -/
  caller : ∀ i : Nat, i < input.size → mem.getD i 0 = input.get! i

/-- In the padded-base arm the window provides the zero at `n`; the walk
compares that position and never loads it. -/
theorem PaddedInputFrame.sentinel_zero {bs window : List UInt8}
    (h : PaddedInputFrame bs window) :
    window.getD (tapePadBefore + bs.length) 0 = 0 := by
  rw [h.window_eq]
  simpa using producerWindow_padAfter (bs := bs) (j := 0) (by decide : 0 < tapePadAfter)

/-- The sentinel position the shipped walk compares, and never loads, is outside
the caller's frame. -/
theorem shippedSentinel_outside (input : ByteArray) :
    input.size ∉ List.range input.size := by
  simp

/-- The walk's base, selected by `FLAT_PADDED_BASE`: `padded` is the `1` arm,
`shipped` the `0` arm the recipes compile. -/
inductive WalkBase
  | padded
  | shipped

/-- The read relation of each build arm.  The `padded` branch reads
`producerWindow bs`, which provides the window's zero at `n`; the `shipped`
branch reads the caller's `[0, n)`.  Both compare the sentinel position `n`
without loading it, so the shipped relation is the caller's bytes. -/
inductive BuildReads : WalkBase → List UInt8 → List UInt8 → Prop
  | padded (bs : List UInt8) : BuildReads .padded bs (producerWindow bs)
  | shipped (bs mem : List UInt8)
      (hcaller : ∀ i : Nat, i < bs.length → mem.getD i 0 = bs.getD i 0) :
      BuildReads .shipped bs mem

/-- The shipped arm's relation is its caller-byte equality; the sentinel position
is compared, not read. -/
theorem BuildReads.shipped_caller {bs mem : List UInt8}
    (h : BuildReads .shipped bs mem) :
    ∀ i : Nat, i < bs.length → mem.getD i 0 = bs.getD i 0 := by
  cases h
  assumption

/-- The producer's one input bound, `nativeInputBound` in `ParseNative.lean` and
`TAPE_INPUT_BOUND` in `kernel/json/tape_native.h`, is below the record's
thirty-bit offset field. -/
theorem nativeInputBound_lt_field : nativeInputBound < 2 ^ 30 := by decide

/-! ### The packed object's header -/

/-- **The packed object.**  One adapter result, at the observation
`decodeNativeOut` makes: the object's extent is the header plus one word per
record on every outcome, and its header carries the outcome word.  The relation
is the C adapter's write of `[0..8)` (`status | reason << 8 | found << 16 |
lit << 24`), `[8..16)` (`offset`) and `lean_sarray_set_size(out, 16 + 8*count)`.

This is a specification, not a construction: `PackedResult` is what
`NativeRunRefines` asserts of the object `leanllvm_json_tape_native` returns. -/
structure PackedResult (out : ByteArray) (r : PRefusal) : Prop where
  /-- The object is the header and the records, on every outcome. -/
  extent : out.size = tapeHeaderBytes + tapeRecordBytes * r.count
  /-- The header's status byte. -/
  status_eq : statusOf out = r.status
  /-- The header's reason byte. -/
  reason_eq : reasonOf out = r.reason
  /-- The header's offending-byte byte. -/
  found_eq : foundOf out = UInt8.ofNat r.found
  /-- The header's literal byte. -/
  lit_eq : litOf out = r.lit
  /-- The header's offset word. -/
  offset_eq : offsetOf out = r.offset.toUInt64

theorem recordOffset_eq (i : Nat) :
    recordOffset i = tapeHeaderBytes + tapeRecordBytes * i := by
  unfold recordOffset tapeHeaderBytes tapeRecordBytes
  omega

/-! ### The decode, unfolded -/

/-- **A success reads no reference.**  Status zero returns the packed tape
straight from the header; the reference parser is not consulted. -/
theorem decodeNativeOut_ok (l : Limits) (input out : ByteArray) (r : PRefusal)
    (h : PackedResult out r) (hstatus : r.status = 0) :
    decodeNativeOut l input out =
      .ok { input := input, buffer := out, count := (out.size - 16) / 8 } := by
  rw [decodeNativeOut_unfold, h.status_eq, hstatus]
  rfl

/-- **A refusal replays the reference.**  A non-zero status consults
`parseBytes` on the same bytes: a reference refusal is returned verbatim, and
only a reference acceptance falls back to the producer's own word. -/
theorem decodeNativeOut_refused (l : Limits) (input out : ByteArray) (r : PRefusal)
    (h : PackedResult out r) (hstatus : r.status ≠ 0) :
    decodeNativeOut l input out =
      (match parseBytes l input with
       | .error e => .error e
       | .ok _ =>
           .error (producerRefusal r.status r.reason (offsetOf out)
             (foundOf out) (litOf out))) := by
  rw [decodeNativeOut_unfold, h.status_eq, h.reason_eq, h.offset_eq, h.lit_eq]
  split
  · rename_i hzero
    exact absurd hzero hstatus
  · rfl

/-- **The replay preserves the reference's refusal.**  This is
`decodeNativeOut_unfold`'s refusal branch at its `.error` case. -/
theorem decodeNativeOut_replays_reference (l : Limits) (input out : ByteArray)
    (e : ParseError) (hstatus : statusOf out ≠ 0)
    (href : parseBytes l input = .error e) :
    decodeNativeOut l input out = .error e := by
  rw [decodeNativeOut_unfold]
  split
  · rename_i hzero
    exact absurd hzero hstatus
  · rw [href]

/-- **The replay cannot hide a false refusal.**  This is
`decodeNativeOut_unfold`'s refusal branch at its `.ok` case: if the producer's
status is a refusal and the reference accepts, the entry returns the producer's
own reason word.  That is an error the reference does not have, so the replay
has not dressed the disagreement as a reference refusal; the disagreement
remains visible in the result. -/
theorem decodeNativeOut_hides_no_false_refusal (l : Limits) (input out : ByteArray)
    (t : Tape) (hstatus : statusOf out ≠ 0)
    (hok : parseBytes l input = .ok t) :
    decodeNativeOut l input out =
      .error (producerRefusal (statusOf out) (reasonOf out) (offsetOf out)
        (foundOf out) (litOf out)) := by
  rw [decodeNativeOut_unfold]
  split
  · rename_i hzero
    exact absurd hzero hstatus
  · rw [hok]

/-- **The producer and the reference agree on whether to refuse.**  Under this
hypothesis the entry's status zero is exactly the reference's acceptance, and
the replay is transparent: the entry's refusal is the reference's error, and the
converse.  This is the property `ProducerSound.decides` supplies at the model
level. -/
def RefusalAgreement (l : Limits) (input out : ByteArray) : Prop :=
  (statusOf out = 0 ↔ ∃ t : Tape, parseBytes l input = .ok t)

/-- Under agreement, the entry's error is the reference's error. -/
theorem decodeNativeOut_outcome_iff (l : Limits) (input out : ByteArray)
    (hagree : RefusalAgreement l input out) (e : ParseError) :
    decodeNativeOut l input out = .error e ↔ parseBytes l input = .error e := by
  constructor
  · intro hdec
    rw [decodeNativeOut_unfold] at hdec
    split at hdec
    · cases hdec
    · rename_i hnonzero
      cases href : parseBytes l input with
      | ok t =>
          rw [href] at hdec
          exfalso
          exact absurd ⟨t, href⟩ (fun hok => hnonzero (hagree.2 hok))
      | error e' =>
          rw [href] at hdec
          cases hdec
          rfl
  · intro href
    have hnonzero : statusOf out ≠ 0 := by
      intro hzero
      obtain ⟨t, hok⟩ := hagree.1 hzero
      rw [href] at hok
      cases hok
    rw [decodeNativeOut_unfold]
    split
    · rename_i hzero
      exact absurd hzero hnonzero
    · rw [href]

/-! ### The extent arithmetic -/

/-- The allocation's extents are the decode's count: the object's size is the
header plus the count the success branch reads. -/
theorem extent_of_packed_ok (h : PackedResult out r) (_hstatus : r.status = 0) :
    out.size = 16 + 8 * ((out.size - 16) / 8) := by
  rw [h.extent]
  simp only [tapeHeaderBytes, tapeRecordBytes]
  rw [Nat.add_sub_cancel_left]
  rw [Nat.mul_div_cancel_left]
  decide

/-! ### The runtime and allocation relation -/

/-- The adapter's modelled range: an input over `max_input` is refused by the
header-only pre-check, and an input within `max_tokens` is the flat producer's.
The remaining band is `tape_flat.c`'s delegate up to `TAPE_INPUT_BOUND`, which
this model does not cover; above the bound the adapter's pre-check refuses,
which the model does cover. -/
def FastPath (l : Limits) (input : ByteArray) : Prop :=
  l.maxInput < input.size ∨ input.size ≤ l.maxTokens

/-- At the default limits the modelled range is every input: `maxInput` and
`maxTokens` are both 1 MiB, and the pre-check catches the rest. -/
theorem fastPath_default (input : ByteArray) : FastPath Limits.default input := by
  unfold FastPath
  show 1048576 < input.size ∨ input.size ≤ 1048576
  by_cases h : input.size ≤ 1048576
  · exact Or.inr h
  · exact Or.inl (by omega)

/-- **The entry's runtime and allocation statement.**  The object
`leanllvm_json_tape_native` returns for `input` is the adapter's fresh
allocation, its header is `PackedResult` for the producer model's outcome, and
on an acceptance its tail is the model's records.  The adapter is
`kernel/json/tape_abi.c`: the fast path allocates
`lean_alloc_sarray(1, 16, 16 + 8*cap)`, and the `inputTooLong` pre-check
allocates the header-only `lean_alloc_sarray(1, 16, 16)`; both write the header
and `lean_sarray_set_size(out, 16 + 8*count)`, then `lean_dec(input)`.
`ByteArray` has no pointer identity, so the freshness of the allocation (the
output is not the input, and the input is not reachable from it) is the C
discipline named here; the observable half is the extent and the words.

This is the runtime assumption of the entry, not a theorem: no Lean term is the
C translation unit.  The relation is the adapter's fast path (or the
header-only pre-check); the delegate branch is outside it.  `fast_path` carries
that range as a field: `l.maxInput < input.size ∨ input.size ≤ l.maxTokens`.
At `Limits.default` `maxInput = maxTokens`, so the field holds for every input
(`fastPath_default`); a caller with `max_tokens < n ≤ max_input` takes the
committed producer's delegate in `kernel/json/tape_flat.c` up to
`TAPE_INPUT_BOUND`, above which the pre-check refuses — so the field is
conservative there, and the relation's content is false only in the delegate band.

The relation is asserted for the read frame that matches the producer model: the
`FLAT_PADDED_BASE=1` arm, which provides the window's zero at `n`, and the
`FLAT_PADDED_BASE=0` arm.  In both, the six end-of-input states compare the
sentinel position with the document's length and never load it.  Both arms
drive the same model, so the relation needs no byte past the caller's frame on
either. -/
structure NativeRunRefines (l : Limits) : Prop where
  /-- Every outcome has the adapter's header and extent. -/
  header : ∀ input : ByteArray,
    PackedResult
      (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64)
      (producerHead (producer l input.data.toList))
  /-- An acceptance's tail is one word per producer record. -/
  records : ∀ (input : ByteArray) (ws : List UInt64),
    producer l input.data.toList = .ok ws →
      ∀ (i : Nat) (hi : i < ws.length),
        readWord
          (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
            l.maxTokens.toUInt64)
          (recordOffset i) = ws[i]'hi
  /-- The relation is the pre-check or the flat fast path; the delegate branch is
  outside it. -/
  fast_path : ∀ input : ByteArray, FastPath l input

/-- **The allocation that owns the result buffer.**  The fast path's
`lean_alloc_sarray(1, 16, 16 + 8*cap)` and the pre-check's header-only
`lean_alloc_sarray(1, 16, 16)`, with their
`lean_sarray_set_size(out, 16 + 8*count)`, give the object its extent: the
header plus one word per record (`count = 0` on the pre-check).  This is the
ownership statement at the level the model can observe; the C discipline (the
input is `lean_dec`'d, the returned object is the fresh allocation) is
`NativeRunRefines`'s subject. -/
theorem nativeRun_allocation (h : NativeRunRefines l) (input : ByteArray) :
    (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64).size =
      16 + 8 * (producerHead (producer l input.data.toList)).count := by
  simpa [tapeHeaderBytes, tapeRecordBytes] using (h.header input).extent

/-- **The returned status.**  The header's low byte is the producer model's
outcome status, on every path. -/
theorem nativeRun_status (h : NativeRunRefines l) (input : ByteArray) :
    statusOf (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64) =
      (producerHead (producer l input.data.toList)).status :=
  (h.header input).status_eq

/-- **The packed buffer's token view.**  From the adapter's header and records,
the result is `NativeWords`: the count, the extent `16 + 8 * count` and the
record at every counted offset.  This is the inhabitant of the buffer-shape
premise `producer_native_refinement` consumes; the extent is read from the
header's allocation, not assumed independently. -/
theorem nativeWords_of_run (h : NativeRunRefines l) (input : ByteArray)
    (ws : List UInt64) (hp : producer l input.data.toList = .ok ws) :
    NativeWords
      ⟨input,
        nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
          l.maxTokens.toUInt64,
        ws.length⟩
      ws := by
  let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
    l.maxTokens.toUInt64
  have hhead := h.header input
  rw [hp] at hhead
  refine ⟨rfl, ?_, ?_⟩
  · show out.size = 16 + 8 * ws.length
    simpa [out, producerHead, tapeHeaderBytes, tapeRecordBytes] using hhead.extent
  · intro i hi
    show readWord out (recordOffset i) = ws[i]'hi
    exact h.records input ws hp i hi

/-- **The decoded tape's extent.**  A successful `parseBytesNativeTape` returns
a tape whose buffer is exactly the header and its records.  The equation is the
adapter's `lean_sarray_set_size`, transported through the header decode; it is
the `NativeWords.extent` premise, now derived from the allocation. -/
theorem parseBytesNativeTape_extent (h : NativeRunRefines l) (input : ByteArray)
    (nt : NativeTape) (hok : parseBytesNativeTape l input = .ok nt) :
    nt.buffer.size = 16 + 8 * nt.count := by
  let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
    l.maxTokens.toUInt64
  have hhead := h.header input
  cases hp : producer l input.data.toList with
  | ok ws =>
      rw [hp] at hhead
      have hdec := decodeNativeOut_ok (l := l) (input := input) (out := out) (r := producerHead (.ok ws)) hhead rfl
      rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
        hdec] at hok
      cases hok
      exact extent_of_packed_ok hhead rfl
  | refused r =>
      rw [hp] at hhead
      by_cases hz : r.status = 0
      · have hdec := decodeNativeOut_ok (l := l) (input := input) (out := out) (r := r) hhead hz
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          hdec] at hok
        cases hok
        exact extent_of_packed_ok hhead hz
      · have hdec := decodeNativeOut_refused (l := l) (input := input) (out := out) (r := r) hhead hz
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          hdec] at hok
        cases hparse : parseBytes l input <;> rw [hparse] at hok <;> cases hok

/-! ### The producer's agreement with the reference -/

/-- The staging gate refuses only documents the reference refuses. -/
def StageRefusesLikeReference (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (r : PRefusal), stage l bs = .error r →
    ∃ e : ParseError, parseBytes l (ByteString.literal bs) = .error e

/-- **The producer's agreement, at the model's outcome.**  A success is the
reference's success with the same tokens; a refusal is the reference's refusal;
and the model's refusals carry non-zero status. -/
structure ProducerSound (l : Limits) : Prop where
  /-- A model refusal's status is non-zero. -/
  refused_status : ∀ (bs : List UInt8) (r : PRefusal),
    producer l bs = .refused r → r.status ≠ 0
  /-- The producer accepts exactly the reference's documents. -/
  decides : ∀ bs : List UInt8,
    (∃ ws : List UInt64, producer l bs = .ok ws) ↔
      (∃ t : Tape, parseBytes l (ByteString.literal bs) = .ok t)
  /-- A producer success's records are the reference's tokens. -/
  tokens : ∀ (bs : List UInt8) (ws : List UInt64), producer l bs = .ok ws →
    StagedTokensRefine l bs ws

/-- **The model agreement from its three links.**  The staging gate's
refusals, the walk's decision and the staged records are the premises; nothing
else is assumed about the reference. -/
theorem producerSound_of_parts (l : Limits)
    (hstage : StageRefusesLikeReference l)
    (hwalk : WalkDecidesLikeReference l)
    (halign : StagedTokensAgree l)
    (hstatus : ModelRefusalStatus l) : ProducerSound l := by
  refine ⟨hstatus, ?_, ?_⟩
  · intro bs
    constructor
    · rintro ⟨ws, hp⟩
      unfold producer at hp
      cases hst : stage l bs with
      | error r =>
          rw [hst] at hp
          cases hp
      | ok st =>
          rw [hst] at hp
          exact (hwalk bs st hst).1 ⟨ws, hp⟩
    · rintro ⟨t, href⟩
      unfold producer
      cases hst : stage l bs with
      | error r =>
          obtain ⟨e, he⟩ := hstage bs r hst
          rw [href] at he
          cases he
      | ok st =>
          simpa only [hst] using (hwalk bs st hst).2 ⟨t, href⟩
  · intro bs ws hp
    exact halign bs ws hp

/-! ### The entry-level contract, inhabited -/

/-- The entry-level contract at a limit tuple: every byte array's native outcome
is the reference's.  `NativeParserCorrect` is this at `Limits.default`.  The
inhabitant below is conditional on `NativeRunRefines`, hence on either read
frame; the shipped `0` arm's sentinel position is guarded. -/
def NativeParserCorrectAt (l : Limits) : Prop :=
  ∀ input : ByteArray,
    match parseBytesNativeTape l input, parseBytes l input with
    | .ok nt, .ok t => NativeSuccessAgrees input nt t
    | .error e, .error r => e = r
    | _, _ => False

/-- The defined contract is the stated one at the default limits. -/
theorem nativeParserCorrect_eq :
    NativeParserCorrect = NativeParserCorrectAt Limits.default := rfl

/-- **The contract, from the allocation relation and the producer's agreement.**
The success arm reads the packed buffer through `NativeWords`; the refusal arm
is the replay, which is the reference's under `ProducerSound.decides`.  No
`NativeParserCorrect` hypothesis remains. -/
theorem nativeParserCorrectAt_of_sound (l : Limits) (hrun : NativeRunRefines l)
    (hs : ProducerSound l) : NativeParserCorrectAt l := by
  intro input
  let bs := input.data.toList
  have hlit : ByteString.literal bs = input := ByteString.literal_data_toList input
  cases hp : producer l input.data.toList with
  | ok ws =>
      have hhead := hrun.header input
      rw [hp] at hhead
      let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64
      have hcnt : (out.size - 16) / 8 = ws.length := by
        rw [show out.size = 16 + 8 * ws.length by
          simpa [out, producerHead, tapeHeaderBytes, tapeRecordBytes] using hhead.extent,
          Nat.add_sub_cancel_left]
        rw [Nat.mul_div_cancel_left]
        decide
      have hdec : parseBytesNativeTape l input =
          .ok { input := input, buffer := out, count := ws.length } := by
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          decodeNativeOut_ok (l := l) (input := input) (out := out) (r := producerHead (.ok ws)) hhead rfl, hcnt]
      obtain ⟨t, href⟩ := (hs.decides bs).1 ⟨ws, by simpa [bs] using hp⟩
      have href' : parseBytes l input = .ok t := by
        rw [← hlit]
        exact href
      rw [hdec, href']
      have hw : NativeWords
          ({ input := input, buffer := out, count := ws.length } : NativeTape) ws :=
        nativeWords_of_run hrun input ws (by simpa [bs] using hp)
      have htok := hw.tokens_eq
      have htoks : t.tokens = ws.map recordToken :=
        (hs.tokens bs ws (by simpa [bs] using hp)) t href
      have htin : t.input = input := by
        have hsnd := (parseRef_sound l (ByteString.literal bs)).1 t href
        rw [hlit] at hsnd
        exact hsnd.1
      refine ⟨rfl, ?_, ?_⟩
      · show out.size = 16 + 8 * ws.length
        simpa [out, producerHead, tapeHeaderBytes, tapeRecordBytes] using hhead.extent
      · cases t with
        | mk tin ttok =>
            simp only [observedTape]
            have htoks' : ttok = ws.map recordToken := htoks
            have htin' : tin = input := htin
            simp only [htok, htoks', htin']
  | refused r =>
      have hhead := hrun.header input
      rw [hp] at hhead
      let out := nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
        l.maxTokens.toUInt64
      have hstatus : statusOf out ≠ 0 := by
        rw [hhead.status_eq]
        exact hs.refused_status bs r (by simpa [bs] using hp)
      have hstatusr : r.status ≠ 0 := by
        intro hzero
        exact hstatus (by rw [hhead.status_eq]; simpa [producerHead] using hzero)
      have hno : ¬ ∃ t : Tape, parseBytes l (ByteString.literal bs) = .ok t := by
        rintro ⟨t, hok⟩
        obtain ⟨ws, hp'⟩ := (hs.decides bs).2 ⟨t, hok⟩
        rw [show producer l bs = .refused r from by simpa [bs] using hp] at hp'
        cases hp'
      obtain ⟨e, he⟩ : ∃ e : ParseError, parseBytes l (ByteString.literal bs) = .error e := by
        cases h : parseBytes l (ByteString.literal bs) with
        | ok t => exact absurd ⟨t, h⟩ hno
        | error e => exact ⟨e, rfl⟩
      have he' : parseBytes l input = .error e := by
        rw [← hlit]
        exact he
      have hdec : parseBytesNativeTape l input = .error e := by
        rw [show parseBytesNativeTape l input = decodeNativeOut l input out from rfl,
          decodeNativeOut_refused (l := l) (input := input) (out := out) (r := r) hhead hstatusr, he']
      rw [hdec, he']

/-- The same, with the producer's agreement in its decomposed premises. -/
theorem nativeParserCorrect_of_parts (hrun : NativeRunRefines Limits.default)
    (hstage : StageRefusesLikeReference Limits.default)
    (hwalk : WalkDecidesLikeReference Limits.default)
    (halign : StagedTokensAgree Limits.default)
    (hstatus : ModelRefusalStatus Limits.default) : NativeParserCorrect := by
  rw [nativeParserCorrect_eq]
  exact nativeParserCorrectAt_of_sound Limits.default hrun
    (producerSound_of_parts Limits.default hstage hwalk halign hstatus)


/-! ### The grammar's UTF-8 span invariant

A document the reference grammar derives consumes complete UTF-8 characters:
every production is either an ASCII literal or scan, or a string whose
characters are `Utf8Char`s, and the container productions concatenate those
spans through their whitespace.  The private family below proves the span
`Utf8Spans (bs.drop i) (bs.drop j)` for each reference production by the
grammar's own mutual recursor, and `validDocument_utf8Chars` chains the leading
`ws`, the value and the trailing `ws` of `TextAt`. -/

private theorem drop_empty_of_le {b : Bytes} {n : Nat} (h : b.length ≤ n) : b.drop n = empty := by
  have h' : b.toList.length ≤ n := by
    simpa [ByteString.toList_length, ByteString.length_eq_size] using h
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, List.drop_eq_nil_of_le h', ByteString.toList_empty]

private theorem empty_drop (n : Nat) : (empty : Bytes).drop n = empty := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_empty, List.drop_nil]

private theorem spans_cons_ascii (a : UInt8) (ha : a.toNat < 0x80) {rest : Bytes} {t : Bytes}
    (hr : Utf8Spans rest t) : Utf8Spans (a +: rest) t :=
  Utf8Spans.char (Utf8Char.one ((UInt8.lt_iff_toNat_lt).mpr (by simpa using ha))) hr

private theorem utf8Spans_drop_of_ascii (b : Bytes) (n : Nat)
    (h : ∀ k, k < n → ∀ c, b[k]? = some c → c.toNat < 0x80) :
    Utf8Spans b (b.drop n) := by
  induction n generalizing b with
  | zero => rw [ByteString.drop_zero]; exact Utf8Spans.nil b
  | succ n ih =>
      rcases ByteString.eq_empty_or_cons b with hb | ⟨c, b', hb⟩
      · subst hb
        rw [empty_drop]
        exact Utf8Spans.nil _
      · subst hb
        have hc : c.toNat < 0x80 := h 0 (by omega) c (ByteString.getElem?_cons_zero c b')
        have hrest : ∀ k, k < n → ∀ d, b'[k]? = some d → d.toNat < 0x80 := by
          intro k hk d hd
          exact h (k + 1) (by omega) d (by rw [ByteString.getElem?_cons_succ]; exact hd)
        rw [ByteString.drop_succ_cons]
        exact spans_cons_ascii c hc (ih b' hrest)

private theorem utf8Chars_append_spans {a b : Bytes} (ha : Utf8Chars a) :
    Utf8Spans (a ++ b) b := by
  have h := LeanLLVM.Refinement.JsonUtf8Steps.utf8Spans_append_right (d := b) ha
  rwa [ByteString.empty_append] at h

private theorem utf8Chars_append {a b : Bytes} (ha : Utf8Chars a) (hb : Utf8Chars b) :
    Utf8Chars (a ++ b) :=
  LeanLLVM.Refinement.JsonUtf8Steps.utf8Spans_trans (utf8Chars_append_spans ha) hb

private theorem utf8Spans_cons_rest :
    ∀ {b t : Bytes}, Utf8Spans b t → ∀ {c : UInt8} {rest : Bytes},
      t = c +: rest → c < 0x80 → Utf8Spans b rest := by
  intro b t h
  induction h with
  | nil t =>
      intro c rest he hc
      subst he
      exact Utf8Spans.char (Utf8Char.one hc) (Utf8Spans.nil rest)
  | char hch hr ih =>
      intro c rest he hc
      exact Utf8Spans.char hch (ih he hc)

private theorem utf8Spans_trans {a r s : Bytes} (h1 : Utf8Spans a r) (h2 : Utf8Spans r s) :
    Utf8Spans a s :=
  LeanLLVM.Refinement.JsonUtf8Steps.utf8Spans_trans h1 h2


private theorem utf8Chars_literal_of_ascii (l : List UInt8)
    (h : ∀ x ∈ l, x.toNat < 0x80) : Utf8Chars (ByteString.literal l) := by
  induction l with
  | nil => exact Utf8Spans.nil _
  | cons b bs ih =>
      rw [ByteString.literal_cons]
      exact spans_cons_ascii b (h b (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-! ### Number lexemes are ASCII -/

private theorem isDigitB_toNat_lt {b : UInt8} (h : IsDigitB b = true) : b.toNat < 0x80 := by
  simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [UInt8.le_iff_toNat_le] at h1 h2
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [h30] at h1
  rw [h39] at h2
  omega

private theorem hexVal_toNat_lt {b : UInt8} {v : Nat} (h : HexVal b = some v) :
    b.toNat < 0x80 := by
  unfold HexVal at h
  split at h
  · rename_i hd
    exact isDigitB_toNat_lt hd
  · split at h
    · rename_i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨h1, h2⟩ := hx
      rw [UInt8.le_iff_toNat_le] at h1 h2
      have h41 : (0x41 : UInt8).toNat = 65 := by decide
      have h46 : (0x46 : UInt8).toNat = 70 := by decide
      rw [h41] at h1; rw [h46] at h2
      omega
    · split at h
      · rename_i hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨h1, h2⟩ := hx
        rw [UInt8.le_iff_toNat_le] at h1 h2
        have h61 : (0x61 : UInt8).toNat = 97 := by decide
        have h66 : (0x66 : UInt8).toNat = 102 := by decide
        rw [h61] at h1; rw [h66] at h2
        omega
      · cases h

private theorem hex4_toNat_lt {a b c d : UInt8} {v : Nat} (h : Hex4 a b c d = some v) :
    a.toNat < 0x80 ∧ b.toNat < 0x80 ∧ c.toNat < 0x80 ∧ d.toNat < 0x80 := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w ha hb hc hd
    exact ⟨hexVal_toNat_lt ha, hexVal_toNat_lt hb, hexVal_toNat_lt hc, hexVal_toNat_lt hd⟩
  · cases h

private theorem digits_utf8 {ds : Bytes} (h : Digits ds) : Utf8Chars ds := by
  induction h with
  | one hb =>
      exact spans_cons_ascii _ (isDigitB_toNat_lt hb) (Utf8Spans.nil empty)
  | more hb _ ih =>
      exact spans_cons_ascii _ (isDigitB_toNat_lt hb) ih

private theorem digits0_utf8 {ds : Bytes} (h : Digits0 ds) : Utf8Chars ds := by
  induction h with
  | nil => exact Utf8Spans.nil empty
  | more hb _ ih => exact spans_cons_ascii _ (isDigitB_toNat_lt hb) ih

private theorem intPart_lead_utf8 {b : UInt8} {bs : Bytes}
    (h1 : 0x31 ≤ b) (h2 : b ≤ 0x39) (hr : Digits0 bs) :
    Utf8Chars (b +: bs) := by
  refine spans_cons_ascii _ ?_ (digits0_utf8 hr)
  have h1' : (0x31 : UInt8).toNat ≤ b.toNat := (UInt8.le_iff_toNat_le).mp h1
  have h2' : b.toNat ≤ (0x39 : UInt8).toNat := (UInt8.le_iff_toNat_le).mp h2
  have h31 : (0x31 : UInt8).toNat = 49 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  rw [h31] at h1'
  rw [h39] at h2'
  omega

private theorem intPart_utf8 {ip : Bytes} (h : IntPart ip) : Utf8Chars ip := by
  cases h with
  | zero => exact spans_cons_ascii 0x30 (by decide) (Utf8Spans.nil empty)
  | lead h1 h2 hr => exact intPart_lead_utf8 h1 h2 hr

private theorem expPart_utf8 {es : Bytes} (h : ExpPart es) : Utf8Chars es := by
  cases h with
  | mk he hs hd =>
      have hds := digits_utf8 hd
      rcases he with rfl | rfl
      · rcases hs with rfl | rfl | rfl
        · rw [ByteString.empty_append]
          exact spans_cons_ascii 0x65 (by decide) hds
        · have hs' : Utf8Chars (0x2B +: empty) :=
            spans_cons_ascii 0x2B (by decide) (Utf8Spans.nil empty)
          exact spans_cons_ascii 0x65 (by decide) (utf8Chars_append hs' hds)
        · have hs' : Utf8Chars (0x2D +: empty) :=
            spans_cons_ascii 0x2D (by decide) (Utf8Spans.nil empty)
          exact spans_cons_ascii 0x65 (by decide) (utf8Chars_append hs' hds)
      · rcases hs with rfl | rfl | rfl
        · rw [ByteString.empty_append]
          exact spans_cons_ascii 0x45 (by decide) hds
        · have hs' : Utf8Chars (0x2B +: empty) :=
            spans_cons_ascii 0x2B (by decide) (Utf8Spans.nil empty)
          exact spans_cons_ascii 0x45 (by decide) (utf8Chars_append hs' hds)
        · have hs' : Utf8Chars (0x2D +: empty) :=
            spans_cons_ascii 0x2D (by decide) (Utf8Spans.nil empty)
          exact spans_cons_ascii 0x45 (by decide) (utf8Chars_append hs' hds)

private theorem numBody_frac_utf8 {ip fs : Bytes} (hi : IntPart ip) (hf : Digits fs) :
    Utf8Chars (ip ++ (0x2E +: fs)) := by
  have hdot : Utf8Chars (0x2E +: empty) :=
    spans_cons_ascii 0x2E (by decide) (Utf8Spans.nil empty)
  have hfs : Utf8Chars (0x2E +: fs) := by
    have h := utf8Chars_append (a := 0x2E +: empty) (b := fs) hdot (digits_utf8 hf)
    rwa [ByteString.cons_append, ByteString.empty_append] at h
  exact utf8Chars_append (a := ip) (b := 0x2E +: fs) (intPart_utf8 hi) hfs

private theorem numBody_exp_utf8 {ip es : Bytes} (hi : IntPart ip) (he : ExpPart es) :
    Utf8Chars (ip ++ es) :=
  utf8Chars_append (a := ip) (b := es) (intPart_utf8 hi) (expPart_utf8 he)

private theorem numBody_fracExp_utf8 {ip fs es : Bytes} (hi : IntPart ip)
    (hf : Digits fs) (he : ExpPart es) :
    Utf8Chars (ip ++ (0x2E +: fs) ++ es) := by
  have hdot : Utf8Chars (0x2E +: empty) :=
    spans_cons_ascii 0x2E (by decide) (Utf8Spans.nil empty)
  have hfs : Utf8Chars (0x2E +: fs) := by
    have h := utf8Chars_append (a := 0x2E +: empty) (b := fs) hdot (digits_utf8 hf)
    rwa [ByteString.cons_append, ByteString.empty_append] at h
  have hip : Utf8Chars (ip ++ (0x2E +: fs)) :=
    utf8Chars_append (a := ip) (b := 0x2E +: fs) (intPart_utf8 hi) hfs
  exact utf8Chars_append (a := ip ++ (0x2E +: fs)) (b := es) hip (expPart_utf8 he)

private theorem numBody_utf8 {b : Bytes} (h : NumBody b) : Utf8Chars b := by
  cases h with
  | plain hi => exact intPart_utf8 hi
  | frac hi hf => exact numBody_frac_utf8 hi hf
  | exp hi he => exact numBody_exp_utf8 hi he
  | fracExp hi hf he => exact numBody_fracExp_utf8 hi hf he

private theorem rfcNumber_utf8 {b : Bytes} (h : RfcNumber b) : Utf8Chars b := by
  cases h with
  | pos hn => exact numBody_utf8 hn
  | neg hn => exact spans_cons_ascii 0x2D (by decide) (numBody_utf8 hn)

private theorem numberAt_spans {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    Utf8Spans (bs.drop i) (bs.drop j) := by
  obtain ⟨hij, hnum⟩ := h
  have hchars : Utf8Chars ((bs.drop i).take (j - i)) := rfcNumber_utf8 hnum
  have hsplit := ByteString.take_append_drop (bs.drop i) (j - i)
  have hdrop : (bs.drop i).drop (j - i) = bs.drop j := by
    rw [ByteString.drop_drop]
    congr 1
    omega
  rw [← hsplit, hdrop]
  exact utf8Chars_append_spans hchars

/-! ### Whitespace spans -/

private theorem isSpaceB_toNat_lt {b : UInt8} (h : IsSpaceB b = true) : b.toNat < 0x80 := by
  simp only [IsSpaceB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

private theorem spaceAt_spans {bs : Bytes} {i j : Nat} (h : SpaceAt bs i j) :
    Utf8Spans (bs.drop i) (bs.drop j) := by
  obtain ⟨hij, hall⟩ := h
  have hdrop : (bs.drop i).drop (j - i) = bs.drop j := by
    rw [ByteString.drop_drop]
    congr 1
    omega
  rw [← hdrop]
  apply utf8Spans_drop_of_ascii
  intro k hk c hc
  rw [ByteString.getElem?_drop] at hc
  exact isSpaceB_toNat_lt (hall (i + k) c (by omega) (by omega) hc)

/-! ### String spans -/

private theorem escVal_toNat_lt {e : UInt8} {c : Nat} (h : EscVal e = some c) :
    e.toNat < 0x80 := by
  unfold EscVal at h
  split at h <;> (try cases h) <;> decide

private theorem strChar_spans {m : Strictness} {b : Bytes} {c : Nat} {rest : Bytes}
    (h : StrChar m b c rest) : Utf8Spans b rest := by
  cases h with
  | unescaped hu _ _ _ _ => exact Utf8Spans.char hu (Utf8Spans.nil rest)
  | short he =>
      refine spans_cons_ascii 0x5C (by decide) ?_
      exact spans_cons_ascii _ (escVal_toNat_lt he) (Utf8Spans.nil rest)
  | escU hx _ _ =>
      obtain ⟨h0, h1, h2, h3⟩ := hex4_toNat_lt hx
      refine spans_cons_ascii 0x5C (by decide) ?_
      refine spans_cons_ascii 0x75 (by decide) ?_
      refine spans_cons_ascii _ h0 ?_
      refine spans_cons_ascii _ h1 ?_
      refine spans_cons_ascii _ h2 ?_
      exact spans_cons_ascii _ h3 (Utf8Spans.nil rest)
  | escPair hhi hlo _ _ _ _ =>
      obtain ⟨h0, h1, h2, h3⟩ := hex4_toNat_lt hhi
      obtain ⟨l0, l1, l2, l3⟩ := hex4_toNat_lt hlo
      refine spans_cons_ascii 0x5C (by decide) ?_
      refine spans_cons_ascii 0x75 (by decide) ?_
      refine spans_cons_ascii _ h0 ?_
      refine spans_cons_ascii _ h1 ?_
      refine spans_cons_ascii _ h2 ?_
      refine spans_cons_ascii _ h3 ?_
      refine spans_cons_ascii 0x5C (by decide) ?_
      refine spans_cons_ascii 0x75 (by decide) ?_
      refine spans_cons_ascii _ l0 ?_
      refine spans_cons_ascii _ l1 ?_
      refine spans_cons_ascii _ l2 ?_
      exact spans_cons_ascii _ l3 (Utf8Spans.nil rest)
  | escLone _ hx _ =>
      obtain ⟨h0, h1, h2, h3⟩ := hex4_toNat_lt hx
      refine spans_cons_ascii 0x5C (by decide) ?_
      refine spans_cons_ascii 0x75 (by decide) ?_
      refine spans_cons_ascii _ h0 ?_
      refine spans_cons_ascii _ h1 ?_
      refine spans_cons_ascii _ h2 ?_
      exact spans_cons_ascii _ h3 (Utf8Spans.nil rest)

private theorem strChars_spans {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : Utf8Spans b rest := by
  induction h with
  | nil => exact Utf8Spans.char (Utf8Char.one (by decide)) (Utf8Spans.nil _)
  | cons hc _ ih => exact utf8Spans_trans (strChar_spans hc) ih

private theorem stringAt_spans {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : Utf8Spans (bs.drop i) (bs.drop j) := by
  obtain ⟨hq, rest, hsc, hdrop⟩ := h
  rw [ByteString.drop_eq_getElem_cons hq, hdrop]
  exact Utf8Spans.char (Utf8Char.one (by decide)) (strChars_spans hsc)

/-! ### The grammar span invariant -/

private theorem spans_take_literal {bs : Bytes} {i : Nat} {l : List UInt8}
    (h : HasPrefix bs i (ByteString.literal l))
    (hl : ∀ x ∈ l, x.toNat < 0x80) :
    Utf8Spans (bs.drop i) (bs.drop (i + l.length)) := by
  unfold HasPrefix at h
  rw [ByteString.length_eq_size, ByteString.size_literal] at h
  have hsplit := ByteString.take_append_drop (bs.drop i) l.length
  have hdrop : (bs.drop i).drop l.length = bs.drop (i + l.length) := by
    rw [ByteString.drop_drop]
  rw [← hsplit, h, hdrop]
  exact utf8Chars_append_spans (utf8Chars_literal_of_ascii l hl)

private theorem literal_ascii_4 :
    ∀ x ∈ ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8), x.toNat < 0x80 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private theorem literal_ascii_true :
    ∀ x ∈ ([0x74, 0x72, 0x75, 0x65] : List UInt8), x.toNat < 0x80 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private theorem literal_ascii_false :
    ∀ x ∈ ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8), x.toNat < 0x80 := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem charAt_spans {bs : Bytes} {k : Nat} {c : UInt8}
    (h : bs[k]? = some c) (hc : c.toNat < 0x80) :
    Utf8Spans (bs.drop k) (bs.drop (k + 1)) := by
  rw [ByteString.drop_eq_getElem_cons h]
  exact Utf8Spans.char (Utf8Char.one ((UInt8.lt_iff_toNat_lt).mpr (by simpa using hc)))
    (Utf8Spans.nil _)

private theorem valueAt_spans (m : Strictness) {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt m bs i v j) : Utf8Spans (bs.drop i) (bs.drop j) := by
  refine ValueAt.rec
    (motive_1 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (motive_2 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (motive_3 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (motive_4 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (motive_5 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (motive_6 := fun i _ j _ => Utf8Spans (bs.drop i) (bs.drop j))
    (by intro i hp; exact spans_take_literal hp literal_ascii_4)
    (by intro i hp; exact spans_take_literal hp literal_ascii_true)
    (by intro i hp; exact spans_take_literal hp literal_ascii_false)
    (by intro i j hn; exact numberAt_spans hn)
    (by intro i j cs hs; exact stringAt_spans hs)
    (by
      intro i k vs hl hb hr ih
      have h1 : bs.drop i = 0x5B +: bs.drop (i + 1) :=
        ByteString.drop_eq_getElem_cons hl
      have hspace : Utf8Spans (bs.drop (i + 1)) (bs.drop (skipFrom bs (i + 1))) :=
        spaceAt_spans (LeanLLVM.JSON.skipFrom_space bs (i + 1))
      have hspan : Utf8Spans (bs.drop i) (bs.drop k) := by
        rw [h1]
        exact Utf8Spans.char (Utf8Char.one (by decide))
          (utf8Spans_trans hspace ih)
      have hclose : Utf8Spans (bs.drop k) (bs.drop (k + 1)) :=
        charAt_spans (bs := bs) (k := k) (c := 0x5D) hr (by decide)
      exact utf8Spans_trans hspan hclose)
    (by
      intro i k ms hl hb hr ih
      have h1 : bs.drop i = 0x7B +: bs.drop (i + 1) :=
        ByteString.drop_eq_getElem_cons hl
      have hspace : Utf8Spans (bs.drop (i + 1)) (bs.drop (skipFrom bs (i + 1))) :=
        spaceAt_spans (LeanLLVM.JSON.skipFrom_space bs (i + 1))
      have hspan : Utf8Spans (bs.drop i) (bs.drop k) := by
        rw [h1]
        exact Utf8Spans.char (Utf8Char.one (by decide))
          (utf8Spans_trans hspace ih)
      have hclose : Utf8Spans (bs.drop k) (bs.drop (k + 1)) :=
        charAt_spans (bs := bs) (k := k) (c := 0x7D) hr (by decide)
      exact utf8Spans_trans hspan hclose)
    (by intro i h; exact Utf8Spans.nil _)
    (by intro i k vs he hk ih; exact ih)
    (by
      intro i j k v hv hw ih
      exact utf8Spans_trans ih (spaceAt_spans hw))
    (by
      intro i j1 j2 j3 j4 v vs hv hw1 hc hw2 hr ihv ihr
      exact utf8Spans_trans (utf8Spans_trans (utf8Spans_trans (utf8Spans_trans ihv
        (spaceAt_spans hw1)) (charAt_spans (bs := bs) (k := j2) (c := 0x2C) hc (by decide))) (spaceAt_spans hw2)) ihr)
    (by
      intro i j1 j2 j3 j4 cs v hk hw1 hc hw2 hv ihv
      exact utf8Spans_trans (utf8Spans_trans (utf8Spans_trans
        (stringAt_spans hk) (spaceAt_spans hw1)) (charAt_spans (bs := bs) (k := j2) (c := 0x3A) hc (by decide)))
        (utf8Spans_trans (spaceAt_spans hw2) ihv))
    (by
      intro i j k mem hm hw ih
      exact utf8Spans_trans ih (spaceAt_spans hw))
    (by
      intro i j1 j2 j3 j4 mem ms hm hw1 hc hw2 hr ihm ihr
      exact utf8Spans_trans (utf8Spans_trans (utf8Spans_trans (utf8Spans_trans ihm
        (spaceAt_spans hw1)) (charAt_spans (bs := bs) (k := j2) (c := 0x2C) hc (by decide))) (spaceAt_spans hw2)) ihr)
    (by intro i h; exact Utf8Spans.nil _)
    (by intro i k ms hm hk ih; exact ih)
    h

private theorem validDocument_utf8Chars_aux (bs : Bytes) (v : Value)
    (h : ValidDocument bs v) : Utf8Chars bs := by
  obtain ⟨hrfc, -⟩ := h
  obtain ⟨i, j, hi, hv, hj⟩ := hrfc
  have hlead : Utf8Spans (bs.drop 0) (bs.drop i) := by
    rw [← hi]
    exact spaceAt_spans (LeanLLVM.JSON.skipFrom_space bs 0)
  rw [ByteString.drop_zero] at hlead
  have hval : Utf8Spans (bs.drop i) (bs.drop j) := valueAt_spans .rfc hv
  have htrail : Utf8Spans (bs.drop j) (bs.drop bs.length) := by
    rw [← hj]
    exact spaceAt_spans (LeanLLVM.JSON.skipFrom_space bs j)
  rw [ByteString.drop_length] at htrail
  exact utf8Spans_trans (utf8Spans_trans hlead hval) htrail


/-- **A valid document is a sequence of complete UTF-8 characters.**  The
grammar's productions consume ASCII structure and whitespace, `Utf8Char`s
inside strings, and nothing else, so the whole text is complete characters. -/
theorem validDocument_utf8Chars (bs : Bytes) (v : Value)
    (h : ValidDocument bs v) : Utf8Chars bs :=
  validDocument_utf8Chars_aux bs v h

/-- **A reference acceptance is UTF-8.**  `parseRef_sound` gives an accepted
document a value it derives, and `validDocument_utf8Chars` reads the UTF-8
span off that derivation. -/
theorem parseBytes_ok_utf8Chars (l : Limits) (bs : Bytes) (t : Tape)
    (h : parseBytes l bs = .ok t) : Utf8Chars bs := by
  obtain ⟨-, v, hvalid, -⟩ := (parseRef_sound l bs).1 t h
  exact validDocument_utf8Chars bs v hvalid

/-! ### The gate's UTF-8 verdict is complete

The DFA's accumulator and the tail test are complete for a valid document: the
window's error vector is clear by the valid-prefix characterization, and the
backward tail walk lands on the last character's lead byte.  The private
`TailShape` decomposition is the last character read off the `Utf8Spans`
derivation; `kTailBack_eq_of_drop3` is its backward-walk companion at up to
three continuation bytes. -/

private theorem kUtf8TailNeed_eq_one {c : UInt8} (h : c < 0x80) : kUtf8TailNeed c = 1 := by
  unfold kUtf8TailNeed
  rw [if_pos h]

private theorem and_C0_ne_80_of_lt {c : UInt8} (h : c < 0x80) : c &&& 0xC0 ≠ 0x80 := by
  intro hh
  have hc : c.toNat < 128 := (UInt8.lt_iff_toNat_lt).mp h
  have hh' := congrArg UInt8.toNat hh
  rw [UInt8.toNat_and] at hh'
  have hle : c.toNat &&& (0xC0 : UInt8).toNat ≤ c.toNat := Nat.and_le_left
  have h192 : (0xC0 : UInt8).toNat = 192 := by decide
  have h128 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h192] at hle
  rw [h192] at hh'
  rw [h128] at hh'
  have hlt : c.toNat &&& 192 < 128 := Nat.lt_of_le_of_lt hle hc
  rw [hh'] at hlt
  exact Nat.lt_irrefl 128 hlt

private def TailShape (b : Bytes) : Prop :=
  ∃ (pre : Bytes) (lead : UInt8) (conts : List UInt8),
    b = pre ++ ByteString.literal (lead :: conts) ∧
    conts.length ≤ 3 ∧
    (lead &&& 0xC0 = 0xC0 ∨ lead < 0x80) ∧
    (∀ c ∈ conts, c &&& 0xC0 = 0x80) ∧
    kUtf8TailNeed lead = conts.length + 1

private theorem kTailBack_eq_of_drop3 {bs : List UInt8} {k : Nat} {lead : UInt8}
    {conts : List UInt8}
    (hu : bs.drop k = lead :: conts) (hlen : conts.length ≤ 3)
    (hlead : (lead &&& 0xC0) = 0xC0)
    (hcont : ∀ c, c ∈ conts → (c &&& 0xC0) = 0x80) :
    kTailBack bs bs.length 0 (bs.length - 1) = k := by
  have hk : k ≤ bs.length := by
    have h := List.length_drop (l := bs) (i := k)
    rw [hu] at h
    simp only [List.length_cons] at h
    by_cases hle : k ≤ bs.length
    · exact hle
    · exfalso
      have h0 : bs.length - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      omega
  have hlenbs : bs.length = k + (lead :: conts).length := by
    have h := List.length_drop (l := bs) (i := k)
    rw [hu] at h
    simp only [List.length_cons] at h
    have h' : bs.length = (conts.length + 1) + k :=
      (Nat.sub_eq_iff_eq_add hk).mp h.symm
    simp only [List.length_cons]
    omega
  have hget : ∀ j, bs.getD (k + j) 0 = (lead :: conts).getD j 0 := by
    intro j
    rw [getD_drop, hu]
  have hget0 : bs.getD k 0 = lead := by simpa using hget 0
  have hstop : ¬ (0 < k ∧ (bs.getD k 0 &&& 0xC0) = 0x80 ∧ 0 < 3) := by
    rintro ⟨hk, hc, -⟩
    rw [hget0, hlead] at hc
    exact absurd hc (by decide)
  cases conts with
  | nil =>
      simp only [List.length_cons, List.length_nil] at hlenbs
      rw [hlenbs, show k + 1 - 1 = k from by omega,
        kTailBack_succ_stop bs k 0 k hstop]
  | cons c1 conts =>
      cases conts with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlenbs
          have hc1 : (c1 &&& 0xC0) = 0x80 := hcont c1 (by simp)
          have hc1d : bs.getD (k + 1) 0 = c1 := by simpa using hget 1
          have hstep : 0 < k + 1 ∧ (bs.getD (k + 1) 0 &&& 0xC0) = 0x80 ∧ 0 < 3 := by
            refine ⟨by omega, ?_, by omega⟩
            rw [hc1d, hc1]
          rw [hlenbs, show k + 2 - 1 = k + 1 from by omega,
            kTailBack_succ_cont bs (k + 1) 0 (k + 1) hstep,
            show k + 1 - 1 = k from by omega,
            kTailBack_succ_stop bs k 1 k (by
              rintro ⟨hk, hc, -⟩
              rw [hget0, hlead] at hc
              exact absurd hc (by decide))]
      | cons c2 conts =>
          cases conts with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hlenbs
              have hc1 : (c1 &&& 0xC0) = 0x80 := hcont c1 (by simp)
              have hc2 : (c2 &&& 0xC0) = 0x80 := hcont c2 (by simp)
              have hc2d : bs.getD (k + 2) 0 = c2 := by simpa using hget 2
              have hc1d : bs.getD (k + 1) 0 = c1 := by simpa using hget 1
              have hstep2 : 0 < k + 2 ∧ (bs.getD (k + 2) 0 &&& 0xC0) = 0x80 ∧ 0 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc2d, hc2]
              have hstep1 : 0 < k + 1 ∧ (bs.getD (k + 1) 0 &&& 0xC0) = 0x80 ∧ 1 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc1d, hc1]
              rw [hlenbs, show k + 3 - 1 = k + 2 from by omega,
                kTailBack_succ_cont bs (k + 2) 0 (k + 2) hstep2,
                show k + 2 - 1 = k + 1 from by omega,
                kTailBack_succ_cont bs (k + 1) 1 (k + 1) hstep1,
                show k + 1 - 1 = k from by omega,
                kTailBack_succ_stop bs k 2 k (by
                  rintro ⟨hk, hc, -⟩
                  rw [hget0, hlead] at hc
                  exact absurd hc (by decide))]
          | cons c3 conts =>
              simp only [List.length_cons] at hlen
              have hconts : conts = [] := List.length_eq_zero_iff.mp (by omega)
              subst hconts
              simp only [List.length_cons, List.length_nil] at hlenbs
              have hc1 : (c1 &&& 0xC0) = 0x80 := hcont c1 (by simp)
              have hc2 : (c2 &&& 0xC0) = 0x80 := hcont c2 (by simp)
              have hc3 : (c3 &&& 0xC0) = 0x80 := hcont c3 (by simp)
              have hc3d : bs.getD (k + 3) 0 = c3 := by simpa using hget 3
              have hc2d : bs.getD (k + 2) 0 = c2 := by simpa using hget 2
              have hc1d : bs.getD (k + 1) 0 = c1 := by simpa using hget 1
              have hstep3 : 0 < k + 3 ∧ (bs.getD (k + 3) 0 &&& 0xC0) = 0x80 ∧ 0 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc3d, hc3]
              have hstep2 : 0 < k + 2 ∧ (bs.getD (k + 2) 0 &&& 0xC0) = 0x80 ∧ 1 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc2d, hc2]
              have hstep1 : 0 < k + 1 ∧ (bs.getD (k + 1) 0 &&& 0xC0) = 0x80 ∧ 2 < 3 := by
                refine ⟨by omega, ?_, by omega⟩
                rw [hc1d, hc1]
              rw [hlenbs, show k + 4 - 1 = k + 3 from by omega,
                kTailBack_succ_cont bs (k + 3) 0 (k + 3) hstep3,
                show k + 3 - 1 = k + 2 from by omega,
                kTailBack_succ_cont bs (k + 2) 1 (k + 2) hstep2,
                show k + 2 - 1 = k + 1 from by omega,
                kTailBack_succ_cont bs (k + 1) 2 (k + 1) hstep1,
                show k + 1 - 1 = k from by omega,
                kTailBack_succ_stop bs k 3 k (by rintro ⟨-, -, h⟩; omega)]

private theorem utf8Char_prefix {b : Bytes} {c : Nat} {rest : Bytes}
    (h : Utf8Char b c rest) : ∃ cf : Bytes, b = cf ++ rest := by
  cases h with
  | one _ => exact ⟨cons _ empty, by rw [ByteString.cons_append, ByteString.empty_append]⟩
  | two _ _ _ _ =>
      exact ⟨cons _ (cons _ empty), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]⟩
  | three₀ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ empty)), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]⟩
  | three₁ _ _ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ empty)), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]⟩
  | three₂ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ empty)), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]⟩
  | three₃ _ _ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ empty)), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]⟩
  | four₀ _ _ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ (cons _ empty))), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]⟩
  | four₁ _ _ _ _ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ (cons _ empty))), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]⟩
  | four₂ _ _ _ _ _ _ =>
      exact ⟨cons _ (cons _ (cons _ (cons _ empty))), by
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]⟩

/-! ### The last character of a complete document -/

private theorem tailShape_one {b0 : UInt8} (h : b0 < 0x80) :
    TailShape (cons b0 empty) := by
  refine ⟨empty, b0, [], ?_, by simp, Or.inr h, by simp, kUtf8TailNeed_eq_one h⟩
  rw [ByteString.empty_append, ByteString.literal_cons]
  rfl

private theorem tailShape_two {b0 b1 : UInt8}
    (h0 : 0xC2 ≤ b0) (h0' : b0 ≤ 0xDF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) :
    TailShape (cons b0 (cons b1 empty)) := by
  refine ⟨empty, b0, [b1], ?_, by simp, ?_, ?_, kUtf8TailNeed_eq_two h0 h0'⟩
  · rw [ByteString.empty_append, ByteString.literal_cons, ByteString.literal_cons]
    rfl
  · exact Or.inl (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact and_C0_eq_80 h1 h1'

private theorem tailShape_three {lead b1 b2 : UInt8}
    (h0 : 0xE0 ≤ lead) (h0' : lead ≤ 0xEF)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF) :
    TailShape (cons lead (cons b1 (cons b2 empty))) := by
  refine ⟨empty, lead, [b1, b2], ?_, by simp, ?_, ?_, kUtf8TailNeed_eq_three h0 h0'⟩
  · rw [ByteString.empty_append, ByteString.literal_cons, ByteString.literal_cons,
      ByteString.literal_cons]
    rfl
  · exact Or.inl (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact and_C0_eq_80 h1 h1'
    · exact and_C0_eq_80 h2 h2'

private theorem tailShape_four {lead b1 b2 b3 : UInt8}
    (h0 : 0xF0 ≤ lead) (h0' : lead ≤ 0xF4)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF) :
    TailShape (cons lead (cons b1 (cons b2 (cons b3 empty)))) := by
  refine ⟨empty, lead, [b1, b2, b3], ?_, by simp, ?_, ?_,
    kUtf8TailNeed_eq_four h0 h0'⟩
  · rw [ByteString.empty_append, ByteString.literal_cons, ByteString.literal_cons,
      ByteString.literal_cons, ByteString.literal_cons]
    rfl
  · exact Or.inl (and_C0_eq_C0 (UInt8.le_trans (by decide) h0))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact and_C0_eq_80 h1 h1'
    · exact and_C0_eq_80 h2 h2'
    · exact and_C0_eq_80 h3 h3'

private theorem tailShape_of_char_empty {b : Bytes} {c : Nat} (h : Utf8Char b c empty) :
    TailShape b := by
  cases h with
  | one hlt => exact tailShape_one hlt
  | two h0 h0' h1 h1' => exact tailShape_two h0 h0' h1 h1'
  | three₀ h1 h1' h2 h2' =>
      exact tailShape_three (b1 := _) (b2 := _) (by decide) (by decide)
        (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide)) h2 h2'
  | three₁ h0 h0' h1 h1' h2 h2' =>
      exact tailShape_three (lead := _) (b1 := _) (b2 := _)
        (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide)) h1 h1' h2 h2'
  | three₂ h1 h1' h2 h2' =>
      exact tailShape_three (b1 := _) (b2 := _) (by decide) (by decide)
        (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide)) h2 h2'
  | three₃ h0 h0' h1 h1' h2 h2' =>
      exact tailShape_three (lead := _) (b1 := _) (b2 := _)
        (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide)) h1 h1' h2 h2'
  | four₀ h1 h1' h2 h2' h3 h3' =>
      exact tailShape_four (b1 := _) (b2 := _) (b3 := _) (by decide) (by decide)
        (UInt8.le_trans (by decide) h1) h1' h2 h2' h3 h3'
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      exact tailShape_four (lead := _) (b1 := _) (b2 := _) (b3 := _)
        (UInt8.le_trans (by decide) h0) (UInt8.le_trans h0' (by decide))
        h1 h1' h2 h2' h3 h3'
  | four₂ h1 h1' h2 h2' h3 h3' =>
      exact tailShape_four (b1 := _) (b2 := _) (b3 := _) (by decide) (by decide)
        (UInt8.le_trans (by decide) h1) (UInt8.le_trans h1' (by decide)) h2 h2' h3 h3'

private theorem tailShape_of_spans : ∀ {b t : Bytes}, Utf8Spans b t → t = empty →
    (b = empty ∨ TailShape b) := by
  intro b t h
  induction h with
  | nil t =>
      intro ht
      subst ht
      exact Or.inl rfl
  | char hc hr ih =>
      intro ht
      rcases ih ht with hb' | ⟨pre, lead, conts, hb, hlen, hlead, hcont, hneed⟩
      · subst hb'
        exact Or.inr (tailShape_of_char_empty hc)
      · obtain ⟨cf, hcf⟩ := utf8Char_prefix hc
        refine Or.inr ⟨cf ++ pre, lead, conts, ?_, hlen, hlead, hcont, hneed⟩
        rw [hcf, hb, ByteString.append_assoc]

private theorem tailShape_of_utf8Chars {b : Bytes} (h : Utf8Chars b) :
    b = empty ∨ TailShape b :=
  tailShape_of_spans h rfl

private theorem kTailComplete_of_utf8Chars {bs : List UInt8}
    (h : Utf8Chars (ByteString.literal bs)) : kTailComplete bs = true := by
  have hshape := tailShape_of_utf8Chars h
  by_cases hempty : bs = []
  · subst hempty
    unfold kTailComplete
    rfl
  · rcases hshape with hb | ⟨pre, lead, conts, hb, hlen, hlead, hcont, hneed⟩
    · -- literal bs = empty contradicts bs ≠ []
      exfalso
      apply hempty
      have h' := congrArg (fun x : Bytes => x.toList) hb
      simpa using h'
    · have hbs : bs = pre.toList ++ (lead :: conts) := by
        have h' := congrArg (fun x : Bytes => x.toList) hb
        simpa [ByteString.toList_append, ByteString.toList_literal] using h'
      have hplen : pre.length = pre.toList.length := by
        rw [ByteString.toList_length]
        rfl
      have hdrop : bs.drop pre.length = lead :: conts := by
        rw [hbs, hplen]
        exact List.drop_left
      have hn : bs.length = pre.length + (conts.length + 1) := by
        rw [hbs, hplen, List.length_append, List.length_cons]
      have hlen0 : ¬ bs.length = 0 := by
        intro h0
        exact hempty (List.length_eq_zero_iff.mp h0)
      unfold kTailComplete
      rw [if_neg hlen0]
      dsimp only
      have hget : bs.getD pre.length 0 = lead := by
        have := getD_drop bs pre.length 0
        rw [hdrop] at this
        simpa using this
      by_cases hascii : lead < 0x80
      · -- ASCII last character
        have hconts : conts = [] := by
          cases conts with
          | nil => rfl
          | cons c cs =>
              -- not both: need = conts.length+1 and lead ASCII => need = 1
              have := hneed
              rw [kUtf8TailNeed_eq_one hascii] at this
              simp only [List.length_cons] at this
              omega
        subst hconts
        have hn' : bs.length = pre.length + 1 := by simpa using hn
        have hstop : ¬ (0 < pre.length ∧ (bs.getD pre.length 0 &&& 0xC0) = 0x80 ∧ 0 < 3) := by
          rintro ⟨hpos, hmask, -⟩
          rw [hget] at hmask
          exact and_C0_ne_80_of_lt hascii hmask
        rw [hn', show pre.length + 1 - 1 = pre.length from by omega,
          kTailBack_succ_stop bs pre.length 0 pre.length hstop, hget,
          kUtf8TailNeed_eq_one hascii]
        simp
      · have hC0 : lead &&& 0xC0 = 0xC0 := by
          rcases hlead with h | h
          · exact h
          · exact absurd h hascii
        have hbk := kTailBack_eq_of_drop3 (bs := bs) (k := pre.length) (lead := lead)
          (conts := conts) hdrop hlen hC0 hcont
        rw [hbk, hget, hneed]
        have hneedpos : conts.length + 1 ≠ 0 := by omega
        have hdif : bs.length - pre.length = conts.length + 1 := by rw [hn]; omega
        rw [decide_eq_true_eq.mpr hneedpos, decide_eq_true_eq.mpr hdif]
        rfl

private theorem utf8Chars_klStage_zero {bs : List UInt8}
    (h : Utf8Chars (ByteString.literal bs)) :
    LeanLLVM.Refinement.JsonUtf8Spec.klStage bs bs.length true = 0 := by
  have hvp : ValidPrefix (ByteString.literal
      (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length ((bs.length + 63) / 64))) := by
    by_cases hmod : bs.length % 64 = 0
    · have hpad : 64 * ((bs.length + 63) / 64) - bs.length = 0 :=
        LeanLLVM.Refinement.JsonUtf8Spec.pad_eq_zero_of_mod
          (n := bs.length) (nb := (bs.length + 63) / 64) rfl hmod
      unfold LeanLLVM.Refinement.JsonUtf8IR.utf8Window
      rw [hpad, List.replicate_zero, List.append_nil]
      simpa using LeanLLVM.Refinement.JsonUtf8Spec.validPrefix_three_cons_back
        (validPrefix_of_utf8Chars h)
    · have hp : 1 ≤ 64 * ((bs.length + 63) / 64) - bs.length := by
        have hle := LeanLLVM.Refinement.JsonUtf8Spec.le_mul_div_sixtyfour bs.length
        by_cases h0 : 64 * ((bs.length + 63) / 64) - bs.length = 0
        · exfalso
          have heq : 64 * ((bs.length + 63) / 64) = bs.length := by omega
          have hz : bs.length % 64 = 0 := by
            rw [← heq]
            exact Nat.mul_mod_right 64 _
          omega
        · omega
      exact (LeanLLVM.Refinement.JsonUtf8Steps.validPrefix_padded_iff_utf8Chars bs
        (64 * ((bs.length + 63) / 64) - bs.length) hp).mpr h
  exact (LeanLLVM.Refinement.JsonUtf8Fused.klStage_eq_zero_iff bs bs.length
      ((bs.length + 63) / 64) true rfl rfl).mpr
    ((LeanLLVM.Refinement.JsonUtf8Spec.klErrAll_window_iff bs bs.length
      ((bs.length + 63) / 64) rfl rfl).mpr hvp)

/-- **The gate's third check is complete for valid UTF-8.** -/
theorem utf8Chars_kUtf8Verdict {bs : List UInt8}
    (h : Utf8Chars (ByteString.literal bs)) : kUtf8Verdict bs = true := by
  unfold kUtf8Verdict
  rw [decide_eq_true_eq.mpr (utf8Chars_klStage_zero h),
    kTailComplete_of_utf8Chars h]
  simp


/-! ### The staging gate refuses only what the reference refuses -/

/-- **The gate's three refusals are reference refusals at the defaults.**  The
length check is `parseBytes`'s input bound, the byte-order mark is its BOM
rejection, and the UTF-8 check's failure contradicts `parseBytes_ok_utf8Chars`
and `utf8Chars_kUtf8Verdict`. -/
theorem stageRefusesLikeReference_default : StageRefusesLikeReference Limits.default := by
  intro bs r h
  unfold stage at h
  split at h
  · cases h
    rename_i hgate
    unfold stageGate at hgate
    split at hgate
    · rename_i hlen
      refine ⟨.inputTooLong, ?_⟩
      have hlen' : 1048576 < bs.length := by
        rcases hlen with h | h
        · simpa [LeanLLVM.JSON.Limits.default] using h
        · omega
      unfold parseBytes
      rw [if_pos (by rw [LeanLLVM.Refinement.literal_length]; exact hlen')]
    · rename_i hlen
      split at hgate
      · rename_i hbom
        refine ⟨.invalid .byteOrderMark, ?_⟩
        have hreads : (ByteString.literal bs)[0]? = some 0xEF ∧
            (ByteString.literal bs)[1]? = some 0xBB ∧
            (ByteString.literal bs)[2]? = some 0xBF := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbom
          have h0 : bs[0]? = some 0xEF := hbom.1.1.2
          have h1 : bs[1]? = some 0xBB := hbom.1.2
          have h2 : bs[2]? = some 0xBF := hbom.2
          exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
        have hbom' : HasBOMB (ByteString.literal bs) = true := hasBOMB_reads.mpr hreads
        have hlenlit : ¬ (ByteString.literal bs).length > Limits.default.maxInput := by
          rw [LeanLLVM.Refinement.literal_length]
          intro hh
          exact hlen (Or.inl hh)
        unfold parseBytes
        rw [if_neg hlenlit, if_pos hbom']
      · rename_i hutf8
        split at hgate
        · rename_i hbad
          have hbad' : kUtf8Verdict bs = false := by simpa using hbad
          cases hparse : parseBytes Limits.default (ByteString.literal bs) with
          | ok t =>
              exfalso
              have hchars := parseBytes_ok_utf8Chars Limits.default _ t hparse
              have hv := utf8Chars_kUtf8Verdict hchars
              rw [hv] at hbad'
              exact Bool.noConfusion hbad'
          | error e => exact ⟨e, rfl⟩
        · cases hgate
  · cases h

/-- **The producer model is sound without a premise.**  The staging gate's
refusals, the walk's decision, the staged records and the refusal status are
each proved; the assembly is `producerSound_of_parts`. -/
theorem producerSound : ProducerSound Limits.default :=
  producerSound_of_parts Limits.default stageRefusesLikeReference_default
    walkDecidesLikeReference_default stagedTokensAgree_default
    (modelRefusalStatus Limits.default)

/-- **The entry's contract, from the allocation relation alone.**  The only
remaining premise is the C runtime/allocation relation `NativeRunRefines`; the
producer-soundness hypothesis is now the theorem `producerSound`. -/
theorem nativeParserCorrect_of_sound (hrun : NativeRunRefines Limits.default) :
    NativeParserCorrect := by
  rw [nativeParserCorrect_eq]
  exact nativeParserCorrectAt_of_sound Limits.default hrun producerSound

/-! ### Witnesses: the replay is not a hiding place -/

-- The reference accepts `null`; a status-1 object still yields an error, and it
-- is the producer's word, not the reference's.  The replay cannot turn a
-- spurious refusal into the reference's judgment.
#guard (match parseBytes Limits.default
          (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) with
        | .ok _ => true | .error _ => false)
#guard (match decodeNativeOut Limits.default
          (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
          (ByteString.literal [1, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0]) with
        | .error (.invalid .byteOrderMark) => true | _ => false)

-- A status-zero object is a success without any reference read: on `[` the
-- reference refuses, the entry accepts.  This is the success arm the
-- producer/reference agreement has to close; the replay never sees it.
#guard (match parseBytes Limits.default (ByteString.literal [0x5B]) with
        | .error _ => true | .ok _ => false)
#guard (match decodeNativeOut Limits.default (ByteString.literal [0x5B])
          (ByteString.literal [0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0]) with
        | .ok _ => true | .error _ => false)


-- The new witnesses, executed by the compiled evaluator: the UTF-8 verdict is
-- complete on ASCII and a two-byte character, the gate refuses the byte-order
-- mark and accepts `[]`, and the producer's refusal carries a non-zero status.
#guard kUtf8Verdict [0x6E] = true
#guard kUtf8Verdict [0xC3, 0xA9] = true
#guard (match stage Limits.default [0xEF, 0xBB, 0xBF] with
        | .error _ => true | .ok _ => false)
#guard (match parseBytes Limits.default (ByteString.literal [0xEF, 0xBB, 0xBF]) with
        | .error (.invalid .byteOrderMark) => true | _ => false)
#guard (match stage Limits.default [0x5B, 0x5D] with
        | .ok _ => true | .error _ => false)
#guard (match producer Limits.default [0x5B, 0x5D] with
        | .ok _ => true | .refused _ => false)
#guard (match producer Limits.default [0xEF, 0xBB, 0xBF] with
        | .ok _ => false | .refused r => decide (r.status ≠ 0))
#guard (match parseBytes Limits.default
          (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) with
        | .ok _ => true | .error _ => false)

/-! ### Axiom pins

Each pin is the footprint the module has today, copied from `#print axioms`; a
proof that grows one fails its guard.  The module's ceiling is
`[propext, Classical.choice, Quot.sound]`; `Classical.choice` enters only
through `walkDecidesLikeReference_default` and `stagedTokensAgree_default`, while
`modelRefusalStatus` is choice-free. -/

/-- info: 'LeanLLVM.JSON.Refinement.fastPath_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fastPath_default

/-- info: 'LeanLLVM.JSON.Refinement.producerWindow_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producerWindow_length

/-- info: 'LeanLLVM.JSON.Refinement.producerWindow_padBefore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producerWindow_padBefore

/-- info: 'LeanLLVM.JSON.Refinement.producerWindow_caller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producerWindow_caller

/-- info: 'LeanLLVM.JSON.Refinement.producerWindow_padAfter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producerWindow_padAfter

/-- info: 'LeanLLVM.JSON.Refinement.PaddedInputFrame.caller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PaddedInputFrame.caller

/-- info: 'LeanLLVM.JSON.Refinement.PaddedInputFrame.padding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PaddedInputFrame.padding

/-- info: 'LeanLLVM.JSON.Refinement.PaddedInputFrame.sentinel_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PaddedInputFrame.sentinel_zero

/-- info: 'LeanLLVM.JSON.Refinement.BuildReads.shipped_caller' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BuildReads.shipped_caller

/-- info: 'LeanLLVM.JSON.Refinement.shippedSentinel_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shippedSentinel_outside

/-- info: 'LeanLLVM.JSON.Refinement.nativeInputBound_lt_field' does not depend on any axioms -/
#guard_msgs in
#print axioms nativeInputBound_lt_field

/-- info: 'LeanLLVM.JSON.decodeNativeOut_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_unfold

/-- info: 'LeanLLVM.JSON.Refinement.decodeNativeOut_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_ok

/-- info: 'LeanLLVM.JSON.Refinement.decodeNativeOut_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_refused

/-- info: 'LeanLLVM.JSON.Refinement.decodeNativeOut_replays_reference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_replays_reference

/-- info: 'LeanLLVM.JSON.Refinement.decodeNativeOut_hides_no_false_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_hides_no_false_refusal

/-- info: 'LeanLLVM.JSON.Refinement.decodeNativeOut_outcome_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeNativeOut_outcome_iff

/-- info: 'LeanLLVM.JSON.Refinement.extent_of_packed_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extent_of_packed_ok

/-- info: 'LeanLLVM.JSON.Refinement.recordOffset_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms recordOffset_eq

/-- info: 'LeanLLVM.JSON.Refinement.nativeRun_allocation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeRun_allocation

/-- info: 'LeanLLVM.JSON.Refinement.nativeRun_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeRun_status

/-- info: 'LeanLLVM.JSON.Refinement.nativeWords_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeWords_of_run

/-- info: 'LeanLLVM.JSON.Refinement.parseBytesNativeTape_extent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBytesNativeTape_extent

/-- info: 'LeanLLVM.JSON.Refinement.producerSound_of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms producerSound_of_parts

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_eq

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrectAt_of_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrectAt_of_sound

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_of_parts

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_of_sound


/-- info: 'LeanLLVM.JSON.Refinement.validDocument_utf8Chars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validDocument_utf8Chars

/-- info: 'LeanLLVM.JSON.Refinement.parseBytes_ok_utf8Chars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBytes_ok_utf8Chars

/-- info: 'LeanLLVM.JSON.Refinement.utf8Chars_kUtf8Verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Chars_kUtf8Verdict

/-- info: 'LeanLLVM.JSON.Refinement.stageRefusesLikeReference_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageRefusesLikeReference_default

/-- info: 'LeanLLVM.JSON.Refinement.producerSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms producerSound

end LeanLLVM.JSON.Refinement
