/-
The native entry's execution, defined.

`parseBytesNativeTape` (`LeanLLVM/JSON/ParseNative.lean`) is one call to
`leanllvm_json_tape_native` and the adapter's packed object.  This module writes
down that execution at the observation the entry exposes, instead of leaving the
opaque `nativeTapeRun` unconstrained:

* the **input-memory relation**, at the two `FLAT_PADDED_BASE` arms.  The
  shipped recipes compile `FLAT_PADDED_BASE=0` (`native-tape.sh`'s default and
  `tape_flat_walk.c`'s), where the walk's base is the caller's `doc`: it reads
  `doc[0, n)` and the sentinel at `doc[n]`, which is **outside the caller's
  `n`-byte frame**; `ShippedReadFrame` states that read and the byte the
  allocation must provide, and `P12` ("Bound the walk's sentinel read") owns the
  bound.  The alternative `FLAT_PADDED_BASE=1` arm reads the staged
  `producerWindow` (three zero bytes, the document, 128 zero bytes), where the
  sentinel is the window's zero; `PaddedInputFrame` is that branch.  `WalkBase`
  and `BuildReads` select the arm and say which build each branch describes;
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
  `NativeParserCorrect` from the allocation relation `NativeRunRefines` and the
  producer/reference agreement `ProducerSound`, decomposed into the staging, walk
  and token premises
  `StageRefusesLikeReference`, `WalkDecidesLikeReference`, `StagedTokensAgree`
  and `ModelRefusalStatus`.

The two premises this module does not supply are named exactly:

* `NativeRunRefines` — the C adapter's allocation and packing are
  `PackedResult` for the producer model's outcome, and the input is consumed.
  This is the runtime assumption; the allocations that own the buffer are the
  fast path's `lean_alloc_sarray(1, 16, 16 + 8*cap)` and the pre-check's
  header-only `lean_alloc_sarray(1, 16, 16)` in `kernel/json/tape_abi.c`, whose
  `lean_sarray_set_size(out, 16 + 8*count)` is `PackedResult.extent`;
* `ProducerSound` — the producer model accepts exactly the reference's documents
  and its records decode to the reference's tokens.  This is the producer
  correctness boundary: the staging side is `stage`'s transcribed gate, the
  walk side is `walkRun`, and the token side is `StagedTokensRefine`.  The
  status invariant `ModelRefusalStatus` is a property of the model's refusal
  constructors, taken here as the premise that keeps a refusal out of the status
  zero branch.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.TapePacked
import LeanLLVM.JSON.Refinement.NativeContract
import LeanLLVM.JSON.Refinement.JsonTapeProducer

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

The shipped arm reads `doc[0, n)` and the sentinel at `doc[n]`: the sentinel
index is outside the caller's `n`-byte frame, and the walk's load there is
unguarded (`tape_flat_walk.c`'s `value`, `obj_first`, `obj_key`,
`expect_colon`, `arr_first` and `after_value` all load `b[p]` at `p = ep[k]`,
and the out-of-frame load is that `b[p]`).  `P12`, "Bound the walk's sentinel read", owns
the bound and the walk file; this module states the read relation and the
condition the shipped call needs until that bound lands
(`ShippedReadFrame.sentinel_available`).  The defect is visible on `[`: the walk
reads `doc[1]`, and a `0x5D` there is read as the array's close.  The
`FLAT_PADDED_BASE=1` arm does not have this read: its sentinel is the first
trailing zero of `producerWindow`. -/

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
zero; in particular the sentinel index `n` reads zero. -/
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
staged window, and its sentinel read at `n` is the window's first trailing
zero.  This is the alternative build; the shipped recipes compile
`FLAT_PADDED_BASE=0` and use `ShippedReadFrame`. -/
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
frame is `[0, input.size)`; the walk's sentinel load at `input.size` is outside
it, so a memory-safe call needs the allocation to provide a readable byte there.
`P12` is the item that bounds the read; `sentinel_available` is the condition
this module states until then. -/
structure ShippedReadFrame (input : ByteArray) (mem : List UInt8) : Prop where
  /-- Reads at `[0, input.size)` are the caller's bytes. -/
  caller : ∀ i : Nat, i < input.size → mem.getD i 0 = input.get! i
  /-- The sentinel read at `input.size` is outside the caller's frame and needs
  a byte past it; `P12` is the bound. -/
  sentinel_available : input.size < mem.length

/-- In the padded-base arm the sentinel index `n` reads the window's zero; the
shipped arm's read at `n` is the one outside the frame. -/
theorem PaddedInputFrame.sentinel_zero {bs window : List UInt8}
    (h : PaddedInputFrame bs window) :
    window.getD (tapePadBefore + bs.length) 0 = 0 := by
  rw [h.window_eq]
  simpa using producerWindow_padAfter (bs := bs) (j := 0) (by decide : 0 < tapePadAfter)

/-- The shipped walk's sentinel index is outside the caller's frame. -/
theorem shippedSentinel_outside (input : ByteArray) :
    input.size ∉ List.range input.size := by
  simp

/-- The walk's base, selected by `FLAT_PADDED_BASE`: `padded` is the `1` arm,
`shipped` the `0` arm the recipes compile. -/
inductive WalkBase
  | padded
  | shipped

/-- The read relation of each build arm.  The `padded` branch reads
`producerWindow bs`, whose sentinel at `n` is the first trailing zero; the
`shipped` branch reads the caller's `[0, n)` and the sentinel at `n`, which is
outside that frame and conditional on `P12`'s bound. -/
inductive BuildReads : WalkBase → List UInt8 → List UInt8 → Prop
  | padded (bs : List UInt8) : BuildReads .padded bs (producerWindow bs)
  | shipped (bs mem : List UInt8)
      (hcaller : ∀ i : Nat, i < bs.length → mem.getD i 0 = bs.getD i 0)
      (hsentinel : bs.length < mem.length) : BuildReads .shipped bs mem

/-- The shipped arm's sentinel read is exactly the condition `P12` removes. -/
theorem BuildReads.shipped_sentinel {bs mem : List UInt8}
    (h : BuildReads .shipped bs mem) : bs.length < mem.length := by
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
`FLAT_PADDED_BASE=1` arm, whose sentinel at `n` is the window's zero, or the
`FLAT_PADDED_BASE=0` arm once `P12` bounds the sentinel load.  On the shipped
`0` arm today the walk's load at `n` is outside the caller's frame and can
differ from the model's zero padding; this relation does not claim that arm's
memory safety. -/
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

/-- The walk's decision is the reference's on every document the gate staged. -/
def WalkDecidesLikeReference (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (st : Staged), stage l bs = .ok st →
    ((∃ ws : List UInt64, walkRun l bs st = .ok ws) ↔
      (∃ t : Tape, parseBytes l (ByteString.literal bs) = .ok t))

/-- The staged records decode to the reference's tokens, for every document. -/
def StagedTokensAgree (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (ws : List UInt64), StagedTokensRefine l bs ws

/-- Every refusal the producer model constructs carries a non-zero status, so
`decodeNativeOut` takes its replay branch on it.  This is a property of the
staging gate's and the walk's refusal constructors, not of the reference.  It is
**not proved here**: it follows from those constructors, but the case split
through `walkBody`/`step`/`walkGo` is a completeness gap of this module, so it
is taken as the exact premise. -/
def ModelRefusalStatus (l : Limits) : Prop :=
  ∀ (bs : List UInt8) (r : PRefusal), producer l bs = .refused r → r.status ≠ 0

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
  · intro bs ws _
    exact halign bs ws

/-! ### The entry-level contract, inhabited -/

/-- The entry-level contract at a limit tuple: every byte array's native outcome
is the reference's.  `NativeParserCorrect` is this at `Limits.default`.  The
inhabitant below is conditional on `NativeRunRefines`, hence on the
`FLAT_PADDED_BASE=1` arm or on `P12`'s sentinel bound for the shipped `0` arm. -/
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

/-- The same, from the producer's agreement directly. -/
theorem nativeParserCorrect_of_sound (hrun : NativeRunRefines Limits.default)
    (hs : ProducerSound Limits.default) : NativeParserCorrect := by
  rw [nativeParserCorrect_eq]
  exact nativeParserCorrectAt_of_sound Limits.default hrun hs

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

/-! ### Axiom pins

Each pin is the footprint the module has today, copied from `#print axioms`; a
proof that grows one fails its guard.  The module's ceiling is
`[propext, Classical.choice, Quot.sound]`, and nothing here reaches
`Classical.choice`. -/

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

/-- info: 'LeanLLVM.JSON.Refinement.BuildReads.shipped_sentinel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BuildReads.shipped_sentinel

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

/-- info: 'LeanLLVM.JSON.Refinement.nativeParserCorrect_of_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeParserCorrect_of_sound

end LeanLLVM.JSON.Refinement
