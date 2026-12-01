/-
The walk's after-value frame against the reference tails, on six documents.

Each document is fixed by its bytes and the staged entry positions the producer
reads; the entry-position list is checked against `entryPositions`.  The walk
side is kernel-checked: the after-value step, the pop and the nesting steps are
instanced at concrete cursors, so the record tag and span are decided by the
kernel.  The reference parser is compiled to the reverse-order descent, so it
does not reduce in the kernel; its results are observed by `#guard` at
elaboration, and each whole-document case pairs the producer with `parseBytes`
in one observation (`t.tokens = ws.map recordToken`).

A `#guard` that does not hold stops elaboration with a nonzero exit status.
Elaborated by `lake env lean tests/tape-array-resume.lean`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeArrayResume

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### A — a comma after a successful element (`[1,2]`) -/

def docComma : List UInt8 := [0x5B, 0x31, 0x2C, 0x32, 0x5D]
def epComma : List Nat := [0, 1, 2, 3, 4]
def nComma : Nat := 5

-- The staged entry positions are the classifier's.
#guard decide (entryPositions docComma = epComma)

-- The walk's comma step at the staged cursor.
example :
    step Limits.default docComma epComma [] false nComma .afterValue ⟨2, 1, 1, [], 2, []⟩ =
      .cont .value ⟨3, 1, 1, [], 2, [recWord 4 2 3]⟩ :=
  step_afterValue_array_comma Limits.default docComma epComma [] false
    nComma 2 1 1 [] 2 [] (by decide) (by decide) (by decide)

-- The driver: the same step, with the reference accumulator on the record.
example :
    step Limits.default docComma epComma [] false nComma .afterValue ⟨2, 1, 1, [], 2, []⟩ =
      .cont .value ⟨3, 1, 1, [], 2, [recWord 4 2 3]⟩ :=
  (arrayTail_comma Limits.default docComma epComma [] false nComma 2 1 1 [] []
    2 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide)).1

-- The reference tail at the raw cursor after the element: the comma token, then
-- the next element's number token (both in reverse order), and `next = 4`.
#guard
  match parseElemsTailRev (ByteString.literal docComma) 2 128 [] 0 with
  | .done t =>
      decide (t.tokens = [Token.number ⟨3, 4⟩, Token.punct Punct.comma ⟨2, 3⟩] ∧
        t.count = 2 ∧ t.next = 4)
  | .fail _ => false

-- The whole document: the producer's records decode to the reference tape.
#guard
  match producer Limits.default docComma,
      parseBytes Limits.default (ByteString.literal docComma) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

/-! ### B — a closing bracket after a successful element (`[1]`) -/

def docClose : List UInt8 := [0x5B, 0x31, 0x5D]
def epClose : List Nat := [0, 1, 2]
def nClose : Nat := 3

#guard decide (entryPositions docClose = epClose)

-- The walk emits the closing-bracket record and pops the array frame.
example :
    step Limits.default docClose epClose [] false nClose .afterValue ⟨2, 1, 1, [], 2, []⟩ =
      .cont .closeArr ⟨3, 1, 1, [], 2, [recWord 1 2 3]⟩ ∧
    step Limits.default docClose epClose [] false nClose .closeArr
        ⟨3, 1, 1, [], 2, [recWord 1 2 3]⟩ =
      .cont .afterValue ⟨3, 0, 0, [], 2, [recWord 1 2 3]⟩ := by
  have h := arrayTail_close Limits.default docClose epClose [] false nClose 2 1 1 [] []
    2 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨h.1, h.2.1⟩

-- The enclosing array's close test reads the closing bracket.
example : ByteAtB (ByteString.literal docClose) 2 0x5D = true :=
  (arrayTail_close Limits.default docClose epClose [] false nClose 2 1 1 [] []
    2 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.2.2.2

-- The reference tail stops at the close bracket, keeping the accumulator.
#guard
  match parseElemsTailRev (ByteString.literal docClose) 2 128 [] 0 with
  | .done t => decide (t.tokens = [] ∧ t.count = 0 ∧ t.next = 2)
  | .fail _ => false

#guard
  match producer Limits.default docClose,
      parseBytes Limits.default (ByteString.literal docClose) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

/-! ### C — a refusal (`[1 2]`) -/

def docHalt : List UInt8 := [0x5B, 0x31, 0x20, 0x32, 0x5D]
def epHalt : List Nat := [0, 1, 3, 4]
def nHalt : Nat := 5

#guard decide (entryPositions docHalt = epHalt)

-- The walk halts with the expected-comma word at the space-skipped cursor.
example :
    step Limits.default docHalt epHalt [] false nHalt .afterValue ⟨2, 1, 1, [], 3, []⟩ =
      .halt (refAt docHalt rExpectedComma 3) :=
  (arrayTail_halt Limits.default docHalt epHalt [] false nHalt 2 1 1 [] []
    2 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
    (by decide)).1

-- The refusal word itself: status invalid, expected comma, at offset 3.
#guard
  match step Limits.default docHalt epHalt [] false nHalt .afterValue ⟨2, 1, 1, [], 3, []⟩ with
  | .halt (.refused r) =>
      decide (r.status = statusInvalid ∧ r.reason = rExpectedComma ∧ r.offset = 3)
  | _ => false

-- The reference tail stops at the same byte (the enclosing array branch is what
-- refuses; its word is `expectedCloseBracket 3`, not the walk's
-- `expectedComma 3` — the public entry replays the reference's word, so no word
-- equality is claimed here).
#guard
  match parseElemsTailRev (ByteString.literal docHalt) 2 128 [] 0 with
  | .done t => decide (t.tokens = [] ∧ t.count = 0 ∧ t.next = 3)
  | .fail _ => false

#guard
  match parseBytes Limits.default (ByteString.literal docHalt) with
  | .error _ => true
  | _ => false

#guard
  match producer Limits.default docHalt with
  | .refused _ => true
  | .ok _ => false

/-! ### D — end of input (`[1`) -/

def docEnd : List UInt8 := [0x5B, 0x31]
def epEnd : List Nat := [0, 1]
def nEnd : Nat := 2

#guard decide (entryPositions docEnd = epEnd)

-- End of input: the sentinel is the document's length and the walk refuses.
example :
    step Limits.default docEnd epEnd [] false nEnd .afterValue ⟨2, 1, 1, [], 2, []⟩ =
      .halt (refAt docEnd rExpectedComma 2) :=
  arrayTail_endOfInput Limits.default docEnd epEnd [] false nEnd 2 1 1 [] []
    2 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)

#guard
  match parseElemsTailRev (ByteString.literal docEnd) 2 128 [] 0 with
  | .done t => decide (t.tokens = [] ∧ t.count = 0 ∧ t.next = 2)
  | .fail _ => false

#guard
  match parseBytes Limits.default (ByteString.literal docEnd) with
  | .error _ => true
  | _ => false

/-! ### E — an array nested in a closing object (`{"a":[1]}`) -/

def docNestClose : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x5D, 0x7D]
def epNestClose : List Nat := [0, 1, 3, 4, 5, 6, 7, 8]
def nNestClose : Nat := 9

#guard decide (entryPositions docNestClose = epNestClose)

-- The inner array closes, the pop restores frame 0, and the object closes at the
-- aligned cursor (the entry cursor after the close bracket).
example :
    step Limits.default docNestClose epNestClose [] false nNestClose .afterValue
        ⟨6, 2, 1, [0], 7, []⟩ =
      .cont .closeArr ⟨7, 2, 1, [0], 7, [recWord 1 7 8]⟩ ∧
    step Limits.default docNestClose epNestClose [] false nNestClose .closeArr
        ⟨7, 2, 1, [0], 7, [recWord 1 7 8]⟩ =
      .cont .afterValue ⟨7, 1, 0, [], 7, [recWord 1 7 8]⟩ ∧
    step Limits.default docNestClose epNestClose [] false nNestClose .afterValue
        ⟨7, 1, 0, [], 7, [recWord 1 7 8]⟩ =
      .cont .closeObj ⟨8, 1, 0, [], 8, [recWord 3 8 9, recWord 1 7 8]⟩ := by
  have h := nestedArray_object_close Limits.default docNestClose epNestClose [] false
    nNestClose 6 2 [] [] 7 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

-- The element tail stops at the close bracket, and the member tail stops at the
-- object's closing brace with the close-bracket token already on the accumulator.
#guard
  match parseElemsTailRev (ByteString.literal docNestClose) 7 128 [] 0 with
  | .done t => decide (t.tokens = [] ∧ t.count = 0 ∧ t.next = 7)
  | .fail _ => false

#guard
  match parseMembersTailRev (ByteString.literal docNestClose) 8 128
      [Token.punct Punct.closeBracket ⟨7, 8⟩] 1 with
  | .done t =>
      decide (t.tokens = [Token.punct Punct.closeBracket ⟨7, 8⟩] ∧
        t.count = 1 ∧ t.next = 8)
  | .fail _ => false

#guard
  match producer Limits.default docNestClose,
      parseBytes Limits.default (ByteString.literal docNestClose) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

/-! ### F — an array nested in an object that continues (`{"a":[1],"b":2}`) -/

def docNestComma : List UInt8 :=
  [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x5D, 0x2C, 0x22, 0x62, 0x22, 0x3A, 0x32, 0x7D]
def epNestComma : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]
def nNestComma : Nat := 15

#guard decide (entryPositions docNestComma = epNestComma)

-- The inner array closes, the pop restores frame 0, and the object takes the
-- comma into `objKey` at the aligned cursor.
example :
    step Limits.default docNestComma epNestComma [] false nNestComma .afterValue
        ⟨6, 2, 1, [0], 7, []⟩ =
      .cont .closeArr ⟨7, 2, 1, [0], 7, [recWord 1 7 8]⟩ ∧
    step Limits.default docNestComma epNestComma [] false nNestComma .closeArr
        ⟨7, 2, 1, [0], 7, [recWord 1 7 8]⟩ =
      .cont .afterValue ⟨7, 1, 0, [], 7, [recWord 1 7 8]⟩ ∧
    step Limits.default docNestComma epNestComma [] false nNestComma .afterValue
        ⟨7, 1, 0, [], 7, [recWord 1 7 8]⟩ =
      .cont .objKey ⟨8, 1, 0, [], 8, [recWord 4 8 9, recWord 1 7 8]⟩ := by
  have h := nestedArray_object_comma Limits.default docNestComma epNestComma [] false
    nNestComma 6 2 [] [] 7 128 [] 0 ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

-- The element tail stops at the close bracket; the member tail takes the comma
-- at the aligned cursor, consing the comma, the key `"b"`, the colon and the
-- number `2` (reverse order) on the accumulator.
#guard
  match parseElemsTailRev (ByteString.literal docNestComma) 7 128 [] 0 with
  | .done t => decide (t.tokens = [] ∧ t.count = 0 ∧ t.next = 7)
  | .fail _ => false

#guard
  match parseMembersTailRev (ByteString.literal docNestComma) 8 128
      [Token.punct Punct.closeBracket ⟨7, 8⟩] 1 with
  | .done t =>
      decide (t.tokens = [Token.number ⟨13, 14⟩, Token.punct Punct.colon ⟨12, 13⟩,
          Token.string ⟨9, 12⟩, Token.punct Punct.comma ⟨8, 9⟩,
          Token.punct Punct.closeBracket ⟨7, 8⟩] ∧
        t.count = 5 ∧ t.next = 14)
  | .fail _ => false

#guard
  match producer Limits.default docNestComma,
      parseBytes Limits.default (ByteString.literal docNestComma) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.recordToken_recWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recordToken_recWord

/-- info: 'LeanLLVM.Refinement.recordToken_recWord_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recordToken_recWord_comma

/-- info: 'LeanLLVM.Refinement.recordToken_recWord_closeBracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recordToken_recWord_closeBracket

/-- info: 'LeanLLVM.Refinement.recordToken_recWord_closeBrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recordToken_recWord_closeBrace

/-- info: 'LeanLLVM.Refinement.step_afterValue_array_comma' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_array_comma

/-- info: 'LeanLLVM.Refinement.step_afterValue_array_close' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_array_close

/-- info: 'LeanLLVM.Refinement.step_afterValue_array_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_array_halt

/-- info: 'LeanLLVM.Refinement.step_afterValue_object_comma' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_object_comma

/-- info: 'LeanLLVM.Refinement.step_afterValue_object_close' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_object_close

/-- info: 'LeanLLVM.Refinement.step_afterValue_object_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_object_halt

/-- info: 'LeanLLVM.Refinement.step_closeArr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_closeArr

/-- info: 'LeanLLVM.Refinement.step_afterValue_top_accept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_top_accept

/-- info: 'LeanLLVM.Refinement.step_afterValue_top_trailing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_top_trailing

/-- info: 'LeanLLVM.Refinement.step_afterValue_top_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_afterValue_top_accept_iff

/-- info: 'LeanLLVM.Refinement.arrayClose_accept_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arrayClose_accept_iff

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseElemsTailRev_stop

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_comma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseElemsTailRev_comma

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_comma_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseElemsTailRev_comma_unfold

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_comma_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseElemsTailRev_comma_done

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseMembersTailRev_stop

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_comma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseMembersTailRev_comma

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_comma_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseMembersTailRev_comma_unfold

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_comma_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseMembersTailRev_comma_done

/-- info: 'LeanLLVM.Refinement.tailByte_ne_comma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tailByte_ne_comma

/-- info: 'LeanLLVM.Refinement.arrayTail_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arrayTail_comma

/-- info: 'LeanLLVM.Refinement.arrayTail_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arrayTail_close

/-- info: 'LeanLLVM.Refinement.arrayTail_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arrayTail_halt

/-- info: 'LeanLLVM.Refinement.arrayTail_endOfInput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arrayTail_endOfInput

/-- info: 'LeanLLVM.Refinement.objectTail_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms objectTail_comma

/-- info: 'LeanLLVM.Refinement.objectTail_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms objectTail_close

/-- info: 'LeanLLVM.Refinement.objectTail_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms objectTail_halt

/-- info: 'LeanLLVM.Refinement.accepted_tokens_of_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms accepted_tokens_of_resume

/-- info: 'LeanLLVM.Refinement.nestedArray_object_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nestedArray_object_close

/-- info: 'LeanLLVM.Refinement.nestedArray_object_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nestedArray_object_comma
end LeanLLVM.Refinement
