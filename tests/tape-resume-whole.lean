/-
The value-phase premise on five documents, and the reduction's whole-run forms.

`JsonTapeResumeWhole` reduces `NativeEntry`'s two whole-run links to one
phase-determined premise, `ValueResume`.  This file observes, document by
document:

* the staged entry stream (`entryPositions`), so the premise's first field is
  the reference's first byte;
* the walk's trace, kernel-checked: every phase the document exercises, and the
  top-level after-value state the premise names (its cursor, stack and records);
* the premise's reference-side fields — the top-level `parseValueRev` result,
  the two alignments, `out.map recordToken = pv.tokens` and the capacity test —
  observed by `#guard` and, for each document, proved by unfolding
  `parseValueRev` in the `ValueResume` inhabitant below;
* the whole-run conclusion: the producer accepts, `parseBytes` accepts, and the
  records decode to the reference's tokens.

The five documents are `[]`, `[1]`, `[1,2]`, `[[1]]` and `{"a":[1]}`; the last
is the nested array-in-object the item names, and it exercises `objFirst`,
`keyBody`, `expectColon`, `closeObj` as well.

Two refutation controls pin the limit findings the module records:
`WalkDecidesLikeReference` is false at a capacity-tight limit (`[1]`: the walk
accepts, the reference refuses `outOfCapacity`) and at a depth limit above the
walk's clamp (521 nested arrays: the walk refuses at 520, the reference
accepts).

The value phase itself (P13's R2/R3/R4) and the staging alignment (R1) remain
open at the general statement.  For each of the five documents this file builds
a full `ValueResume` inhabitant: the trace index, the after-value state and the
reference's `ParsedRev` are fixed concretely, and all seven fields are proved,
the reference side by the parser's own unfolding.

Elaborated by `lake env lean tests/tape-resume-whole.lean`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeResumeWhole

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-- `Except` has no `DecidableEq` in this toolchain, and the staging guard below
states its success as an equality. -/
instance (ε α : Type) [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b =>
      if h : a = b then isTrue (by rw [h])
      else isFalse (by intro h'; injection h' with h''; exact h h'')
  | .error e, .error f =>
      if h : e = f then isTrue (by rw [h])
      else isFalse (by intro h'; injection h' with h''; exact h h'')
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-! ### The observations

The trace and premise checks are `Bool`-valued so the walk side is decided by
the kernel and the reference side is decided by the compiled evaluator. -/

/-- The phase at a trace index. -/
def phaseAt (tr : List (Phase × WSt)) (j : Nat) (ph : Phase) : Bool :=
  match tr[j]? with
  | some (q, _) => decide (q = ph)
  | none => false

/-- The state at a trace index, field by field (the structure has no
`DecidableEq`, so the check is the projections' `BEq`s). -/
def traceAt (tr : List (Phase × WSt)) (j : Nat) (ph : Phase)
    (k sp frame p : Nat) (stk : List Nat) (out : List UInt64) : Bool :=
  match tr[j]? with
  | some (q, s) =>
      decide (q = ph) && (s.k == k) && (s.sp == sp) && (s.frame == frame) &&
        (s.stk == stk) && (s.p == p) && (s.out == out)
  | none => false

/-- `ValueResume`'s reference-side fields at the document: the top-level value
parse, the first and next alignments, the records-as-tokens field and the
capacity test. -/
def resumeCheck (l : Limits) (doc : List UInt8) (ep : List Nat)
    (k : Nat) (out : List UInt64) : Bool :=
  match parseValueRev (ByteString.literal doc) (skipFrom (ByteString.literal doc) 0)
      l.maxDepth [] 0 with
  | .done pv =>
      decide (epAt ep doc.length 0 = skipFrom (ByteString.literal doc) 0) &&
      decide (epAt ep doc.length k = skipFrom (ByteString.literal doc) pv.next) &&
      decide (out.map recordToken = pv.tokens) &&
      decide (pv.count = pv.tokens.length) &&
      decide (pv.tokens.length ≤ l.maxTokens)
  | .fail _ => false

/-- The whole-run conclusion on the document: the walk accepts exactly when the
reference does, and an acceptance's records decode to the reference's tokens. -/
def conclusionHolds (l : Limits) (doc : List UInt8) : Bool :=
  match producer l doc, parseBytes l (ByteString.literal doc) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | .refused _, .error _ => true
  | _, _ => false

/-! ### A — the empty array (`[]`) -/

def docEmpty : List UInt8 := [0x5B, 0x5D]
def epEmpty : List Nat := [0, 1]
def outEmpty : List UInt64 := [recWord 1 1 2, recWord 0 0 1]
def stEmpty : Staged := { ep := epEmpty, xp := [], hi := false }
def sEmpty : WSt := { k := 2, sp := 0, frame := 0, stk := [], p := 1, out := outEmpty }
def traceEmpty : List (Phase × WSt) :=
  walkTrace Limits.default docEmpty epEmpty [] false docEmpty.length 5 .value {}

-- The staged entries are the classifier's, and the premise's first entry is the
-- reference's first byte.
#guard decide (entryPositions docEmpty = epEmpty)
#guard decide (epAt epEmpty docEmpty.length 0 = skipFrom (ByteString.literal docEmpty) 0)

-- The walk exercises `value`, `arrFirst`, `closeArr` and reaches the top-level
-- after-value state at index 3.
example : (phaseAt traceEmpty 0 .value && phaseAt traceEmpty 1 .arrFirst &&
    phaseAt traceEmpty 2 .closeArr && phaseAt traceEmpty 3 .afterValue) = true := by
  decide
example : traceAt traceEmpty 3 .afterValue 2 0 0 1 [] outEmpty = true := by decide

-- The premise's reference-side fields.
#guard resumeCheck Limits.default docEmpty epEmpty 2 outEmpty

-- The whole-run forms on the document: the walk accepts, the reference accepts,
-- and the records decode to its tokens.
#guard conclusionHolds Limits.default docEmpty

-- The gate and the producer's acceptance, stated directly.
#guard decide (stage Limits.default docEmpty = .ok ⟨epEmpty, [], false⟩)
#guard match producer Limits.default docEmpty,
    parseBytes Limits.default (ByteString.literal docEmpty) with
  | .ok _, .ok _ => true
  | _, _ => false
-- The walk emits the state's reverse-order records reversed, so the producer's
-- output is the traced list reversed.
#guard decide (producer Limits.default docEmpty = .ok outEmpty.reverse)

-- The premise's reference-side value, as a term.
def pvEmpty : ParsedRev (skipFrom (ByteString.literal docEmpty) 0) :=
  ⟨[.punct .closeBracket ⟨1, 2⟩, .punct .openBracket ⟨0, 1⟩], 2, 2, by decide⟩

theorem parseValueRev_empty :
    parseValueRev (ByteString.literal docEmpty) (skipFrom (ByteString.literal docEmpty) 0)
      Limits.default.maxDepth [] 0 = .done pvEmpty := by
  rw [parseValueRev.eq_def]
  rfl

example : ValueResume Limits.default docEmpty stEmpty 3 sEmpty pvEmpty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · exact parseValueRev_empty
  · decide
  · decide
  · decide

/-! ### B — one element (`[1]`) -/

def docOne : List UInt8 := [0x5B, 0x31, 0x5D]
def epOne : List Nat := [0, 1, 2]
def outOne : List UInt64 := [recWord 1 2 3, recWord 9 1 2, recWord 0 0 1]
def stOne : Staged := { ep := epOne, xp := [], hi := false }
def sOne : WSt := { k := 3, sp := 0, frame := 0, stk := [], p := 2, out := outOne }
def traceOne : List (Phase × WSt) :=
  walkTrace Limits.default docOne epOne [] false docOne.length 7 .value {}

#guard decide (entryPositions docOne = epOne)
#guard decide (epAt epOne docOne.length 0 = skipFrom (ByteString.literal docOne) 0)

-- `value` opens the array and starts the number (`arrFirst` then `value`), the
-- number ends at `afterValue`, and the close bracket reaches the top level.
example : (phaseAt traceOne 0 .value && phaseAt traceOne 1 .arrFirst &&
    phaseAt traceOne 2 .value && phaseAt traceOne 3 .afterValue &&
    phaseAt traceOne 4 .closeArr && phaseAt traceOne 5 .afterValue) = true := by
  decide
example : traceAt traceOne 5 .afterValue 3 0 0 2 [] outOne = true := by decide

#guard resumeCheck Limits.default docOne epOne 3 outOne
#guard conclusionHolds Limits.default docOne

#guard decide (stage Limits.default docOne = .ok ⟨epOne, [], false⟩)
#guard match producer Limits.default docOne,
    parseBytes Limits.default (ByteString.literal docOne) with
  | .ok _, .ok _ => true
  | _, _ => false
#guard decide (producer Limits.default docOne = .ok outOne.reverse)

-- The number value at the array's first element.
def openSpanOne : Token :=
  .punct .openBracket ⟨skipFrom (ByteString.literal docOne) 0,
    skipFrom (ByteString.literal docOne) 0 + 1⟩

def pvInnerOne : ParsedRev (skipFrom (ByteString.literal docOne)
    (skipFrom (ByteString.literal docOne) 0 + 1)) :=
  ⟨[.number ⟨1, 2⟩, openSpanOne], 2, 2, by decide⟩

def tailOne : ArrayTailRev pvInnerOne.next :=
  ⟨pvInnerOne.tokens, pvInnerOne.count, 2, by decide⟩

theorem parseElemsTailRev_one :
    parseElemsTailRev (ByteString.literal docOne) pvInnerOne.next
      (Limits.default.maxDepth - 1) pvInnerOne.tokens pvInnerOne.count = .done tailOne := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docOne)[skipFrom (ByteString.literal docOne)
        pvInnerOne.next]? = some 0x5D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 =>
    rfl

theorem parseValueRev_one_inner :
    parseValueRev (ByteString.literal docOne)
      (skipFrom (ByteString.literal docOne) (skipFrom (ByteString.literal docOne) 0 + 1))
      (Limits.default.maxDepth - 1)
      [Token.punct Punct.openBracket ⟨skipFrom (ByteString.literal docOne) 0,
        skipFrom (ByteString.literal docOne) 0 + 1⟩] (0 + 1) = .done pvInnerOne := by
  rw [parseValueRev.eq_def]
  split
  case h_8 =>
    rename_i b h91 h123 h34 h116 h102 h110 heq
    have hb : (ByteString.literal docOne)[skipFrom (ByteString.literal docOne)
        (skipFrom (ByteString.literal docOne) 0 + 1)]? = some 0x31 := by decide
    have hb31 : b = 0x31 := by
      have h : some 0x31 = some b := hb.symm.trans heq
      injection h with h'
      exact h'.symm
    subst hb31
    rw [if_pos (by decide)]
    rw [parseNumberRev.eq_def]
    rfl
  all_goals
    have hb : (ByteString.literal docOne)[skipFrom (ByteString.literal docOne)
        (skipFrom (ByteString.literal docOne) 0 + 1)]? = some 0x31 := by decide
    simp_all

def pvOne : ParsedRev (skipFrom (ByteString.literal docOne) 0) :=
  ⟨[.punct .closeBracket ⟨2, 3⟩, .number ⟨1, 2⟩, openSpanOne], 3, 3, by decide⟩

theorem parseValueRev_one :
    parseValueRev (ByteString.literal docOne) (skipFrom (ByteString.literal docOne) 0)
      Limits.default.maxDepth [] 0 = .done pvOne := by
  rw [parseValueRev.eq_def]
  split
  case h_2 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docOne)
      (skipFrom (ByteString.literal docOne) (skipFrom (ByteString.literal docOne) 0 + 1)) 0x5D = true)]
    rw [parseValueRev_one_inner]
    dsimp only []
    rw [parseElemsTailRev_one]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docOne) tailOne.next 0x5D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docOne)[skipFrom (ByteString.literal docOne) 0]? = some 0x5B := rfl
    simp_all

example : ValueResume Limits.default docOne stOne 5 sOne pvOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · exact parseValueRev_one
  · decide
  · decide
  · decide

/-! ### C — two elements (`[1,2]`) -/

def docTwo : List UInt8 := [0x5B, 0x31, 0x2C, 0x32, 0x5D]
def epTwo : List Nat := [0, 1, 2, 3, 4]
def outTwo : List UInt64 :=
  [recWord 1 4 5, recWord 9 3 4, recWord 4 2 3, recWord 9 1 2, recWord 0 0 1]
def stTwo : Staged := { ep := epTwo, xp := [], hi := false }
def sTwo : WSt := { k := 5, sp := 0, frame := 0, stk := [], p := 4, out := outTwo }
def traceTwo : List (Phase × WSt) :=
  walkTrace Limits.default docTwo epTwo [] false docTwo.length 11 .value {}

#guard decide (entryPositions docTwo = epTwo)
#guard decide (epAt epTwo docTwo.length 0 = skipFrom (ByteString.literal docTwo) 0)

-- The comma drives a second `value`, then the close bracket reaches the top.
example : (phaseAt traceTwo 0 .value && phaseAt traceTwo 1 .arrFirst &&
    phaseAt traceTwo 2 .value && phaseAt traceTwo 3 .afterValue &&
    phaseAt traceTwo 4 .value && phaseAt traceTwo 5 .afterValue &&
    phaseAt traceTwo 6 .closeArr && phaseAt traceTwo 7 .afterValue) = true := by
  decide
example : traceAt traceTwo 7 .afterValue 5 0 0 4 [] outTwo = true := by decide

#guard resumeCheck Limits.default docTwo epTwo 5 outTwo
#guard conclusionHolds Limits.default docTwo

#guard decide (stage Limits.default docTwo = .ok ⟨epTwo, [], false⟩)
#guard match producer Limits.default docTwo,
    parseBytes Limits.default (ByteString.literal docTwo) with
  | .ok _, .ok _ => true
  | _, _ => false
#guard decide (producer Limits.default docTwo = .ok outTwo.reverse)

-- The first element's number, the comma tail and the second element's number.
def openSpanTwo : Token :=
  .punct .openBracket ⟨skipFrom (ByteString.literal docTwo) 0,
    skipFrom (ByteString.literal docTwo) 0 + 1⟩

def pvNum1 : ParsedRev (skipFrom (ByteString.literal docTwo)
    (skipFrom (ByteString.literal docTwo) 0 + 1)) :=
  ⟨[.number ⟨1, 2⟩, openSpanTwo], 2, 2, by decide⟩

def commaSpan : Token :=
  .punct .comma ⟨skipFrom (ByteString.literal docTwo) pvNum1.next,
    skipFrom (ByteString.literal docTwo) pvNum1.next + 1⟩

def pvNum2 : ParsedRev (skipFrom (ByteString.literal docTwo)
    (skipFrom (ByteString.literal docTwo) pvNum1.next + 1)) :=
  ⟨[.number ⟨3, 4⟩, commaSpan, .number ⟨1, 2⟩, openSpanTwo], 4, 4, by decide⟩

def tailNum2 : ArrayTailRev pvNum2.next :=
  ⟨pvNum2.tokens, pvNum2.count, 4, by decide⟩

def tailNum1 : ArrayTailRev pvNum1.next :=
  ⟨pvNum2.tokens, pvNum2.count, 4, by decide⟩

theorem parseValueRev_two_num1 :
    parseValueRev (ByteString.literal docTwo)
      (skipFrom (ByteString.literal docTwo) (skipFrom (ByteString.literal docTwo) 0 + 1))
      (Limits.default.maxDepth - 1)
      [Token.punct Punct.openBracket ⟨skipFrom (ByteString.literal docTwo) 0,
        skipFrom (ByteString.literal docTwo) 0 + 1⟩] (0 + 1) = .done pvNum1 := by
  rw [parseValueRev.eq_def]
  split
  case h_8 =>
    rename_i b h91 h123 h34 h116 h102 h110 heq
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        (skipFrom (ByteString.literal docTwo) 0 + 1)]? = some 0x31 := by decide
    have hb31 : b = 0x31 := by
      have h : some 0x31 = some b := hb.symm.trans heq
      injection h with h'
      exact h'.symm
    subst hb31
    rw [if_pos (by decide)]
    rw [parseNumberRev.eq_def]
    rfl
  all_goals
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        (skipFrom (ByteString.literal docTwo) 0 + 1)]? = some 0x31 := by decide
    simp_all

theorem parseValueRev_two_num2 :
    parseValueRev (ByteString.literal docTwo)
      (skipFrom (ByteString.literal docTwo) (skipFrom (ByteString.literal docTwo) pvNum1.next + 1))
      (Limits.default.maxDepth - 1)
      (Token.punct Punct.comma ⟨skipFrom (ByteString.literal docTwo) pvNum1.next,
        skipFrom (ByteString.literal docTwo) pvNum1.next + 1⟩ :: pvNum1.tokens)
      (pvNum1.count + 1) = .done pvNum2 := by
  rw [parseValueRev.eq_def]
  split
  case h_8 =>
    rename_i b h91 h123 h34 h116 h102 h110 heq
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        (skipFrom (ByteString.literal docTwo) pvNum1.next + 1)]? = some 0x32 := by decide
    have hb32 : b = 0x32 := by
      have h : some 0x32 = some b := hb.symm.trans heq
      injection h with h'
      exact h'.symm
    subst hb32
    rw [if_pos (by decide)]
    rw [parseNumberRev.eq_def]
    rfl
  all_goals
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        (skipFrom (ByteString.literal docTwo) pvNum1.next + 1)]? = some 0x32 := by decide
    simp_all

theorem parseElemsTailRev_two_inner :
    parseElemsTailRev (ByteString.literal docTwo) pvNum2.next
      (Limits.default.maxDepth - 1) pvNum2.tokens pvNum2.count = .done tailNum2 := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        pvNum2.next]? = some 0x5D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 => rfl

theorem parseElemsTailRev_two :
    parseElemsTailRev (ByteString.literal docTwo) pvNum1.next
      (Limits.default.maxDepth - 1) pvNum1.tokens pvNum1.count = .done tailNum1 := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    dsimp only []
    rw [parseValueRev_two_num2]
    dsimp only []
    rw [parseElemsTailRev_two_inner]
    rfl
  case h_2 =>
    rename_i heq
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo)
        pvNum1.next]? = some 0x2C := by decide
    rw [hb] at heq
    exact absurd heq (by decide)

def pvTwo : ParsedRev (skipFrom (ByteString.literal docTwo) 0) :=
  ⟨[.punct .closeBracket ⟨4, 5⟩, .number ⟨3, 4⟩, commaSpan, .number ⟨1, 2⟩,
    openSpanTwo], 5, 5, by decide⟩

theorem parseValueRev_two :
    parseValueRev (ByteString.literal docTwo) (skipFrom (ByteString.literal docTwo) 0)
      Limits.default.maxDepth [] 0 = .done pvTwo := by
  rw [parseValueRev.eq_def]
  split
  case h_2 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docTwo)
      (skipFrom (ByteString.literal docTwo) (skipFrom (ByteString.literal docTwo) 0 + 1)) 0x5D = true)]
    rw [parseValueRev_two_num1]
    dsimp only []
    rw [parseElemsTailRev_two]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docTwo) tailNum1.next 0x5D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docTwo)[skipFrom (ByteString.literal docTwo) 0]? = some 0x5B := rfl
    simp_all

example : ValueResume Limits.default docTwo stTwo 7 sTwo pvTwo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · exact parseValueRev_two
  · decide
  · decide
  · decide

/-! ### D — an array nested in an array (`[[1]]`) -/

def docNest : List UInt8 := [0x5B, 0x5B, 0x31, 0x5D, 0x5D]
def epNest : List Nat := [0, 1, 2, 3, 4]
def outNest : List UInt64 :=
  [recWord 1 4 5, recWord 1 3 4, recWord 9 2 3, recWord 0 1 2, recWord 0 0 1]
def stNest : Staged := { ep := epNest, xp := [], hi := false }
def sNest : WSt := { k := 5, sp := 0, frame := 0, stk := [], p := 4, out := outNest }
def traceNest : List (Phase × WSt) :=
  walkTrace Limits.default docNest epNest [] false docNest.length 11 .value {}

#guard decide (entryPositions docNest = epNest)
#guard decide (epAt epNest docNest.length 0 = skipFrom (ByteString.literal docNest) 0)

-- The inner array closes and pops, and the outer array closes: two `closeArr`
-- phases before the top-level after-value state at index 9.
example : (phaseAt traceNest 0 .value && phaseAt traceNest 1 .arrFirst &&
    phaseAt traceNest 2 .value && phaseAt traceNest 3 .arrFirst &&
    phaseAt traceNest 4 .value && phaseAt traceNest 5 .afterValue &&
    phaseAt traceNest 6 .closeArr && phaseAt traceNest 7 .afterValue &&
    phaseAt traceNest 8 .closeArr && phaseAt traceNest 9 .afterValue) = true := by
  decide
example : traceAt traceNest 9 .afterValue 5 0 0 4 [] outNest = true := by decide

#guard resumeCheck Limits.default docNest epNest 5 outNest
#guard conclusionHolds Limits.default docNest

#guard decide (stage Limits.default docNest = .ok ⟨epNest, [], false⟩)
#guard match producer Limits.default docNest,
    parseBytes Limits.default (ByteString.literal docNest) with
  | .ok _, .ok _ => true
  | _, _ => false
#guard decide (producer Limits.default docNest = .ok outNest.reverse)

-- The inner array's number, its tail, the inner array and the outer tail.
def openNest0 : Token :=
  .punct .openBracket ⟨skipFrom (ByteString.literal docNest) 0,
    skipFrom (ByteString.literal docNest) 0 + 1⟩
def openNest1 : Token :=
  .punct .openBracket ⟨skipFrom (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest) 0 + 1),
    skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1) + 1⟩

def pvNumN : ParsedRev (skipFrom (ByteString.literal docNest)
    (skipFrom (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest) 0 + 1) + 1)) :=
  ⟨[.number ⟨2, 3⟩, openNest1, openNest0], 3, 3, by decide⟩

def pvInnerN : ParsedRev (skipFrom (ByteString.literal docNest)
    (skipFrom (ByteString.literal docNest) 0 + 1)) :=
  ⟨[.punct .closeBracket ⟨3, 4⟩, .number ⟨2, 3⟩, openNest1, openNest0], 4, 4, by decide⟩

def pvNest : ParsedRev (skipFrom (ByteString.literal docNest) 0) :=
  ⟨[.punct .closeBracket ⟨4, 5⟩, .punct .closeBracket ⟨3, 4⟩, .number ⟨2, 3⟩,
    openNest1, openNest0], 5, 5, by decide⟩

def tailNumN : ArrayTailRev pvNumN.next :=
  ⟨pvNumN.tokens, pvNumN.count, 3, by decide⟩
def tailOuterN : ArrayTailRev pvInnerN.next :=
  ⟨pvInnerN.tokens, pvInnerN.count, 4, by decide⟩

theorem parseValueRev_nest_num :
    parseValueRev (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1) + 1))
      (Limits.default.maxDepth - 1 - 1)
      [Token.punct Punct.openBracket
          ⟨skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1),
            skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1) + 1⟩,
        Token.punct Punct.openBracket
          ⟨skipFrom (ByteString.literal docNest) 0,
            skipFrom (ByteString.literal docNest) 0 + 1⟩]
      (0 + 1 + 1) = .done pvNumN := by
  rw [parseValueRev.eq_def]
  split
  case h_8 =>
    rename_i b h91 h123 h34 h116 h102 h110 heq
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest)
          (skipFrom (ByteString.literal docNest) 0 + 1) + 1)]? = some 0x31 := by decide
    have hb31 : b = 0x31 := by
      have h : some 0x31 = some b := hb.symm.trans heq
      injection h with h'
      exact h'.symm
    subst hb31
    rw [if_pos (by decide)]
    rw [parseNumberRev.eq_def]
    rfl
  all_goals
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest)
          (skipFrom (ByteString.literal docNest) 0 + 1) + 1)]? = some 0x31 := by decide
    simp_all

theorem parseElemsTailRev_nest_inner :
    parseElemsTailRev (ByteString.literal docNest) pvNumN.next
      (Limits.default.maxDepth - 1 - 1) pvNumN.tokens pvNumN.count = .done tailNumN := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest)
        pvNumN.next]? = some 0x5D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 => rfl

theorem parseValueRev_nest_inner :
    parseValueRev (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1))
      (Limits.default.maxDepth - 1)
      [Token.punct Punct.openBracket
        ⟨skipFrom (ByteString.literal docNest) 0,
          skipFrom (ByteString.literal docNest) 0 + 1⟩] (0 + 1) = .done pvInnerN := by
  rw [parseValueRev.eq_def]
  split
  case h_2 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth - 1 = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0 + 1) + 1))
      0x5D = true)]
    rw [parseValueRev_nest_num]
    dsimp only []
    rw [parseElemsTailRev_nest_inner]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docNest) tailNumN.next 0x5D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest) 0 + 1)]? = some 0x5B := by decide
    simp_all

theorem parseElemsTailRev_nest_outer :
    parseElemsTailRev (ByteString.literal docNest) pvInnerN.next
      (Limits.default.maxDepth - 1) pvInnerN.tokens pvInnerN.count = .done tailOuterN := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest)
        pvInnerN.next]? = some 0x5D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 => rfl

theorem parseValueRev_nest :
    parseValueRev (ByteString.literal docNest) (skipFrom (ByteString.literal docNest) 0)
      Limits.default.maxDepth [] 0 = .done pvNest := by
  rw [parseValueRev.eq_def]
  split
  case h_2 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docNest)
      (skipFrom (ByteString.literal docNest)
        (skipFrom (ByteString.literal docNest) 0 + 1)) 0x5D = true)]
    rw [parseValueRev_nest_inner]
    dsimp only []
    rw [parseElemsTailRev_nest_outer]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docNest) tailOuterN.next 0x5D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docNest)[skipFrom (ByteString.literal docNest) 0]? = some 0x5B := rfl
    simp_all

example : ValueResume Limits.default docNest stNest 9 sNest pvNest := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · exact parseValueRev_nest
  · decide
  · decide
  · decide

/-! ### E — an array nested in an object (`{"a":[1]}`) -/

def docObj : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x5D, 0x7D]
def epObj : List Nat := [0, 1, 3, 4, 5, 6, 7, 8]
def outObj : List UInt64 :=
  [recWord 3 8 9, recWord 1 7 8, recWord 9 6 7, recWord 0 5 6, recWord 5 4 5,
   recWord 10 1 4, recWord 2 0 1]
def stObj : Staged := { ep := epObj, xp := [], hi := false }
def sObj : WSt := { k := 8, sp := 0, frame := 0, stk := [], p := 8, out := outObj }
def traceObj : List (Phase × WSt) :=
  walkTrace Limits.default docObj epObj [] false docObj.length 17 .value {}

#guard decide (entryPositions docObj = epObj)
#guard decide (epAt epObj docObj.length 0 = skipFrom (ByteString.literal docObj) 0)

-- The object's phases, the nested array, the pop and the object's close.
example : (phaseAt traceObj 0 .value && phaseAt traceObj 1 .objFirst &&
    phaseAt traceObj 2 .keyBody && phaseAt traceObj 3 .expectColon &&
    phaseAt traceObj 4 .value && phaseAt traceObj 5 .arrFirst &&
    phaseAt traceObj 6 .value && phaseAt traceObj 7 .afterValue &&
    phaseAt traceObj 8 .closeArr && phaseAt traceObj 9 .afterValue &&
    phaseAt traceObj 10 .closeObj && phaseAt traceObj 11 .afterValue) = true := by
  decide
example : traceAt traceObj 11 .afterValue 8 0 0 8 [] outObj = true := by decide

#guard resumeCheck Limits.default docObj epObj 8 outObj
#guard conclusionHolds Limits.default docObj

#guard decide (stage Limits.default docObj = .ok ⟨epObj, [], false⟩)
#guard match producer Limits.default docObj,
    parseBytes Limits.default (ByteString.literal docObj) with
  | .ok _, .ok _ => true
  | _, _ => false
#guard decide (producer Limits.default docObj = .ok outObj.reverse)

-- The key, the array at its value position, its number, and the member tail.
def keyObj : KeyRev (skipFrom (ByteString.literal docObj)
    (skipFrom (ByteString.literal docObj) 0 + 1)) :=
  ⟨.string ⟨skipFrom (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) 0 + 1), 4⟩, 4, by decide⟩

def pvNumObj : ParsedRev (skipFrom (ByteString.literal docObj)
    (skipFrom (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1)) :=
  ⟨[.number ⟨6, 7⟩,
    .punct .openBracket ⟨skipFrom (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) keyObj.next + 1),
      skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1⟩,
    .punct .colon ⟨skipFrom (ByteString.literal docObj) keyObj.next,
      skipFrom (ByteString.literal docObj) keyObj.next + 1⟩,
    keyObj.token,
    .punct .openBrace ⟨skipFrom (ByteString.literal docObj) 0,
      skipFrom (ByteString.literal docObj) 0 + 1⟩], 5, 7, by decide⟩

def pvArr : ParsedRev (skipFrom (ByteString.literal docObj)
    (skipFrom (ByteString.literal docObj) keyObj.next + 1)) :=
  ⟨.punct .closeBracket ⟨7, 8⟩ :: pvNumObj.tokens, 6, 8, by decide⟩

def pvObj : ParsedRev (skipFrom (ByteString.literal docObj) 0) :=
  ⟨.punct .closeBrace ⟨8, 9⟩ :: pvArr.tokens, 7, 9, by decide⟩

def tailNumObj : ArrayTailRev pvNumObj.next :=
  ⟨pvNumObj.tokens, pvNumObj.count, 7, by decide⟩
def tailMemObj : ObjectTailRev pvArr.next :=
  ⟨pvArr.tokens, pvArr.count, 8, by decide⟩

theorem parseKeyRev_obj :
    parseKeyRev (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) (skipFrom (ByteString.literal docObj) 0 + 1))
      = .done keyObj := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) 0 + 1)]? = some 0x22) hne

theorem parseValueRev_obj_num :
    parseValueRev (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj)
          (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1))
      (Limits.default.maxDepth - 1 - 1)
      [Token.punct Punct.openBracket
          ⟨skipFrom (ByteString.literal docObj)
              (skipFrom (ByteString.literal docObj) keyObj.next + 1),
            skipFrom (ByteString.literal docObj)
              (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1⟩,
        Token.punct Punct.colon
          ⟨skipFrom (ByteString.literal docObj) keyObj.next,
            skipFrom (ByteString.literal docObj) keyObj.next + 1⟩,
        keyObj.token,
        Token.punct Punct.openBrace
          ⟨skipFrom (ByteString.literal docObj) 0,
            skipFrom (ByteString.literal docObj) 0 + 1⟩]
      (0 + 3 + 1) = .done pvNumObj := by
  rw [parseValueRev.eq_def]
  split
  case h_8 =>
    rename_i b h91 h123 h34 h116 h102 h110 heq
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj)
          (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1)]? = some 0x31 := by decide
    have hb31 : b = 0x31 := by
      have h : some 0x31 = some b := hb.symm.trans heq
      injection h with h'
      exact h'.symm
    subst hb31
    rw [if_pos (by decide)]
    rw [parseNumberRev.eq_def]
    rfl
  all_goals
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj)
          (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1)]? = some 0x31 := by decide
    simp_all

theorem parseElemsTailRev_obj_inner :
    parseElemsTailRev (ByteString.literal docObj) pvNumObj.next
      (Limits.default.maxDepth - 1 - 1) pvNumObj.tokens pvNumObj.count = .done tailNumObj := by
  rw [parseElemsTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
        pvNumObj.next]? = some 0x5D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 => rfl

theorem parseValueRev_obj_arr :
    parseValueRev (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) (skipFrom (ByteString.literal docObj) keyObj.next + 1))
      (Limits.default.maxDepth - 1)
      [Token.punct Punct.colon
          ⟨skipFrom (ByteString.literal docObj) keyObj.next,
            skipFrom (ByteString.literal docObj) keyObj.next + 1⟩,
        keyObj.token,
        Token.punct Punct.openBrace
          ⟨skipFrom (ByteString.literal docObj) 0,
            skipFrom (ByteString.literal docObj) 0 + 1⟩]
      (0 + 3) = .done pvArr := by
  rw [parseValueRev.eq_def]
  split
  case h_2 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth - 1 = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj) (skipFrom (ByteString.literal docObj) keyObj.next + 1) + 1))
      0x5D = true)]
    rw [parseValueRev_obj_num]
    dsimp only []
    rw [parseElemsTailRev_obj_inner]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docObj) tailNumObj.next 0x5D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj) keyObj.next + 1)]? = some 0x5B := by decide
    simp_all

theorem parseMembersTailRev_obj :
    parseMembersTailRev (ByteString.literal docObj) pvArr.next
      (Limits.default.maxDepth - 1) pvArr.tokens pvArr.count = .done tailMemObj := by
  rw [parseMembersTailRev.eq_def]
  split
  case h_1 =>
    rename_i heq
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj)
        pvArr.next]? = some 0x7D := by decide
    rw [hb] at heq
    exact absurd heq (by decide)
  case h_2 => rfl

theorem parseValueRev_obj :
    parseValueRev (ByteString.literal docObj) (skipFrom (ByteString.literal docObj) 0)
      Limits.default.maxDepth [] 0 = .done pvObj := by
  rw [parseValueRev.eq_def]
  split
  case h_3 =>
    dsimp only []
    rw [if_neg (by decide : ¬ Limits.default.maxDepth = 0)]
    rw [if_neg (by decide : ¬ ByteAtB (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj)
        (skipFrom (ByteString.literal docObj) 0 + 1)) 0x7D = true)]
    rw [parseKeyRev_obj]
    dsimp only []
    rw [if_neg (by decide : ¬ (!ByteAtB (ByteString.literal docObj)
      (skipFrom (ByteString.literal docObj) keyObj.next) 0x3A) = true)]
    rw [parseValueRev_obj_arr]
    dsimp only []
    rw [parseMembersTailRev_obj]
    dsimp only []
    rw [if_pos (by decide : ByteAtB (ByteString.literal docObj) tailMemObj.next 0x7D = true)]
    rfl
  all_goals
    have hb : (ByteString.literal docObj)[skipFrom (ByteString.literal docObj) 0]? = some 0x7B := rfl
    simp_all

example : ValueResume Limits.default docObj stObj 11 sObj pvObj := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · exact parseValueRev_obj
  · decide
  · decide
  · decide

/-! ### The two limit refutations

`WalkDecidesLikeReference l` is false where the walk's decision and the
reference's disagree; the reduction's premise excludes both cases. -/

/-- A limit whose token capacity is below the document's token count. -/
def capacityTight : Limits := { maxInput := 3, maxDepth := 128, maxTokens := 0 }
def capacityWitness : List UInt8 := [0x5B, 0x31, 0x5D]

-- The walk accepts `[1]`; the reference refuses it for capacity.
#guard match producer capacityTight capacityWitness,
    parseBytes capacityTight (ByteString.literal capacityWitness) with
  | .ok _, .error .outOfCapacity => true
  | _, _ => false

/-- The walk's depth clamp: 521 nested arrays. -/
def deepDoc : List UInt8 := List.replicate 521 0x5B ++ List.replicate 521 0x5D
def deepLimits : Limits := { maxInput := 4096, maxDepth := 521, maxTokens := 4096 }

-- The walk refuses at its 520 clamp; the reference accepts the document.
#guard match producer deepLimits deepDoc,
    parseBytes deepLimits (ByteString.literal deepDoc) with
  | .refused r, .ok _ => decide (r.status = 3)
  | _, _ => false

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.walkTrace_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkTrace_zero

/-- info: 'LeanLLVM.Refinement.walkTrace_succ_def' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkTrace_succ_def

/-- info: 'LeanLLVM.Refinement.walkTrace_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkTrace_length_le

/-- info: 'LeanLLVM.Refinement.walkTrace_head_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkTrace_head_succ

/-- info: 'LeanLLVM.Refinement.walkTrace_get_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkTrace_get_zero

/-- info: 'LeanLLVM.Refinement.walkTrace_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkTrace_succ

/-- info: 'LeanLLVM.Refinement.walkGo_succ_cont' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_succ_cont

/-- info: 'LeanLLVM.Refinement.walkGo_succ_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_succ_halt

/-- info: 'LeanLLVM.Refinement.walkGo_eq_walkGo_of_trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_eq_walkGo_of_trace

/-- info: 'LeanLLVM.Refinement.walkTrace_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkTrace_bound

/-- info: 'LeanLLVM.Refinement.walkTrace_index_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkTrace_index_le

/-- info: 'LeanLLVM.Refinement.step_afterValue_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_afterValue_zero

/-- info: 'LeanLLVM.Refinement.walkGo_afterValue_succ_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_afterValue_succ_eq

/-- info: 'LeanLLVM.Refinement.walkGo_afterValue_succ_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_afterValue_succ_halt

/-- info: 'LeanLLVM.Refinement.walkRun_eq_walkGo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkRun_eq_walkGo

/-- info: 'LeanLLVM.Refinement.parseBytes_eq_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBytes_eq_boundary

/-- info: 'LeanLLVM.Refinement.parseBytes_ne_ok_of_trailing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parseBytes_ne_ok_of_trailing

/-- info: 'LeanLLVM.Refinement.literal_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms literal_length

/-- info: 'LeanLLVM.Refinement.stage_gate_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_gate_ok

/-- info: 'LeanLLVM.Refinement.stageGate_ok_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageGate_ok_first

/-- info: 'LeanLLVM.Refinement.stageGate_ok_bom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stageGate_ok_bom

/-- info: 'LeanLLVM.Refinement.hasBOMB_literal_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hasBOMB_literal_false

/-- info: 'LeanLLVM.Refinement.stage_ok_not_tooLong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_ok_not_tooLong

/-- info: 'LeanLLVM.Refinement.stage_ok_hasBOMB_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_ok_hasBOMB_false

/-- info: 'LeanLLVM.Refinement.walkRun_eq_accept_of_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkRun_eq_accept_of_ge

/-- info: 'LeanLLVM.Refinement.walkRun_ok_cursor_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkRun_ok_cursor_ge

/-- info: 'LeanLLVM.Refinement.stagedTokensRefine_of_valueResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stagedTokensRefine_of_valueResume

/-- info: 'LeanLLVM.Refinement.walkAcceptsIffReference_of_valueResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkAcceptsIffReference_of_valueResume

/-- info: 'LeanLLVM.Refinement.walkRun_ok_iff_of_valueResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkRun_ok_iff_of_valueResume

/-- info: 'LeanLLVM.JSON.Refinement.walkDecidesLikeReference_of_valueResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.walkDecidesLikeReference_of_valueResume

/-- info: 'LeanLLVM.JSON.Refinement.stagedTokensAgree_of_valueResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.stagedTokensAgree_of_valueResume

/-- info: 'LeanLLVM.JSON.Refinement.producer_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.Refinement.producer_eq

end LeanLLVM.Refinement
