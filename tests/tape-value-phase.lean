import LeanLLVM.JSON.Refinement.JsonTapeValuePhase

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The fixtures -/

/-- `1` -/
def docNum : List UInt8 := [0x31]

/-- `[1 ]` -/
def docNumWs : List UInt8 := [0x5B, 0x31, 0x20, 0x5D]

/-- `true` -/
def docTrue : List UInt8 := [0x74, 0x72, 0x75, 0x65]

/-- `false` -/
def docFalse : List UInt8 := [0x66, 0x61, 0x6C, 0x73, 0x65]

/-- `null` -/
def docNull : List UInt8 := [0x6E, 0x75, 0x6C, 0x6C]

/-- `[1]` -/
def docArr : List UInt8 := [0x5B, 0x31, 0x5D]

/-- `[]` -/
def docEmptyArr : List UInt8 := [0x5B, 0x5D]

/-- `{}` -/
def docEmptyObj : List UInt8 := [0x7B, 0x7D]

/-- `[{}]` -/
def docNest : List UInt8 := [0x5B, 0x7B, 0x7D, 0x5D]

/-- `@` -/
def docUnexpected : List UInt8 := [0x40]

/-- `01` -/
def docBadNum : List UInt8 := [0x30, 0x31]

/-- `1a` -/
def docOneA : List UInt8 := [0x31, 0x61]

/-- `tru` -/
def docBadLit : List UInt8 := [0x74, 0x72, 0x75]

/-- The empty document. -/
def docEmpty : List UInt8 := []

/-! ### Computed values -/

#guard decide (epAt (entryPositions docNum) docNum.length 0 = 0)
#guard decide (epAt (entryPositions docNum) docNum.length 1 = 1)
#guard decide (scalarEnd docNum 0 1 = 1)
#guard decide (scalarRunEnd docNum 0 = 1)
#guard decide (numGrammar [0x31] = none)
#guard decide (numScan (ByteString.literal docNum) 0 = some 1)
#guard decide (skipFrom (ByteString.literal docNum) 0 = 0)
#guard decide (skipFrom (ByteString.literal docNum) 1 = 1)
#guard decide (recordToken (recWord 9 0 1) = Token.number ⟨0, 1⟩)

#guard decide (scalarAt docNumWs 1 = true)
#guard decide (scalarRunEnd docNumWs 1 = 2)
#guard decide (scalarEnd docNumWs 1 3 = 2)
#guard decide (epAt (entryPositions docNumWs) docNumWs.length 2 = 3)
#guard decide (skipFrom (ByteString.literal docNumWs) 2 = 3)
#guard decide (skipWsTo docNumWs 2 3 = 3)

#guard decide (scalarEnd docTrue 0 4 = 4)
#guard decide (epAt (entryPositions docTrue) docTrue.length 1 = 4)
#guard decide (neLitErr [0x74, 0x72, 0x75, 0x65] [0x74, 0x72, 0x75, 0x65] 0 = none)
#guard decide (recordToken (recWord 7 0 4) = Token.bool true ⟨0, 4⟩)

#guard decide (scalarEnd docFalse 0 5 = 5)
#guard decide (recordToken (recWord 8 0 5) = Token.bool false ⟨0, 5⟩)

#guard decide (scalarEnd docNull 0 4 = 4)
#guard decide (recordToken (recWord 6 0 4) = Token.null ⟨0, 4⟩)

#guard decide (epAt (entryPositions docArr) docArr.length 1 = 1)
#guard decide (ByteAtB (ByteString.literal docArr) 1 0x5D = false)
#guard decide (scalarEnd docArr 1 2 = 2)
#guard decide (numScan (ByteString.literal docArr) 1 = some 2)
#guard decide (recordToken (recWord 0 0 1) = Token.punct Punct.openBracket ⟨0, 1⟩)

#guard decide (epAt (entryPositions docEmptyArr) docEmptyArr.length 2 = 2)
#guard decide (atB docEmptyArr 1 = 0x5D)
#guard decide (recordToken (recWord 1 1 2) = Token.punct Punct.closeBracket ⟨1, 2⟩)
#guard decide (skipFrom (ByteString.literal docEmptyArr) 2 = 2)

#guard decide (atB docEmptyObj 1 = 0x7D)
#guard decide (recordToken (recWord 3 1 2) = Token.punct Punct.closeBrace ⟨1, 2⟩)
#guard decide (recordToken (recWord 2 0 1) = Token.punct Punct.openBrace ⟨0, 1⟩)

#guard decide (keywordOf 0x40 = none)
#guard decide (refAt docUnexpected rUnexpectedByte 0 =
  .refused { status := 1, reason := 2, offset := 0, found := 64, lit := 0, count := 0 })

#guard decide (numGrammar [0x30, 0x31] = some 1)
#guard decide (numScan (ByteString.literal docBadNum) 0 = none)
#guard decide (scalarEnd docBadNum 0 2 = 2)

#guard decide (scalarRunEnd docOneA 0 = 2)
#guard decide (scalarEnd docOneA 0 2 = 2)
#guard decide (epAt (entryPositions docOneA) docOneA.length 1 = 2)
#guard decide (numScan (ByteString.literal docOneA) 0 = some 1)
#guard decide (numGrammar [0x31, 0x61] = some 1)
#guard decide (numGrammar [0x31] = none)
#guard decide (atB docOneA 1 = 0x61)
#guard decide (skipFrom (ByteString.literal docOneA) 1 = 1)

#guard decide (neLitErr [0x74, 0x72, 0x75, 0x65] [0x74, 0x72, 0x75] 0 = some 3)
#guard decide (HasPrefixB (ByteString.literal docBadLit) 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65]) = false)
#guard decide (scalarEnd docBadLit 0 3 = 3)

#guard decide (epAt (entryPositions docEmpty) docEmpty.length 0 = 0)
#guard decide (atB docEmpty 0 = 0)

/-! ### The number leaf for the fixtures -/

theorem leafDocNum : NumLeaf docNum 0 1 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docNum) 0 = some 1 := by decide
    rw [h1] at h
    have hs : stop = 1 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafDocArr : NumLeaf docArr 1 2 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docArr) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafDocNumWs : NumLeaf docNumWs 1 3 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docNumWs) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

/-! ### Witnesses -/

example : step Limits.default docNum (entryPositions docNum) [] false docNum.length .value
    ⟨0, 0, 0, [], 0, []⟩ =
    .cont .afterValue ⟨1, 0, 0, [], 0, [recWord 9 0 1]⟩ := by
  exact (value_phase_number Limits.default docNum (entryPositions docNum) [] false
    docNum.length 0 0 0 [] [] 0 128 [] 0 1 rfl rfl (by decide) (by decide) (by decide)
    (by decide) leafDocNum (by decide)).1

example : step Limits.default docArr (entryPositions docArr) [] false docArr.length .value
    ⟨1, 1, 1, [], 1, []⟩ =
    .cont .afterValue ⟨2, 1, 1, [], 1, [recWord 9 1 2]⟩ := by
  exact (value_phase_number Limits.default docArr (entryPositions docArr) [] false
    docArr.length 1 1 1 [] [] 1 128 [] 0 2 rfl rfl (by decide) (by decide) (by decide)
    (by decide) leafDocArr (by decide)).1

example : step Limits.default docNumWs (entryPositions docNumWs) [] false
    docNumWs.length .value ⟨1, 1, 1, [], 1, []⟩ =
    .cont .afterValue ⟨2, 1, 1, [], 1, [recWord 9 1 2]⟩ := by
  exact (value_phase_number Limits.default docNumWs (entryPositions docNumWs) [] false
    docNumWs.length 1 1 1 [] [] 1 128 [] 0 2 rfl rfl (by decide) (by decide) (by decide)
    (by decide) leafDocNumWs (by decide)).1

example : step Limits.default docTrue (entryPositions docTrue) [] false docTrue.length .value
    ⟨0, 0, 0, [], 0, []⟩ =
    .cont .afterValue ⟨1, 0, 0, [], 0, [recWord 7 0 4]⟩ := by
  exact (value_phase_true Limits.default docTrue (entryPositions docTrue) [] false
    docTrue.length 0 0 0 [] [] 0 128 [] 0 rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)).1

example : step Limits.default docFalse (entryPositions docFalse) [] false docFalse.length .value
    ⟨0, 0, 0, [], 0, []⟩ =
    .cont .afterValue ⟨1, 0, 0, [], 0, [recWord 8 0 5]⟩ := by
  exact (value_phase_false Limits.default docFalse (entryPositions docFalse) [] false
    docFalse.length 0 0 0 [] [] 0 128 [] 0 rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)).1

example : step Limits.default docNull (entryPositions docNull) [] false docNull.length .value
    ⟨0, 0, 0, [], 0, []⟩ =
    .cont .afterValue ⟨1, 0, 0, [], 0, [recWord 6 0 4]⟩ := by
  exact (value_phase_null Limits.default docNull (entryPositions docNull) [] false
    docNull.length 0 0 0 [] [] 0 128 [] 0 rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)).1

example : step Limits.default docArr (entryPositions docArr) [] false docArr.length .value
    ⟨0, 0, 0, [], 0, []⟩ =
    .cont .arrFirst ⟨1, 1, 1, [], 0, [recWord 0 0 1]⟩ := by
  exact (value_phase_open_bracket Limits.default docArr (entryPositions docArr) [] false
    docArr.length 0 0 0 [] [] 0 rfl rfl (by decide) (by decide) (by decide) (by decide)).1

example : step Limits.default docNest (entryPositions docNest) [] false docNest.length .value
    ⟨1, 1, 1, [], 1, [recWord 0 0 1]⟩ =
    .cont .objFirst ⟨2, 2, 0, [1], 1, [recWord 2 1 2, recWord 0 0 1]⟩ := by
  exact (value_phase_open_brace Limits.default docNest (entryPositions docNest) [] false
    docNest.length 1 1 1 [] [recWord 0 0 1] 1 rfl rfl (by decide) (by decide) (by decide)
    (by decide)).1

example : step Limits.default docEmptyArr (entryPositions docEmptyArr) [] false
    docEmptyArr.length .closeArr
    ⟨2, 1, 1, [], 1, [recWord 1 1 2, recWord 0 0 1]⟩ =
    .cont .afterValue ⟨2, 0, 0, [], 1, [recWord 1 1 2, recWord 0 0 1]⟩ := by
  exact (value_phase_empty_array Limits.default docEmptyArr (entryPositions docEmptyArr) [] false
    docEmptyArr.length 0 0 0 [] [] 0 128 [] 0 rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1

example : step Limits.default docNest (entryPositions docNest) [] false docNest.length .closeObj
    ⟨3, 2, 0, [1], 2, [recWord 3 2 3, recWord 2 1 2, recWord 0 0 1]⟩ =
    .cont .afterValue ⟨3, 1, 1, [], 2, [recWord 3 2 3, recWord 2 1 2, recWord 0 0 1]⟩ := by
  exact (value_phase_empty_object Limits.default docNest (entryPositions docNest) [] false
    docNest.length 1 1 1 [] [recWord 0 0 1] 1 128 [] 0 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1

example : step Limits.default docBadNum (entryPositions docBadNum) [] false
    docBadNum.length .value ⟨0, 0, 0, [], 0, []⟩ =
      .halt (refAt docBadNum rBadNumber 1) ∧
    parseValueRev (ByteString.literal docBadNum) 0 128 [] 0 =
      .fail (.invalid (.badNumber 0)) := by
  have hbad : numGrammar
      ((docBadNum.drop 0).take
        (scalarEnd docBadNum 0 (epAt (entryPositions docBadNum) docBadNum.length 1) - 0)) =
        some 1 := by
    decide
  exact value_phase_number_refusal Limits.default docBadNum (entryPositions docBadNum) [] false
    docBadNum.length 0 0 0 [] [] 0 128 [] 0 1 rfl rfl (by decide) (by decide) (by decide) hbad

example : step Limits.default docOneA (entryPositions docOneA) [] false
    docOneA.length .value ⟨0, 0, 0, [], 0, []⟩ =
      .halt (refAt docOneA rBadNumber 1) ∧
    (∃ pv : ParsedRev 0,
      parseValueRev (ByteString.literal docOneA) 0 128 [] 0 = .done pv ∧
      pv.tokens = Token.number ⟨0, 1⟩ :: [] ∧
      pv.count = 0 + 1 ∧ pv.next = 1) := by
  have hbad : numGrammar
      ((docOneA.drop 0).take
        (scalarEnd docOneA 0 (epAt (entryPositions docOneA) docOneA.length 1) - 0)) =
        some 1 := by
    decide
  exact value_phase_number_grammar_refusal Limits.default docOneA (entryPositions docOneA) [] false
    docOneA.length 0 0 0 [] [] 0 128 [] 0 1 1 (by decide) (by decide) (by decide) hbad

example : 1 < docOneA.length ∧
    skipFrom (ByteString.literal docOneA) 1 = 1 ∧
    isWsB (atB docOneA 1) = false ∧
    ByteAtB (ByteString.literal docOneA) 1 0x2C = false ∧
    ByteAtB (ByteString.literal docOneA) 1 0x5D = false ∧
    ByteAtB (ByteString.literal docOneA) 1 0x7D = false :=
  number_divergence_boundary (bs := docOneA) (p := 0) (stop := 1) (by decide) (by decide)

example : step Limits.default docBadNum (entryPositions docBadNum) [] false docBadNum.length .value
    ⟨0, 0, 0, [], 0, []⟩ = .halt (refAt docBadNum rBadNumber 1) := by
  have hbad : numGrammar ((docBadNum.drop 0).take (scalarEnd docBadNum 0 2 - 0)) = some 1 := by decide
  exact step_value_number_bad Limits.default docBadNum (entryPositions docBadNum) [] false
    docBadNum.length 0 0 0 [] [] 0 2 1 rfl rfl (by decide) hbad

example : step Limits.default [0x22, 0x61, 0x22] (entryPositions [0x22, 0x61, 0x22]) [] false
    ([0x22, 0x61, 0x22]).length .value ⟨0, 0, 0, [], 0, []⟩ =
    .cont .stringValue ⟨1, 0, 0, [], 0, []⟩ := by
  exact (value_phase_string Limits.default [0x22, 0x61, 0x22]
    (entryPositions [0x22, 0x61, 0x22]) [] false ([0x22, 0x61, 0x22]).length 0 0 0 [] [] 0
    128 [] 0 rfl rfl (by decide) (by decide)).1

example : step Limits.default docBadLit (entryPositions docBadLit) [] false
    docBadLit.length .value ⟨0, 0, 0, [], 0, []⟩ =
    .halt (refAt docBadLit rBadLiteral 3) := by
  exact (value_phase_literal_refusal Limits.default docBadLit (entryPositions docBadLit) [] false
    docBadLit.length 0 0 0 [] [] 0 128 [] 0 [0x74, 0x72, 0x75, 0x65] 4 1 3 rfl rfl
    (by decide) (by decide) (by decide)).1

example : step Limits.default docUnexpected (entryPositions docUnexpected) [] false
    docUnexpected.length .value ⟨0, 0, 0, [], 0, []⟩ =
    .halt (refAt docUnexpected rUnexpectedByte 0) := by
  exact (value_phase_unexpected Limits.default docUnexpected (entryPositions docUnexpected) [] false
    docUnexpected.length 0 0 0 [] [] 0 128 [] 0 0x40 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1

example : step Limits.default docEmpty (entryPositions docEmpty) [] false
    docEmpty.length .value ⟨0, 0, 0, [], 0, []⟩ =
    .halt (refAt docEmpty rUnexpectedByte 0) := by
  exact (value_phase_unexpected_end Limits.default docEmpty (entryPositions docEmpty) [] false
    docEmpty.length 0 0 0 [] [] 0 128 [] 0 rfl rfl (by decide) (by decide)).1

example : step Limits.default docEmptyArr (entryPositions docEmptyArr) [] false
    docEmptyArr.length .value ⟨0, 128, 0, [], 0, []⟩ =
    .halt (.refused { status := statusDepthExceeded, reason := 0, offset := 0 }) := by
  exact (value_phase_depth_bracket Limits.default docEmptyArr (entryPositions docEmptyArr) [] false
    docEmptyArr.length 0 128 0 [] [] 0 0 [] 0 rfl rfl (by decide) (by decide) (by decide) rfl).1

example : step Limits.default docEmptyObj (entryPositions docEmptyObj) [] false
    docEmptyObj.length .value ⟨0, 128, 0, [], 0, []⟩ =
    .halt (.refused { status := statusDepthExceeded, reason := 0, offset := 0 }) := by
  exact (value_phase_depth_brace Limits.default docEmptyObj (entryPositions docEmptyObj) [] false
    docEmptyObj.length 0 128 0 [] [] 0 0 [] 0 rfl rfl (by decide) (by decide) (by decide) rfl).1

example : scalarEnd docNum 0 1 = scalarRunEnd docNum 0 :=
  scalarEnd_eq_scalarRunEnd (bs := docNum) (ep := entryPositions docNum) (n := docNum.length)
    (k := 0) (p := 0) (ip := 1) rfl rfl rfl rfl (by decide)

example : skipWsTo docNumWs 1 (skipFrom (ByteString.literal docNumWs) 1) =
    skipFrom (ByteString.literal docNumWs) 1 :=
  skipWsTo_skipFrom_eq (by decide)

example : scalarAt docNum 0 = true :=
  scalarAt_of_entryAt (bs := docNum) (i := 0) (by decide) (by decide) (by decide)

/-! ### Axiom dependencies -/

/-- info: 'LeanLLVM.Refinement.value_phase_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_number

/-- info: 'LeanLLVM.Refinement.value_phase_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_true

/-- info: 'LeanLLVM.Refinement.value_phase_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_false

/-- info: 'LeanLLVM.Refinement.value_phase_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_null

/-- info: 'LeanLLVM.Refinement.value_phase_open_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_open_bracket

/-- info: 'LeanLLVM.Refinement.value_phase_open_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_open_brace

/-- info: 'LeanLLVM.Refinement.value_phase_string' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_string

/-- info: 'LeanLLVM.Refinement.value_phase_empty_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_empty_array

/-- info: 'LeanLLVM.Refinement.value_phase_empty_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_empty_object

/-- info: 'LeanLLVM.Refinement.value_phase_number_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_number_refusal

/-- info: 'LeanLLVM.Refinement.value_phase_number_grammar_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_number_grammar_refusal

/-- info: 'LeanLLVM.Refinement.number_divergence_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms number_divergence_boundary

/-- info: 'LeanLLVM.Refinement.value_phase_literal_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_literal_refusal

/-- info: 'LeanLLVM.Refinement.value_phase_unexpected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_unexpected

/-- info: 'LeanLLVM.Refinement.value_phase_unexpected_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_unexpected_end

/-- info: 'LeanLLVM.Refinement.value_phase_depth_bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_depth_bracket

/-- info: 'LeanLLVM.Refinement.value_phase_depth_brace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_phase_depth_brace

/-- info: 'LeanLLVM.Refinement.scalarEnd_eq_scalarRunEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarEnd_eq_scalarRunEnd

/-- info: 'LeanLLVM.Refinement.skipWsTo_skipFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipWsTo_skipFrom_eq

/-- info: 'LeanLLVM.Refinement.scalarAt_of_entryAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarAt_of_entryAt

end LeanLLVM.Refinement
