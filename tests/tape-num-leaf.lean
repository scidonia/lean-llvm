import LeanLLVM.JSON.Refinement.JsonTapeNumLeaf

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### Fixtures -/

/-- `1` -/
def docNum : List UInt8 := [0x31]

/-- `01` -/
def docBadNum : List UInt8 := [0x30, 0x31]

/-- `1a` -/
def docOneA : List UInt8 := [0x31, 0x61]

/-- `1x` -/
def docOneX : List UInt8 := [0x31, 0x78]

/-- `-1.5e+2` -/
def docFull : List UInt8 := [0x2D, 0x31, 0x2E, 0x35, 0x65, 0x2B, 0x32]

/-! ### Computed values -/

#guard decide (numGrammar [0x31] = none)
#guard decide (numLexB (ByteString.literal [0x31]) = true)
#guard decide (numScan (ByteString.literal docNum) 0 = some 1)
#guard decide (scalarRunEnd docNum 0 = 1)

#guard decide (numGrammar [0x30, 0x31] = some 1)
#guard decide (numLexB (ByteString.literal [0x30, 0x31]) = false)
#guard decide (numScan (ByteString.literal docBadNum) 0 = none)

#guard decide (numGrammar [0x31, 0x61] = some 1)
#guard decide (numScan (ByteString.literal docOneA) 0 = some 1)
#guard decide (scalarRunEnd docOneA 0 = 2)
#guard decide (scalarAt docOneA 1 = true)

#guard decide (numGrammar [0x31, 0x78] = some 1)
#guard decide (numScan (ByteString.literal docOneX) 0 = some 1)
#guard decide ((numRunFrom (ByteString.literal docOneX) 0).length = 1)
#guard decide (scalarRunEnd docOneX 0 = 2)

#guard decide (numGrammar docFull = none)
#guard decide (numScan (ByteString.literal docFull) 0 = some 7)
#guard decide (numLexB (ByteString.literal docFull) = true)

/-! ### The construction -/

/-- The accepted number's `NumLeaf`, built from the grammar fact rather than
asserted. -/
theorem numLeaf_docNum : NumLeaf docNum 0 1 :=
  numLeaf_of_grammar (bs := docNum) (ep := entryPositions docNum) (n := 1) (k := 0)
    (p := 0) (ip := 1) rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example :
    step Limits.default docNum (entryPositions docNum) [] false docNum.length .value
      ⟨0, 0, 0, [], 0, []⟩ =
      .cont .afterValue ⟨1, 0, 0, [], 0, [recWord 9 0 1]⟩ := by
  exact (value_phase_number Limits.default docNum (entryPositions docNum) [] false
    docNum.length 0 0 0 [] [] 0 128 [] 0 1 rfl rfl (by decide) (by decide) (by decide)
    (by decide) numLeaf_docNum (by decide)).1

/-! ### The scanner-side standalones -/

example : numGrammar ((docNum.drop 0).take (1 - 0)) = none :=
  numScan_some_grammar_none (by decide)

example : ∃ ei : Nat, numGrammar ((docBadNum.drop 0).take
    (numRunFrom (ByteString.literal docBadNum) 0).length) = some ei :=
  numScan_none_grammar_some (by decide)

example : 0 + (numRunFrom (ByteString.literal docOneX) 0).length ≤
    scalarRunEnd docOneX 0 :=
  numRunFrom_le_scalarRunEnd (by decide) (by decide)

/-! ### The grammar-conditional boundary -/

example : ¬ NumLeaf docOneA 0 2 := no_numLeaf_oneA

example : ¬ (∀ stop : Nat, numScan (ByteString.literal docOneX) 0 = some stop →
    stop = scalarRunEnd docOneX 0) := span_needs_grammar

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.numGrammar_none_iff_numLexB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numGrammar_none_iff_numLexB

/-- info: 'LeanLLVM.Refinement.numGrammar_none_iff_rfcNumber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numGrammar_none_iff_rfcNumber

/-- info: 'LeanLLVM.Refinement.numScan_some_grammar_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numScan_some_grammar_none

/-- info: 'LeanLLVM.Refinement.numScan_none_grammar_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numScan_none_grammar_some

/-- info: 'LeanLLVM.Refinement.numRunFrom_le_scalarRunEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numRunFrom_le_scalarRunEnd

/-- info: 'LeanLLVM.Refinement.scalarRunEnd_le_numRunFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarRunEnd_le_numRunFrom

/-- info: 'LeanLLVM.Refinement.numLeaf_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numLeaf_span

/-- info: 'LeanLLVM.Refinement.numLeaf_of_grammar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms numLeaf_of_grammar

/-- info: 'LeanLLVM.Refinement.numGrammar_oneA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms numGrammar_oneA

/-- info: 'LeanLLVM.Refinement.no_numLeaf_oneA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms no_numLeaf_oneA

/-- info: 'LeanLLVM.Refinement.span_needs_grammar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms span_needs_grammar

end LeanLLVM.Refinement
