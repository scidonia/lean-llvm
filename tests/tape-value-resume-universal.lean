/-
The phase premise, universally: the gate's verdict and the run machinery.

This file is the evidence file for N5's `JsonTapeValueResumeUniversal` module.
It observes the module's landed claims on the documents the contract names:

* the gate's UTF-8 verdict is `Utf8Chars` for every staged document
  (`stage_ok_utf8Chars`), pinned alongside the structural lemma that supplies
  the whole-block case (`utf8Chars_of_validPrefix_tailComplete`);
* the fuel-free run's algebra — the iterate's trace, its rank accounting, and
  the recovery of `walkGo` from a bounded halt — with its `#print axioms`
  footprints;
* the witness documents, accepted and refused, with the two-case boundary
  observed rather than declared: the empty array `[0x5B, 0x5D]`, `[1]`, `[[1]]`
  and `{"a":[1]}` are accepted by the walk and by the reference document parse,
  while empty input, `1a`, `truex`, `[1,` and `{"a"` stage, are refused by the
  walk, and fail the reference document parse.  For `1a` and `truex` the reference
  *value prefix* is `.done` (at `next = 1` and `next = 4`), which is why the
  claim is about the document parse and not about a value-prefix success.

The six public theorems and the family induction are pinned by this file once
those declarations land; the pins here are the ones the landed declarations
carry.  Elaborated by `lake env lean tests/tape-value-resume-universal.lean`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValueResumeUniversal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

/-! ### The witness documents -/

/-- Empty input: staged, refused by the walk, and a document error. -/
def docEmptyInput : List UInt8 := []

/-- The empty array.  The contract's accepted `[]` row is this document, not
zero bytes. -/
def docEmptyArray : List UInt8 := [0x5B, 0x5D]

/-- One element. -/
def docOne : List UInt8 := [0x5B, 0x31, 0x5D]

/-- A nested array. -/
def docNested : List UInt8 := [0x5B, 0x5B, 0x31, 0x5D, 0x5D]

/-- An array inside an object, with a key and a colon. -/
def docObject : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x5D, 0x7D]

/-- A number followed by a scalar continuation: the value prefix parses, the
document does not. -/
def docOneA : List UInt8 := [0x31, 0x61]

/-- A literal followed by a scalar continuation: the value prefix parses, the
document does not. -/
def docTrueX : List UInt8 := [0x74, 0x72, 0x75, 0x65, 0x78]

/-- An array whose element tail is missing. -/
def docDangling : List UInt8 := [0x5B, 0x31, 0x2C]

/-- An object whose key is not followed by a colon. -/
def docBareKey : List UInt8 := [0x7B, 0x22, 0x61, 0x22]

/-! ### The gate stages every witness -/

#guard match stage Limits.default docEmptyInput with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docEmptyArray with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docOne with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docNested with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docObject with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docOneA with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docTrueX with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docDangling with
  | .ok _ => true
  | .error _ => false

#guard match stage Limits.default docBareKey with
  | .ok _ => true
  | .error _ => false

/-! ### The two cases, document by document -/

-- Accepted: the walk and the reference document parse both succeed.
#guard match producer Limits.default docEmptyArray,
    parseBytes Limits.default (ByteString.literal docEmptyArray) with
  | .ok _, .ok _ => true
  | _, _ => false

#guard match producer Limits.default docOne,
    parseBytes Limits.default (ByteString.literal docOne) with
  | .ok _, .ok _ => true
  | _, _ => false

#guard match producer Limits.default docNested,
    parseBytes Limits.default (ByteString.literal docNested) with
  | .ok _, .ok _ => true
  | _, _ => false

#guard match producer Limits.default docObject,
    parseBytes Limits.default (ByteString.literal docObject) with
  | .ok _, .ok _ => true
  | _, _ => false

-- Refused: the walk refuses and the reference document parse fails.
#guard match producer Limits.default docEmptyInput,
    parseBytes Limits.default (ByteString.literal docEmptyInput) with
  | .refused _, .error _ => true
  | _, _ => false

#guard match producer Limits.default docOneA,
    parseBytes Limits.default (ByteString.literal docOneA) with
  | .refused _, .error _ => true
  | _, _ => false

#guard match producer Limits.default docTrueX,
    parseBytes Limits.default (ByteString.literal docTrueX) with
  | .refused _, .error _ => true
  | _, _ => false

#guard match producer Limits.default docDangling,
    parseBytes Limits.default (ByteString.literal docDangling) with
  | .refused _, .error _ => true
  | _, _ => false

#guard match producer Limits.default docBareKey,
    parseBytes Limits.default (ByteString.literal docBareKey) with
  | .refused _, .error _ => true
  | _, _ => false

-- `1a` and `truex` separate "walk refuses" from "the value prefix fails": the
-- reference value prefix parses, at the byte after the scalar, and the document
-- still fails.  An implementation that claimed a value-prefix failure for these
-- documents would fail this pair.
#guard match parseValueRev (ByteString.literal docOneA)
    (skipFrom (ByteString.literal docOneA) 0) Limits.default.maxDepth [] 0 with
  | .done pv => decide (pv.next = 1)
  | .fail _ => false

#guard match parseValueRev (ByteString.literal docTrueX)
    (skipFrom (ByteString.literal docTrueX) 0) Limits.default.maxDepth [] 0 with
  | .done pv => decide (pv.next = 4)
  | .fail _ => false

/-! ### Axiom footprints: the run machinery -/

/-- info: 'LeanLLVM.Refinement.runPhase_cont' depends on axioms: [propext] -/
#guard_msgs in
#print axioms runPhase_cont

/-- info: 'LeanLLVM.Refinement.runPhase_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms runPhase_halt

/-- info: 'LeanLLVM.Refinement.walkGo_succ_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkGo_succ_eq

/-- info: 'LeanLLVM.Refinement.runTo_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms runTo_add

/-- info: 'LeanLLVM.Refinement.runTo_k_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runTo_k_le

/-- info: 'LeanLLVM.Refinement.walkGo_of_runTo_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkGo_of_runTo_halt

/-- info: 'LeanLLVM.Refinement.runTo_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runTo_rank

/- `Classical.choice` enters through the list-index extraction in the trace
lemma's `List.getElem?` reasoning, not through a choice of a witness. -/
/-- info: 'LeanLLVM.Refinement.runTo_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runTo_trace

/-! ### Axiom footprints: the gate -/

/-- info: 'LeanLLVM.Refinement.stage_ok_utf8Chars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_ok_utf8Chars

/-- info: 'LeanLLVM.Refinement.utf8Chars_of_validPrefix_tailComplete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Chars_of_validPrefix_tailComplete

/-- info: 'LeanLLVM.Refinement.kTailComplete_false_of_utf8PrefixOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms kTailComplete_false_of_utf8PrefixOf

/-- info: 'LeanLLVM.Refinement.stage_ok_kUtf8Verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_ok_kUtf8Verdict

/-- info: 'LeanLLVM.Refinement.stage_ok_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stage_ok_len

/-! ### Axiom footprints: the capacity bound -/

/-- info: 'LeanLLVM.Refinement.step_out_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_out_length_le

/-- info: 'LeanLLVM.Refinement.walkTrace_out_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkTrace_out_length_le

/-- info: 'LeanLLVM.Refinement.runTo_out_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runTo_out_length_le

/- `Classical.choice` enters through the staged-entry stream's list reasoning
(`entryPositions_pairwise`/`mem_entryPositions_iff`), not through a chosen
witness. -/
/-- info: 'LeanLLVM.Refinement.entryPositions_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entryPositions_length_le

/-! ### Axiom footprints: the scalar divergence glue and the outside invariant -/

/-- info: 'LeanLLVM.Refinement.numScan_some_of_grammar_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numScan_some_of_grammar_none

/-- info: 'LeanLLVM.Refinement.numScan_stop_lt_scalarRunEnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms numScan_stop_lt_scalarRunEnd

/-- info: 'LeanLLVM.Refinement.lit_divergence_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lit_divergence_boundary

/-- info: 'LeanLLVM.Refinement.outside_of_spaces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outside_of_spaces

/-- info: 'LeanLLVM.Refinement.outside_of_skipFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outside_of_skipFrom

/-- info: 'LeanLLVM.Refinement.classStep_quote_close' does not depend on any axioms -/
#guard_msgs in
#print axioms classStep_quote_close

/-- info: 'LeanLLVM.Refinement.outside_after_quote_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms outside_after_quote_close

end LeanLLVM.Refinement
