import LeanLLVM.JSON.Refinement.JsonTapeStagingAlignment

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR

/-! ### The fixtures -/

/-- `[1, 2]` -/
def docComma : List UInt8 := [0x5B, 0x31, 0x2C, 0x20, 0x32, 0x5D]

/-- `"a\"b"` -/
def docEsc : List UInt8 := [0x22, 0x61, 0x5C, 0x22, 0x62, 0x22]

/-- `"é"` in UTF-8 -/
def docUtf8 : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]

/-- `"\u00e9"` -/
def docUEsc : List UInt8 := [0x22, 0x5C, 0x75, 0x30, 0x30, 0x65, 0x39, 0x22]

/-- `{ "a" : 1 }` -/
def docObj : List UInt8 := [0x7B, 0x20, 0x22, 0x61, 0x22, 0x20, 0x3A, 0x20, 0x31, 0x20, 0x7D]

/-- `[null,true]` -/
def docLit : List UInt8 := [0x5B, 0x6E, 0x75, 0x6C, 0x6C, 0x2C, 0x74, 0x72, 0x75, 0x65, 0x5D]

/-- A 63-byte document: `[` and 61 spaces and `]`. -/
def doc63 : List UInt8 := 0x5B :: List.replicate 61 0x20 ++ [0x5D]

/-- A 70-byte document crossing a block boundary: the scalar `11` straddles it. -/
def doc70 : List UInt8 :=
  0x5B :: List.replicate 62 0x20 ++ [0x31, 0x31] ++ List.replicate 4 0x20 ++ [0x5D]

/-- A value with a trailing space. -/
def docTrail : List UInt8 := [0x5B, 0x31, 0x5D, 0x20]

/-- `1\"`: an escaped quote after a scalar backslash. -/
def doc1Esc : List UInt8 := [0x31, 0x5C, 0x22]

/-- A leading-whitespace document: space then `[1]`. -/
def docLead : List UInt8 := [0x20, 0x5B, 0x31, 0x5D]

/-- `"a" 1`: a closing quote followed by whitespace and a scalar token. -/
def docCloseNext : List UInt8 := [0x22, 0x61, 0x22, 0x20, 0x31]

/-! ### The entry streams -/

#guard decide (entryPositions docComma = [0, 1, 2, 4, 5])
#guard decide (entryPositions docEsc = [0, 5])
#guard decide (entryPositions docUtf8 = [0, 3])
#guard decide (entryPositions docUEsc = [0, 7])
#guard decide (entryPositions docObj = [0, 2, 4, 6, 8, 10])
#guard decide (entryPositions docLit = [0, 1, 5, 6, 10])
#guard decide (entryPositions doc63 = [0, 62])
#guard decide (entryPositions doc70 = [0, 63, 69])
#guard decide (doc63.length = 63)
#guard decide (doc70.length = 70)

/-! The clamp is load-bearing: the padding lane past each document is a scalar start. -/
#guard decide (entryAt doc63 63 = true)
#guard decide (entryAt doc70 70 = true)
#guard decide (entryAt doc70 64 = false)

/-! ### The entry stream on each fixture -/

example : entryPositions docComma = (List.range docComma.length).filter (entryAt docComma) :=
  entryPositions_eq_filter docComma

example : 4 ∈ entryPositions docComma ↔ 4 < docComma.length ∧ entryAt docComma 4 = true :=
  mem_entryPositions_iff docComma 4

example : (entryPositions docComma).Pairwise (· < ·) := entryPositions_pairwise docComma

example : epAt (entryPositions docComma) docComma.length 3 =
    (entryPositions docComma)[3]'(by decide) :=
  epAt_of_lt_length docComma (by decide)

example : epAt (entryPositions docComma) docComma.length 1 =
    nextEntryAfter docComma (epAt (entryPositions docComma) docComma.length 0) :=
  epAt_succ_eq_nextEntryAfter docComma 0 (by decide)

example : epAt (entryPositions docComma) docComma.length 2 = 2 := by decide
example : nextEntryAfter docComma 1 = 2 := by decide

/-! ### The delimiter boundary -/

example : epAt (entryPositions docComma) docComma.length 3 =
    skipFrom (ByteString.literal docComma) 3 :=
  epAt_succ_of_delim docComma 2 2 (by decide) (by decide)

example : nextEntryAfter docComma 2 = skipFrom (ByteString.literal docComma) 3 :=
  nextEntryAfter_eq_skipFrom_of_delim docComma 2 (by decide) (by decide) (by decide)

#guard decide (epAt (entryPositions docComma) docComma.length 3 = 4)
#guard decide (skipFrom (ByteString.literal docComma) 3 = 4)
#guard decide (epAt (entryPositions docObj) docObj.length 2 = 4)

/-! ### The closing-quote boundary -/

example : epAt (entryPositions docEsc) docEsc.length 2 =
    skipFrom (ByteString.literal docEsc) 6 :=
  epAt_succ_of_quoteClose docEsc 1 5 (by decide) (by decide) (by decide)

example : nextEntryAfter docEsc 5 = skipFrom (ByteString.literal docEsc) 6 :=
  nextEntryAfter_eq_skipFrom_of_quoteClose docEsc 5 (by decide) (by decide) (by decide) (by decide)

#guard decide (epAt (entryPositions docEsc) docEsc.length 2 = 6)
#guard decide (epAt (entryPositions docObj) docObj.length 3 = 6)
#guard decide (epAt (entryPositions docUEsc) docUEsc.length 1 = 7)

/-! ### The opening-quote boundary -/

example :
    let q := epAt (entryPositions docEsc) docEsc.length 1;
    0 < q ∧ (∀ j, 0 < j → j < q → entryAt docEsc j = false) ∧
      (q = docEsc.length ∨
        (IsQuoteB (alignByte docEsc q) = true ∧ entryAt docEsc q = true ∧
          (alignCarry docEsc q).inside = true)) :=
  epAt_succ_of_quoteOpen docEsc 0 0 (by decide) (by decide) (by decide)

example :
    let q := nextEntryAfter docEsc 0;
    0 < q ∧ (∀ j, 0 < j → j < q → entryAt docEsc j = false) ∧
      (q = docEsc.length ∨
        (IsQuoteB (alignByte docEsc q) = true ∧ entryAt docEsc q = true ∧
          (alignCarry docEsc q).inside = true)) :=
  nextEntryAfter_eq_of_quoteOpen docEsc 0 (by decide) (by decide) (by decide) (by decide)

#guard decide (epAt (entryPositions docEsc) docEsc.length 1 = 5)
#guard decide (epAt (entryPositions docUtf8) docUtf8.length 1 = 3)
#guard decide (epAt (entryPositions docUEsc) docUEsc.length 1 = 7)

/-! ### The scalar boundary -/

example : epAt (entryPositions docLit) docLit.length 2 =
    firstEntryFrom docLit (scalarRunEnd docLit 1) :=
  epAt_succ_of_scalar docLit 1 1 (by decide) (by decide)

example : epAt (entryPositions docLit) docLit.length 2 =
    skipFrom (ByteString.literal docLit) (scalarRunEnd docLit 1) :=
  epAt_succ_of_scalar_skipFrom docLit 1 1 (by decide) (by decide)

example : nextEntryAfter docLit 1 = firstEntryFrom docLit (scalarRunEnd docLit 1) :=
  nextEntryAfter_eq_firstEntryFrom_of_scalar docLit 1 (by decide) (by decide)

#guard decide (scalarRunEnd docLit 1 = 5)
#guard decide (epAt (entryPositions docLit) docLit.length 2 = 5)
#guard decide (skipFrom (ByteString.literal docLit) 5 = 5)
#guard decide (epAt (entryPositions docComma) docComma.length 2 = 2)
#guard decide (skipFrom (ByteString.literal docComma) 2 = 2)

/-- `1\"` is a positive escaped-quote instance: the escaped quote at 2 is scalar, so
the run ends at 3, and the walk's successor is `firstEntryFrom 3 = 3`. The skip from
the mistaken index 2 is `2`, which is not the run end. -/
example : scalarAt doc1Esc 0 = true ∧ scalarAt doc1Esc 1 = true ∧
    scalarAt doc1Esc 2 = true := by decide

example : scalarRunEnd doc1Esc 0 = 3 := by decide
#guard decide (entryPositions doc1Esc = [0])
#guard decide (epAt (entryPositions doc1Esc) doc1Esc.length 1 = 3)
#guard decide (skipFrom (ByteString.literal doc1Esc) 3 = 3)
#guard decide (skipFrom (ByteString.literal doc1Esc) 2 = 2)

example : epAt (entryPositions doc1Esc) doc1Esc.length 1 =
    firstEntryFrom doc1Esc (scalarRunEnd doc1Esc 0) :=
  epAt_succ_of_scalar doc1Esc 0 0 (by decide) (by decide)

example : epAt (entryPositions doc1Esc) doc1Esc.length 1 =
    skipFrom (ByteString.literal doc1Esc) (scalarRunEnd doc1Esc 0) :=
  epAt_succ_of_scalar_skipFrom doc1Esc 0 0 (by decide) (by decide)

/-! ### The start of the input -/

#guard decide (entryPositions docLead = [1, 2, 3])
#guard decide (entryAt docLead 0 = false)
#guard decide (epAt (entryPositions docLead) docLead.length 0 = 1)
#guard decide (skipFrom (ByteString.literal docLead) 0 = 1)
#guard decide (epAt (entryPositions docEsc) docEsc.length 0 = 0)
#guard decide (skipFrom (ByteString.literal docEsc) 0 = 0)
#guard decide (epAt (entryPositions docUtf8) docUtf8.length 0 = 0)
#guard decide (skipFrom (ByteString.literal docUtf8) 0 = 0)

example : epAt (entryPositions docLead) docLead.length 0 =
    skipFrom (ByteString.literal docLead) 0 :=
  epAt_zero_eq_skipFrom_zero docLead

example : epAt (entryPositions docEsc) docEsc.length 0 =
    skipFrom (ByteString.literal docEsc) 0 :=
  epAt_zero_eq_skipFrom_zero docEsc

example : epAt (entryPositions docUtf8) docUtf8.length 0 =
    skipFrom (ByteString.literal docUtf8) 0 :=
  epAt_zero_eq_skipFrom_zero docUtf8

/-! ### A closing quote followed by another token -/

#guard decide (entryPositions docCloseNext = [0, 2, 4])
#guard decide (IsQuoteB (alignByte docCloseNext 2) = true ∧
  (alignCarry docCloseNext 2).inside = true)
#guard decide (scalarAt docCloseNext 4 = true)
#guard decide (scalarRunEnd docCloseNext 4 = 5)
#guard decide (epAt (entryPositions docCloseNext) docCloseNext.length 2 = 4)
#guard decide (skipFrom (ByteString.literal docCloseNext) 3 = 4)
#guard decide (epAt (entryPositions docCloseNext) docCloseNext.length 3 = 5)
#guard decide (skipFrom (ByteString.literal docCloseNext) 5 = 5)

example : epAt (entryPositions docCloseNext) docCloseNext.length 2 =
    skipFrom (ByteString.literal docCloseNext) 3 :=
  epAt_succ_of_quoteClose docCloseNext 1 2 (by decide) (by decide) (by decide)

example : epAt (entryPositions docCloseNext) docCloseNext.length 3 =
    skipFrom (ByteString.literal docCloseNext) (scalarRunEnd docCloseNext 4) :=
  epAt_succ_of_scalar_skipFrom docCloseNext 2 4 (by decide) (by decide)

/-! ### The end of the input -/

example : epAt (entryPositions docComma) docComma.length 5 = docComma.length ↔
    (entryPositions docComma).length ≤ 5 :=
  epAt_eq_length_iff docComma 5

example : ¬ (epAt (entryPositions docComma) docComma.length 0 = docComma.length) := by decide

example : skipFrom (ByteString.literal docTrail) 3 = docTrail.length ↔
    SpaceAt (ByteString.literal docTrail) 3 docTrail.length :=
  skipFrom_literal_eq_length_iff docTrail 3 (by decide)

example : skipFrom (ByteString.literal docComma) docComma.length = docComma.length :=
  skipFrom_literal_length docComma

#guard decide (epAt (entryPositions docComma) docComma.length 5 = 6)
#guard decide (epAt (entryPositions docComma) docComma.length 0 = 0)
#guard decide (skipFrom (ByteString.literal docTrail) 3 = 4)
#guard decide (skipFrom (ByteString.literal docComma) 2 = 2)

/-! ### The axiom pins -/

/-- info: 'LeanLLVM.Refinement.epAt_zero_eq_skipFrom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_zero_eq_skipFrom_zero

/-- info: 'LeanLLVM.Refinement.entryPositions_eq_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryPositions_eq_filter

/-- info: 'LeanLLVM.Refinement.mem_entryPositions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_entryPositions_iff

/-- info: 'LeanLLVM.Refinement.entryPositions_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryPositions_pairwise

/-- info: 'LeanLLVM.Refinement.epAt_of_lt_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_of_lt_length

/-- info: 'LeanLLVM.Refinement.epAt_succ_eq_nextEntryAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_eq_nextEntryAfter

/-- info: 'LeanLLVM.Refinement.epAt_succ_of_delim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_of_delim

/-- info: 'LeanLLVM.Refinement.epAt_succ_of_quoteClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_of_quoteClose

/-- info: 'LeanLLVM.Refinement.epAt_succ_of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_of_scalar

/-- info: 'LeanLLVM.Refinement.epAt_succ_of_scalar_skipFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_of_scalar_skipFrom

/-- info: 'LeanLLVM.Refinement.epAt_succ_of_quoteOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_succ_of_quoteOpen

/-- info: 'LeanLLVM.Refinement.epAt_eq_length_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epAt_eq_length_iff

/-- info: 'LeanLLVM.Refinement.skipFrom_literal_eq_length_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipFrom_literal_eq_length_iff

/-- info: 'LeanLLVM.Refinement.skipFrom_literal_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipFrom_literal_length

/-- info: 'LeanLLVM.Refinement.nextEntryAfter_eq_skipFrom_of_delim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nextEntryAfter_eq_skipFrom_of_delim

/-- info: 'LeanLLVM.Refinement.nextEntryAfter_eq_skipFrom_of_quoteClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nextEntryAfter_eq_skipFrom_of_quoteClose

/-- info: 'LeanLLVM.Refinement.nextEntryAfter_eq_firstEntryFrom_of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nextEntryAfter_eq_firstEntryFrom_of_scalar

/-- info: 'LeanLLVM.Refinement.nextEntryAfter_eq_of_quoteOpen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nextEntryAfter_eq_of_quoteOpen

end LeanLLVM.Refinement
