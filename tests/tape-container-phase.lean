/-
The container phase, on ten documents.

Each fixture is fixed by its bytes; the staging entry list and cursors are
checked against `entryPositions`/`epAt` by `#guard`, and the walk-side steps and
reference results are fixed by the `example` types, so the record tags and spans
are decided by the kernel.  The accepted fixtures also pair the producer with
`parseBytes` in one `#guard` each.  A `#guard` that does not hold stops
elaboration with a nonzero exit status.  Elaborated by
`lake env lean tests/tape-container-phase.lean`.

The fixtures exercise the body's terminal step.  The combined `∃ res` result and
the combined failure results in `arrayValue_close`, `arrayValue_halt`,
`arrayValue_endOfInput` and the `objectValue_*` analogues take
`hiT : iT = pv.next` and `hacc : pv.tokens = acc`, with `pv` fixed by `hfirst`
at the **first** value (or member) of the body, so the tail stopped at that
value's end and the result covers one element (or member); a later element's
close or refusal follows from the `∀ t` continuations under the whole-run
premise.
-/
import LeanLLVM.JSON.Refinement.JsonTapeContainerPhase

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The fixtures -/

/-- `[1]` -/
def docOne : List UInt8 := [0x5B, 0x31, 0x5D]

/-- `[1,2]` -/
def docComma : List UInt8 := [0x5B, 0x31, 0x2C, 0x32, 0x5D]

/-- `[1 2]` -/
def docHalt : List UInt8 := [0x5B, 0x31, 0x20, 0x32, 0x5D]

/-- `[1` -/
def docEnd : List UInt8 := [0x5B, 0x31]

/-- `{"a":1}` -/
def docObj : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]

/-- `{"a":1,"b":2}` -/
def docObjComma : List UInt8 :=
  [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x2C, 0x22, 0x62, 0x22, 0x3A, 0x32, 0x7D]

/-- `[@]` -/
def docElemRef : List UInt8 := [0x5B, 0x40, 0x5D]

/-- `{"a":1]` -/
def docObjHalt : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x5D]

/-- `{"a":@}` -/
def docObjElemRef : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x40, 0x7D]

/-- `{"a":1` -/
def docObjEnd : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31]

/-! ### The staged entry lists -/

#guard decide (entryPositions docOne = [0, 1, 2])
#guard decide (entryPositions docComma = [0, 1, 2, 3, 4])
#guard decide (entryPositions docHalt = [0, 1, 3, 4])
#guard decide (entryPositions docEnd = [0, 1])
#guard decide (entryPositions docObj = [0, 1, 3, 4, 5, 6])
#guard decide (entryPositions docObjComma = [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12])
#guard decide (entryPositions docElemRef = [0, 1, 2])
#guard decide (entryPositions docObjHalt = [0, 1, 3, 4, 5, 6])
#guard decide (entryPositions docObjElemRef = [0, 1, 3, 4, 5, 6])
#guard decide (entryPositions docObjEnd = [0, 1, 3, 4, 5])

#guard decide (epAt (entryPositions docOne) 3 0 = 0)
#guard decide (epAt (entryPositions docOne) 3 1 = 1)
#guard decide (epAt (entryPositions docOne) 3 2 = 2)
#guard decide (epAt (entryPositions docComma) 5 1 = 1)
#guard decide (epAt (entryPositions docComma) 5 2 = 2)
#guard decide (epAt (entryPositions docHalt) 5 2 = 3)
#guard decide (epAt (entryPositions docEnd) 2 2 = 2)
#guard decide (epAt (entryPositions docObj) 7 5 = 6)
#guard decide (epAt (entryPositions docObjComma) 13 5 = 6)
#guard decide (epAt (entryPositions docObjComma) 13 6 = 7)
#guard decide (epAt (entryPositions docObjComma) 13 7 = 9)
#guard decide (epAt (entryPositions docObjComma) 13 8 = 10)
#guard decide (epAt (entryPositions docObjComma) 13 9 = 11)
#guard decide (epAt (entryPositions docObjElemRef) 7 4 = 5)

#guard
  match producer Limits.default docOne,
      parseBytes Limits.default (ByteString.literal docOne) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

#guard
  match producer Limits.default docComma,
      parseBytes Limits.default (ByteString.literal docComma) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

#guard
  match producer Limits.default docObj,
      parseBytes Limits.default (ByteString.literal docObj) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

#guard
  match producer Limits.default docObjComma,
      parseBytes Limits.default (ByteString.literal docObjComma) with
  | .ok ws, .ok t => decide (t.tokens = ws.map recordToken)
  | _, _ => false

/-! ### Number leaves -/

theorem leafOne : NumLeaf docOne 1 2 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docOne) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafComma1 : NumLeaf docComma 1 2 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docComma) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafComma2 : NumLeaf docComma 3 4 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docComma) 3 = some 4 := by decide
    rw [h1] at h
    have hs : stop = 4 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafHalt1 : NumLeaf docHalt 1 3 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docHalt) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafEnd : NumLeaf docEnd 1 2 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docEnd) 1 = some 2 := by decide
    rw [h1] at h
    have hs : stop = 2 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafObj : NumLeaf docObj 5 6 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docObj) 5 = some 6 := by decide
    rw [h1] at h
    have hs : stop = 6 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafObjComma1 : NumLeaf docObjComma 5 6 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docObjComma) 5 = some 6 := by decide
    rw [h1] at h
    have hs : stop = 6 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafObjComma2 : NumLeaf docObjComma 11 12 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docObjComma) 11 = some 12 := by decide
    rw [h1] at h
    have hs : stop = 12 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafObjHalt : NumLeaf docObjHalt 5 6 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docObjHalt) 5 = some 6 := by decide
    rw [h1] at h
    have hs : stop = 6 := (Option.some.inj h).symm
    subst hs
    decide

theorem leafObjEnd : NumLeaf docObjEnd 5 6 where
  lexeme := by decide
  span := by
    intro stop h
    have h1 : numScan (ByteString.literal docObjEnd) 5 = some 6 := by decide
    rw [h1] at h
    have hs : stop = 6 := (Option.some.inj h).symm
    subst hs
    decide

/-! ### Named tokens and records -/

def openTok (p : Nat) : Token := .punct .openBracket ⟨p, p + 1⟩
def closeBracketTok (p : Nat) : Token := .punct .closeBracket ⟨p, p + 1⟩
def closeBraceTok (p : Nat) : Token := .punct .closeBrace ⟨p, p + 1⟩
def commaTok (p : Nat) : Token := .punct .comma ⟨p, p + 1⟩
def colonTok (p : Nat) : Token := .punct .colon ⟨p, p + 1⟩
def openBraceTok (p : Nat) : Token := .punct .openBrace ⟨p, p + 1⟩

def numTok1 : Token := .number ⟨1, 2⟩
def numTok2 : Token := .number ⟨3, 4⟩
def numTokObj : Token := .number ⟨5, 6⟩
def numTokB : Token := .number ⟨11, 12⟩

def openRec : UInt64 := recWord 0 0 1
def numRec1 : UInt64 := recWord 9 1 2
def numRecObj : UInt64 := recWord 9 5 6
def numRecB : UInt64 := recWord 9 11 12
def commaRecA : UInt64 := recWord 4 6 7
def colonRecObj : UInt64 := recWord 5 4 5
def keyRecObj : UInt64 := recWord 10 1 4
def keyRecB : UInt64 := recWord 10 7 10
def colonRecB : UInt64 := recWord 5 10 11
def openRecObj : UInt64 := recWord 2 0 1

/-! ### Named keys and parsed values -/

def keyObj : KeyRev 1 := ⟨.string ⟨1, 4⟩, 4, by decide⟩
def keyObjComma : KeyRev 7 := ⟨.string ⟨7, 10⟩, 10, by decide⟩
def keyObjElemRef : KeyRev 1 := ⟨.string ⟨1, 4⟩, 4, by decide⟩

def pvOne : ParsedRev 1 := ⟨[numTok1, openTok 0], 2, 2, by decide⟩
def pvComma2 : ParsedRev 3 := ⟨[numTok2, commaTok 2, numTok1, openTok 0], 4, 4, by decide⟩
def pvObj : ParsedRev 5 :=
  ⟨[numTokObj, colonTok 4, keyObj.token, openBraceTok 0], 4, 6, by decide⟩
def pvObjCommaB : ParsedRev 11 :=
  ⟨[numTokB, colonTok 10, keyObjComma.token, commaTok 6], 4, 12, by decide⟩

/-- Structures with the same data are equal (the carried proof is irrelevant). -/
theorem pv_ext {i : Nat} {pv q : ParsedRev i}
    (ht : pv.tokens = q.tokens) (hc : pv.count = q.count) (hn : pv.next = q.next) :
    pv = q := by
  cases pv
  cases q
  simp_all

/-! ### The reference values -/

theorem parseValueRev_pvOne_docOne :
    parseValueRev (ByteString.literal docOne) 1 128 [openTok 0] 1 = .done pvOne := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docOne) (i := 1) (depth := 128)
      (acc := [openTok 0]) (accCount := 1) (stop := 2) (b := 0x31)
      (by decide) (by decide) (by decide)
  have hpveq : pv = pvOne := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

theorem parseValueRev_pvOne_docComma :
    parseValueRev (ByteString.literal docComma) 1 128 [openTok 0] 1 = .done pvOne := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docComma) (i := 1) (depth := 128)
      (acc := [openTok 0]) (accCount := 1) (stop := 2) (b := 0x31)
      (by decide) (by decide) (by decide)
  have hpveq : pv = pvOne := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

/-- The second element's reference value on `[1,2]`. -/
theorem parseValueRev_pvComma2 :
    parseValueRev (ByteString.literal docComma) 3 128
        [commaTok 2, numTok1, openTok 0] 3 = .done pvComma2 := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docComma) (i := 3) (depth := 128)
      (acc := [commaTok 2, numTok1, openTok 0]) (accCount := 3) (stop := 4) (b := 0x32)
      (by decide) (by decide) (by decide)
  have hpveq : pv = pvComma2 := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

theorem parseValueRev_pvOne_docHalt :
    parseValueRev (ByteString.literal docHalt) 1 127 [openTok 0] 1 = .done pvOne := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docHalt) (i := 1) (depth := 127)
      (acc := [openTok 0]) (accCount := 1) (stop := 2) (b := 0x31)
      (by decide) (by decide) (by decide)
  have hpveq : pv = pvOne := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

theorem parseValueRev_pvOne_docEnd :
    parseValueRev (ByteString.literal docEnd) 1 127 [openTok 0] 1 = .done pvOne := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docEnd) (i := 1) (depth := 127)
      (acc := [openTok 0]) (accCount := 1) (stop := 2) (b := 0x31)
      (by decide) (by decide) (by decide)
  have hpveq : pv = pvOne := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

theorem parseValueRev_pvObj :
    parseValueRev (ByteString.literal docObj) 5 128
        [colonTok 4, keyObj.token, openBraceTok 0] 3 = .done pvObj := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docObj) (i := 5) (depth := 128)
      (acc := [colonTok 4, keyObj.token, openBraceTok 0]) (accCount := 3) (stop := 6)
      (b := 0x31) (by decide) (by decide) (by decide)
  have hpveq : pv = pvObj := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

theorem parseValueRev_pvObjCommaB :
    parseValueRev (ByteString.literal docObjComma) 11 128
        [colonTok 10, keyObjComma.token, commaTok 6] 3 = .done pvObjCommaB := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docObjComma) (i := 11) (depth := 128)
      (acc := [colonTok 10, keyObjComma.token, commaTok 6]) (accCount := 3) (stop := 12)
      (b := 0x32) (by decide) (by decide) (by decide)
  have hpveq : pv = pvObjCommaB :=
    pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

/-- The same value in `{"a":1]`. -/
theorem parseValueRev_pvObjHalt :
    parseValueRev (ByteString.literal docObjHalt) 5 128
        [colonTok 4, keyObj.token, openBraceTok 0] 3 = .done pvObj := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docObjHalt) (i := 5) (depth := 128)
      (acc := [colonTok 4, keyObj.token, openBraceTok 0]) (accCount := 3) (stop := 6)
      (b := 0x31) (by decide) (by decide) (by decide)
  have hpveq : pv = pvObj := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

/-- The same value in `{"a":1`. -/
theorem parseValueRev_pvObjEnd :
    parseValueRev (ByteString.literal docObjEnd) 5 128
        [colonTok 4, keyObj.token, openBraceTok 0] 3 = .done pvObj := by
  obtain ⟨pv, hdone, ht, hc, hn⟩ :=
    parseValueRev_number (bsL := ByteString.literal docObjEnd) (i := 5) (depth := 128)
      (acc := [colonTok 4, keyObj.token, openBraceTok 0]) (accCount := 3) (stop := 6)
      (b := 0x31) (by decide) (by decide) (by decide)
  have hpveq : pv = pvObj := pv_ext (by rw [ht]; rfl) (by rw [hc]; rfl) (by rw [hn]; rfl)
  rw [hpveq] at hdone
  exact hdone

/-! ### The keys parse -/

theorem parseKeyRev_docObj :
    parseKeyRev (ByteString.literal docObj) 1 = .done keyObj := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObj)[1]? = some 0x22) hne

theorem parseKeyRev_docObjComma :
    parseKeyRev (ByteString.literal docObjComma) 7 = .done keyObjComma := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObjComma)[7]? = some 0x22) hne

theorem parseKeyRev_docObjElemRef :
    parseKeyRev (ByteString.literal docObjElemRef) 1 = .done keyObjElemRef := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObjElemRef)[1]? = some 0x22) hne

theorem parseKeyRev_docObjHalt :
    parseKeyRev (ByteString.literal docObjHalt) 1 = .done keyObj := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObjHalt)[1]? = some 0x22) hne

theorem parseKeyRev_docObjEnd :
    parseKeyRev (ByteString.literal docObjEnd) 1 = .done keyObj := by
  rw [parseKeyRev.eq_def]
  split
  · split
    · rename_i heq
      cases heq
    · rename_i heq
      cases heq
      rfl
  · rename_i hne
    exact absurd (by decide : (ByteString.literal docObjEnd)[1]? = some 0x22) hne

/-! ### C1/C4 — a completed element value resumes the after-value invariant -/

example : ArrayTailResume docOne (entryPositions docOne) 3 2 2
    [numRec1, openRec] [numTok1, openTok 0] 2 := by
  have hwalk := (value_phase_number Limits.default docOne (entryPositions docOne) [] false 3
    1 1 1 [] [openRec] 1 128 [openTok 0] 1 2 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafOne (by decide)).1
  have hval : ValueStepResume Limits.default docOne (entryPositions docOne) [] false 3 1
      1 1 [] 1 [openRec] 128 [openTok 0] 1 pvOne numRec1 := by
    refine ⟨hwalk, parseValueRev_pvOne_docOne, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  have hres : ArrayTailResume docOne (entryPositions docOne) 3 1 1 [openRec] [openTok 0] 1 :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact valueTail_resume Limits.default docOne (entryPositions docOne) [] false 3 1 1 1 []
    1 [openRec] 1 128 [openTok 0] 1 pvOne numRec1 hres hval

example : ArrayTailResume docComma (entryPositions docComma) 5 2 2
    [numRec1, openRec] [numTok1, openTok 0] 2 := by
  have hwalk := (value_phase_number Limits.default docComma (entryPositions docComma) [] false
    5 1 1 1 [] [openRec] 1 128 [openTok 0] 1 2 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafComma1 (by decide)).1
  have hval : ValueStepResume Limits.default docComma (entryPositions docComma) [] false 5 1
      1 1 [] 1 [openRec] 128 [openTok 0] 1 pvOne numRec1 := by
    refine ⟨hwalk, parseValueRev_pvOne_docComma, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  have hres : ArrayTailResume docComma (entryPositions docComma) 5 1 1 [openRec] [openTok 0] 1 :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact valueTail_resume Limits.default docComma (entryPositions docComma) [] false 5 1 1 1 []
    1 [openRec] 1 128 [openTok 0] 1 pvOne numRec1 hres hval

/-! ### C5 — the array recursion step -/

example : ArrayTailResume docComma (entryPositions docComma) 5 2 2
    [numRec1, openRec] [numTok1, openTok 0] 2 := by
  have hwalk := (value_phase_number Limits.default docComma (entryPositions docComma) [] false
    5 1 1 1 [] [openRec] 1 128 [openTok 0] 1 2 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafComma1 (by decide)).1
  have hval : ValueStepResume Limits.default docComma (entryPositions docComma) [] false 5 1
      1 1 [] 1 [openRec] 128 [openTok 0] 1 pvOne numRec1 := by
    refine ⟨hwalk, parseValueRev_pvOne_docComma, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  have hres : ArrayTailResume docComma (entryPositions docComma) 5 1 1 [openRec] [openTok 0] 1 :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (arrayTail_comma_of_value Limits.default docComma (entryPositions docComma) [] false 5 1
    1 1 [] 1 [openRec] 1 128 [openTok 0] 1 pvOne numRec1 rfl (by decide) hres hval
    (by decide) (by decide) (by decide)).1

/-- The comma step into the next element, at the after-value state. -/
example : step Limits.default docComma (entryPositions docComma) [] false 5 .afterValue
    ⟨2, 1, 1, [], 2, [numRec1, openRec]⟩ =
    .cont .value ⟨3, 1, 1, [], 2, [recWord 4 2 3, numRec1, openRec]⟩ := by
  have hwalk := (value_phase_number Limits.default docComma (entryPositions docComma) [] false
    5 1 1 1 [] [openRec] 1 128 [openTok 0] 1 2 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafComma1 (by decide)).1
  have hval : ValueStepResume Limits.default docComma (entryPositions docComma) [] false 5 1
      1 1 [] 1 [openRec] 128 [openTok 0] 1 pvOne numRec1 := by
    refine ⟨hwalk, parseValueRev_pvOne_docComma, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  exact (arrayTail_comma_of_value Limits.default docComma (entryPositions docComma) [] false 5 1
    1 1 [] 1 [openRec] 1 128 [openTok 0] 1 pvOne numRec1 rfl (by decide)
    ⟨by decide, by decide, by decide, rfl⟩ hval (by decide) (by decide) (by decide)).2.1

/-- The branch's reference tail: the `∀ t` conjunct of `arrayTail_comma_of_value`. -/
example : ∃ pv2 : ParsedRev (skipFrom (ByteString.literal docComma)
      (skipFrom (ByteString.literal docComma) pvOne.next + 1)),
    parseValueRev (ByteString.literal docComma)
        (skipFrom (ByteString.literal docComma)
          (skipFrom (ByteString.literal docComma) pvOne.next + 1)) 128
        (Token.punct Punct.comma ⟨skipFrom (ByteString.literal docComma) pvOne.next,
          skipFrom (ByteString.literal docComma) pvOne.next + 1⟩ :: pvOne.tokens)
        (pvOne.count + 1) = .done pv2 ∧
      pv2.tokens = [numTok2, commaTok 2, numTok1, openTok 0] ∧
      pv2.count = 4 ∧ pv2.next = 4 := by
  obtain ⟨t, ht⟩ : ∃ t : ArrayTailRev 2,
      parseElemsTailRev (ByteString.literal docComma) 2 128 pvOne.tokens pvOne.count =
        .done t := by
    obtain ⟨t0, ht0, htok0, hcnt0, hnext0⟩ :=
      parseElemsTailRev_stop_done (ByteString.literal docComma) 4 128 pvComma2.tokens
        pvComma2.count (by decide)
    exact ⟨_, parseElemsTailRev_comma_done (ByteString.literal docComma) 2 128 pvOne.tokens
      pvOne.count (by decide) pvComma2 t0 parseValueRev_pvComma2 ht0⟩
  have hwalk := (value_phase_number Limits.default docComma (entryPositions docComma) [] false
    5 1 1 1 [] [openRec] 1 128 [openTok 0] 1 2 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafComma1 (by decide)).1
  have hval : ValueStepResume Limits.default docComma (entryPositions docComma) [] false 5 1
      1 1 [] 1 [openRec] 128 [openTok 0] 1 pvOne numRec1 := by
    refine ⟨hwalk, parseValueRev_pvOne_docComma, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  have hres : ArrayTailResume docComma (entryPositions docComma) 5 1 1 [openRec] [openTok 0] 1 :=
    ⟨by decide, by decide, by decide, rfl⟩
  obtain ⟨pv2, t0, hpv2, ht0, htok, hcnt, hnext⟩ :=
    (arrayTail_comma_of_value Limits.default docComma (entryPositions docComma) [] false 5 1
      1 1 [] 1 [openRec] 1 128 [openTok 0] 1 pvOne numRec1 rfl (by decide) hres hval
      (by decide) (by decide) (by decide)).2.2.2 t ht
  obtain ⟨pv', hpv', htok', hcnt', hnext'⟩ :=
    parseValueRev_number (bsL := ByteString.literal docComma)
      (i := skipFrom (ByteString.literal docComma)
        (skipFrom (ByteString.literal docComma) pvOne.next + 1)) (depth := 128)
      (acc := Token.punct Punct.comma ⟨skipFrom (ByteString.literal docComma) pvOne.next,
        skipFrom (ByteString.literal docComma) pvOne.next + 1⟩ :: pvOne.tokens)
      (accCount := pvOne.count + 1) (stop := 4) (b := 0x32)
      (by decide) (by decide) (by decide)
  have heq : pv2 = pv' := by
    have h : Step.done pv2 = Step.done pv' := by rw [← hpv2, hpv']
    cases h
    rfl
  subst pv2
  refine ⟨pv', hpv', ?_, ?_, ?_⟩
  · rw [htok'] <;> decide
  · rw [hcnt'] <;> decide
  · rw [hnext'] <;> decide

/-! ### C2/C9 — an element's value refusal -/

example : parseValueRev (ByteString.literal docElemRef) 0 128 [] 0 =
    .fail (.invalid (.unexpectedByte 1 0x40)) := by
  have hval : ValueRefusalAt Limits.default docElemRef (entryPositions docElemRef) [] false
      3 1 1 1 [] 1 [] 127 [openTok 0] 1
      (refAt docElemRef rUnexpectedByte 1) (.invalid (.unexpectedByte 1 0x40)) := by
    have h1 := value_phase_unexpected Limits.default docElemRef (entryPositions docElemRef) []
      false 3 1 1 1 [] [openRec] 1 127 [openTok 0] 1 0x40 rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨h1.1, h1.2⟩
  exact arrayValue_elementRefusal (l := Limits.default) (bs := docElemRef)
    (ep := entryPositions docElemRef) (xp := []) (hi := false) (n := 3) (k := 1) (sp := 1)
    (frame := 1) (stk := []) (p := 1) (out := []) (depth := 128) (acc := [openTok 0])
    (accCount := 1) (o := refAt docElemRef rUnexpectedByte 1)
    (e := .invalid (.unexpectedByte 1 0x40)) (op := 0) (acc₀ := []) (accCount₀ := 0)
    (hval := hval) (hop := by decide) (hdepth := by decide) (hnotClose := by decide)
    (hacc := rfl) (hcount := rfl) (hfirst := by decide)

/-- The walk's refusal word, observed separately from the reference's. -/
example : step Limits.default docElemRef (entryPositions docElemRef) [] false 3
    .value ⟨1, 1, 1, [], 1, [openRec]⟩ = .halt (refAt docElemRef rUnexpectedByte 1) :=
  (value_phase_unexpected Limits.default docElemRef (entryPositions docElemRef) [] false 3 1 1
    1 [] [openRec] 1 127 [openTok 0] 1 0x40 rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1

/-! ### C7 — the array tail-byte refusal -/

example : parseValueRev (ByteString.literal docHalt) 0 128 [] 0 =
    .fail (.invalid (.expectedCloseBracket 3)) := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseElemsTailRev_stop_done (ByteString.literal docHalt) 2 127 pvOne.tokens pvOne.count
      (by decide)
  have hres : ArrayTailResume docHalt (entryPositions docHalt) 5 2 2
      [numRec1, openRec] pvOne.tokens pvOne.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (arrayValue_halt (l := Limits.default) (bs := docHalt) (ep := entryPositions docHalt)
    (xp := []) (hi := false) (n := 5) (k := 2) (sp := 1) (frame := 1) (stk := []) (p := 3)
    (out := [numRec1, openRec]) (iT := 2) (depth := 128) (acc := pvOne.tokens)
    (accCount := pvOne.count) (op := 0) (acc₀ := []) (accCount₀ := 0) (pv := pvOne) (t := t)
    (hep := rfl) (hlen := by decide) (hres := hres) (hsp := by decide) (hframe := by decide)
    (hopen := by decide) (hcomma := by decide) (hop := by decide) (hdepth := by decide)
    (hnotClose := by decide) (hfirst := parseValueRev_pvOne_docHalt) (htail := htail)
    (hiT := by decide) (hacc := rfl) (hcount := rfl)).2.2.2.2.2

/-- The walk's refusal word, observed separately from the reference's. -/
example : step Limits.default docHalt (entryPositions docHalt) [] false 5 .afterValue
    ⟨2, 1, 1, [], 3, [numRec1, openRec]⟩ = .halt (refAt docHalt rExpectedComma 3) :=
  step_afterValue_array_halt Limits.default docHalt (entryPositions docHalt) [] false 5 2 1 1
    [] 3 [numRec1, openRec] (by decide) (by decide) (by decide) (by decide)

/-! ### C8 — the array end-of-input refusal -/

example : step Limits.default docEnd (entryPositions docEnd) [] false 2 .afterValue
    ⟨2, 1, 1, [], 2, [numRec1, openRec]⟩ = .halt (refAt docEnd rExpectedComma 2) :=
  step_afterValue_array_halt Limits.default docEnd (entryPositions docEnd) [] false 2 2 1 1
    [] 2 [numRec1, openRec] (by decide) (by decide) (by decide) (by decide)

/-- The reference's refusal word, observed separately from the walk's. -/
example : parseValueRev (ByteString.literal docEnd) 0 128 [] 0 =
    .fail (.invalid (.expectedCloseBracket 2)) := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseElemsTailRev_stop_done (ByteString.literal docEnd) 2 127 pvOne.tokens pvOne.count
      (by decide)
  have hres : ArrayTailResume docEnd (entryPositions docEnd) 2 2 2
      [numRec1, openRec] pvOne.tokens pvOne.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (arrayValue_endOfInput (l := Limits.default) (bs := docEnd)
    (ep := entryPositions docEnd) (xp := []) (hi := false) (n := 2) (k := 2) (sp := 1)
    (frame := 1) (stk := []) (p := 2) (out := [numRec1, openRec]) (iT := 2) (depth := 128)
    (acc := pvOne.tokens) (accCount := pvOne.count) (op := 0) (acc₀ := []) (accCount₀ := 0)
    (pv := pvOne) (t := t) (hep := rfl) (hlen := by decide) (hres := hres)
    (hsp := by decide) (hframe := by decide) (hge := by decide) (hop := by decide)
    (hdepth := by decide) (hnotClose := by decide) (hfirst := parseValueRev_pvOne_docEnd)
    (htail := htail) (hiT := by decide) (hacc := rfl) (hcount := rfl)).2.2.2.2.2

/-! ### C3/C10 — the object member continuation -/

example : MemberKeyResume Limits.default docObjComma (entryPositions docObjComma) [] false 13
    7 1 0 [] 7 [] keyObjComma keyRecB := by
  refine ⟨?_, parseKeyRev_docObjComma, by decide, by decide⟩
  unfold step
  simp only [ite_eq_right (by decide : ¬ (epAt (entryPositions docObjComma) 13 7) ≥ 13)]
  simp [walkBody, bodyEscapes]
  decide

example : step Limits.default docObjComma (entryPositions docObjComma) [] false 13
    .afterValue ⟨5, 1, 0, [], 6, []⟩ = .cont .objKey ⟨6, 1, 0, [], 6, [commaRecA]⟩ := by
  have hkey : MemberKeyResume Limits.default docObjComma (entryPositions docObjComma) [] false
      13 7 1 0 [] 7 [commaRecA] keyObjComma keyRecB := by
    refine ⟨?_, parseKeyRev_docObjComma, by decide, by decide⟩
    unfold step
    simp only [ite_eq_right (by decide : ¬ (epAt (entryPositions docObjComma) 13 7) ≥ 13)]
    simp [walkBody, bodyEscapes]
    decide
  have hwalk := (value_phase_number Limits.default docObjComma (entryPositions docObjComma) []
    false 13 9 1 0 [] (colonRecB :: keyRecB :: commaRecA :: []) 11 128
    [colonTok 10, keyObjComma.token, commaTok 6] 3 12 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafObjComma2 (by decide)).1
  have hval : ValueStepResume Limits.default docObjComma (entryPositions docObjComma) [] false
      13 9 1 0 [] 10 (colonRecB :: keyRecB :: commaRecA :: []) 128
      [colonTok 10, keyObjComma.token, commaTok 6] 3 pvObjCommaB numRecB := by
    refine ⟨?_, parseValueRev_pvObjCommaB, ?_, ?_, ?_⟩
    · rw [step_value_p_irrel Limits.default docObjComma (entryPositions docObjComma) [] false
        13 9 1 0 [] 10 11 (colonRecB :: keyRecB :: commaRecA :: [])]
      exact hwalk
    · decide
    · decide
    · decide
  exact (objectMember_resume Limits.default docObjComma (entryPositions docObjComma) [] false
    13 5 1 [] 6 [] 6 128 [] 0 keyObjComma keyRecB pvObjCommaB numRecB rfl (by decide)
    ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) hkey (by decide) hval).1

/-- The member tail's own reference continuation. -/
example : ∃ pv2 : ParsedRev (skipFrom (ByteString.literal docObjComma)
      (skipFrom (ByteString.literal docObjComma) keyObjComma.next + 1)),
    parseValueRev (ByteString.literal docObjComma)
        (skipFrom (ByteString.literal docObjComma)
          (skipFrom (ByteString.literal docObjComma) keyObjComma.next + 1)) 128
        (Token.punct Punct.colon ⟨skipFrom (ByteString.literal docObjComma) keyObjComma.next,
          skipFrom (ByteString.literal docObjComma) keyObjComma.next + 1⟩ ::
          keyObjComma.token ::
          Token.punct Punct.comma ⟨skipFrom (ByteString.literal docObjComma) 6,
            skipFrom (ByteString.literal docObjComma) 6 + 1⟩ :: [])
        3 = .done pv2 ∧
      pv2.tokens = [numTokB, colonTok 10, keyObjComma.token, commaTok 6] ∧
      pv2.count = 4 ∧ pv2.next = 12 := by
  obtain ⟨t, ht⟩ : ∃ t : ObjectTailRev 6,
      parseMembersTailRev (ByteString.literal docObjComma) 6 128 [] 0 = .done t := by
    obtain ⟨t0, ht0, htok0, hcnt0, hnext0⟩ :=
      parseMembersTailRev_stop_done (ByteString.literal docObjComma) 12 128 pvObjCommaB.tokens
        pvObjCommaB.count (by decide)
    exact ⟨_, parseMembersTailRev_comma_done (ByteString.literal docObjComma) 6 128 [] 0
      (by decide) keyObjComma pvObjCommaB t0 parseKeyRev_docObjComma (by decide)
      parseValueRev_pvObjCommaB ht0⟩
  have hkey : MemberKeyResume Limits.default docObjComma (entryPositions docObjComma) [] false
      13 7 1 0 [] 7 [commaRecA] keyObjComma keyRecB := by
    refine ⟨?_, parseKeyRev_docObjComma, by decide, by decide⟩
    unfold step
    simp only [ite_eq_right (by decide : ¬ (epAt (entryPositions docObjComma) 13 7) ≥ 13)]
    simp [walkBody, bodyEscapes]
    decide
  have hwalk := (value_phase_number Limits.default docObjComma (entryPositions docObjComma) []
    false 13 9 1 0 [] (colonRecB :: keyRecB :: commaRecA :: []) 11 128
    [colonTok 10, keyObjComma.token, commaTok 6] 3 12 rfl rfl (by decide) (by decide)
    (by decide) (by decide) leafObjComma2 (by decide)).1
  have hval : ValueStepResume Limits.default docObjComma (entryPositions docObjComma) [] false
      13 9 1 0 [] 10 (colonRecB :: keyRecB :: commaRecA :: []) 128
      [colonTok 10, keyObjComma.token, commaTok 6] 3 pvObjCommaB numRecB := by
    refine ⟨?_, parseValueRev_pvObjCommaB, ?_, ?_, ?_⟩
    · rw [step_value_p_irrel Limits.default docObjComma (entryPositions docObjComma) [] false
        13 9 1 0 [] 10 11 (colonRecB :: keyRecB :: commaRecA :: [])]
      exact hwalk
    · decide
    · decide
    · decide
  obtain ⟨pv2, t0, hk, hcol, hpv2, ht0, htok, hcnt, hnext⟩ :=
    (objectMember_resume Limits.default docObjComma (entryPositions docObjComma) [] false
      13 5 1 [] 6 [] 6 128 [] 0 keyObjComma keyRecB pvObjCommaB numRecB rfl (by decide)
      ⟨by decide, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide) hkey (by decide)
      hval).2.2.2.2.2.2.2.2 t ht
  obtain ⟨pv', hpv', htok', hcnt', hnext'⟩ :=
    parseValueRev_number (bsL := ByteString.literal docObjComma)
      (i := skipFrom (ByteString.literal docObjComma)
        (skipFrom (ByteString.literal docObjComma) keyObjComma.next + 1)) (depth := 128)
      (acc := Token.punct Punct.colon ⟨skipFrom (ByteString.literal docObjComma) keyObjComma.next,
        skipFrom (ByteString.literal docObjComma) keyObjComma.next + 1⟩ ::
        keyObjComma.token ::
        Token.punct Punct.comma ⟨skipFrom (ByteString.literal docObjComma) 6,
          skipFrom (ByteString.literal docObjComma) 6 + 1⟩ :: [])
      (accCount := 3) (stop := 12) (b := 0x32) (by decide) (by decide) (by decide)
  have heq : pv2 = pv' := by
    have h : Step.done pv2 = Step.done pv' := by rw [← hpv2, hpv']
    cases h
    rfl
  subst pv2
  refine ⟨pv', hpv', ?_, ?_, ?_⟩
  · rw [htok'] <;> decide
  · rw [hcnt'] <;> decide
  · rw [hnext'] <;> decide

/-! ### C6 — the array close -/

example : step Limits.default docOne (entryPositions docOne) [] false 3 .afterValue
    ⟨2, 1, 1, [], 1, [numRec1, openRec]⟩ =
    .cont .closeArr ⟨3, 1, 1, [], 2, [recWord 1 2 3, numRec1, openRec]⟩ := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseElemsTailRev_stop_done (ByteString.literal docOne) 2 128 pvOne.tokens pvOne.count
      (by decide)
  have hres : ArrayTailResume docOne (entryPositions docOne) 3 2 2
      [numRec1, openRec] pvOne.tokens pvOne.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (arrayValue_close (l := Limits.default) (bs := docOne) (ep := entryPositions docOne)
    (xp := []) (hi := false) (n := 3) (k := 2) (sp := 1) (frame := 1) (stk := []) (p := 1)
    (out := [numRec1, openRec]) (iT := 2) (depth := 129) (acc := pvOne.tokens)
    (accCount := pvOne.count) (op := 0) (acc₀ := []) (accCount₀ := 0) (pv := pvOne) (t := t)
    (hep := rfl) (hlen := by decide) (hres := hres) (hsp := by decide) (hframe := by decide)
    (hbyte := by decide) (hop := by decide) (hdepth := by decide) (hnotClose := by decide)
    (hfirst := parseValueRev_pvOne_docOne) (htail := htail) (hiT := by decide)
    (hacc := rfl) (hcount := rfl)).1

/-- The enclosing value parse completed by the close. -/
example : ∃ res : ParsedRev 0,
    parseValueRev (ByteString.literal docOne) 0 129 [] 0 = .done res ∧
      res.tokens = [closeBracketTok 2, numTok1, openTok 0] ∧
      res.count = 3 ∧ res.next = 3 := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseElemsTailRev_stop_done (ByteString.literal docOne) 2 128 pvOne.tokens pvOne.count
      (by decide)
  have hres : ArrayTailResume docOne (entryPositions docOne) 3 2 2
      [numRec1, openRec] pvOne.tokens pvOne.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  obtain ⟨res, hdone, htoks, hresCnt, hresNext⟩ :=
    (arrayValue_close (l := Limits.default) (bs := docOne) (ep := entryPositions docOne)
      (xp := []) (hi := false) (n := 3) (k := 2) (sp := 1) (frame := 1) (stk := []) (p := 1)
      (out := [numRec1, openRec]) (iT := 2) (depth := 129) (acc := pvOne.tokens)
      (accCount := pvOne.count) (op := 0) (acc₀ := []) (accCount₀ := 0) (pv := pvOne) (t := t)
      (hep := rfl) (hlen := by decide) (hres := hres) (hsp := by decide) (hframe := by decide)
      (hbyte := by decide) (hop := by decide) (hdepth := by decide) (hnotClose := by decide)
      (hfirst := parseValueRev_pvOne_docOne) (htail := htail) (hiT := by decide)
      (hacc := rfl) (hcount := rfl)).2.2.2.2.2.2.2.1
  refine ⟨res, hdone, ?_, ?_, ?_⟩
  · rw [htoks, htok]; decide
  · rw [hresCnt, hcnt]; decide
  · rw [hresNext]; decide

/-! ### C11 — the object close -/

example : step Limits.default docObj (entryPositions docObj) [] false 7 .afterValue
    ⟨5, 1, 0, [], 6, [numRecObj, colonRecObj, keyRecObj, openRecObj]⟩ =
    .cont .closeObj
      ⟨6, 1, 0, [], 6, [recWord 3 6 7, numRecObj, colonRecObj, keyRecObj, openRecObj]⟩ := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseMembersTailRev_stop_done (ByteString.literal docObj) 6 128 pvObj.tokens pvObj.count
      (by decide)
  have hres : ArrayTailResume docObj (entryPositions docObj) 7 5 6
      [numRecObj, colonRecObj, keyRecObj, openRecObj] pvObj.tokens pvObj.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (objectValue_close (l := Limits.default) (bs := docObj) (ep := entryPositions docObj)
    (xp := []) (hi := false) (n := 7) (k := 5) (sp := 1) (stk := []) (p := 6)
    (out := [numRecObj, colonRecObj, keyRecObj, openRecObj]) (iT := 6) (depth := 129)
    (acc := pvObj.tokens) (accCount := pvObj.count) (op := 0) (acc₀ := []) (accCount₀ := 0)
    (key := keyObj) (pv := pvObj) (t := t) (hep := rfl) (hlen := by decide) (hres := hres)
    (hsp := by decide) (hbyte := by decide) (hop := by decide) (hdepth := by decide)
    (hnotClose := by decide) (hkey := parseKeyRev_docObj) (hcolon := by decide)
    (hfirst := parseValueRev_pvObj) (htail := htail) (hiT := by decide)
    (hacc := rfl) (hcount := rfl)).1

/-- The enclosing object value parse completed by the close. -/
example : ∃ res : ParsedRev 0,
    parseValueRev (ByteString.literal docObj) 0 129 [] 0 = .done res ∧
      res.tokens = [closeBraceTok 6, numTokObj, colonTok 4, keyObj.token, openBraceTok 0] ∧
      res.count = 5 ∧ res.next = 7 := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseMembersTailRev_stop_done (ByteString.literal docObj) 6 128 pvObj.tokens pvObj.count
      (by decide)
  have hres : ArrayTailResume docObj (entryPositions docObj) 7 5 6
      [numRecObj, colonRecObj, keyRecObj, openRecObj] pvObj.tokens pvObj.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  obtain ⟨res, hdone, htoks, hresCnt, hresNext⟩ :=
    (objectValue_close (l := Limits.default) (bs := docObj) (ep := entryPositions docObj)
      (xp := []) (hi := false) (n := 7) (k := 5) (sp := 1) (stk := []) (p := 6)
      (out := [numRecObj, colonRecObj, keyRecObj, openRecObj]) (iT := 6) (depth := 129)
      (acc := pvObj.tokens) (accCount := pvObj.count) (op := 0) (acc₀ := []) (accCount₀ := 0)
      (key := keyObj) (pv := pvObj) (t := t) (hep := rfl) (hlen := by decide) (hres := hres)
      (hsp := by decide) (hbyte := by decide) (hop := by decide) (hdepth := by decide)
      (hnotClose := by decide) (hkey := parseKeyRev_docObj) (hcolon := by decide)
      (hfirst := parseValueRev_pvObj) (htail := htail) (hiT := by decide)
      (hacc := rfl) (hcount := rfl)).2.2.2.2.2.2.2.1
  refine ⟨res, hdone, ?_, ?_, ?_⟩
  · rw [htoks, htok]; decide
  · rw [hresCnt, hcnt]; decide
  · rw [hresNext]; decide

/-! ### C12 — the object tail-byte refusal -/

example : step Limits.default docObjHalt (entryPositions docObjHalt) [] false 7 .afterValue
    ⟨5, 1, 0, [], 6, [numRecObj, colonRecObj, keyRecObj, openRecObj]⟩ =
    .halt (refAt docObjHalt rExpectedComma 6) :=
  step_afterValue_object_halt Limits.default docObjHalt (entryPositions docObjHalt) [] false 7
    5 1 0 [] 6 [numRecObj, colonRecObj, keyRecObj, openRecObj] (by decide) rfl
    (by decide) (by decide)

/-- The reference's refusal word, observed separately from the walk's. -/
example : parseValueRev (ByteString.literal docObjHalt) 0 129 [] 0 =
    .fail (.invalid (.expectedCloseBrace 6)) := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseMembersTailRev_stop_done (ByteString.literal docObjHalt) 6 128 pvObj.tokens
      pvObj.count (by decide)
  have hres : ArrayTailResume docObjHalt (entryPositions docObjHalt) 7 5 6
      [numRecObj, colonRecObj, keyRecObj, openRecObj] pvObj.tokens pvObj.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (objectValue_halt (l := Limits.default) (bs := docObjHalt)
    (ep := entryPositions docObjHalt) (xp := []) (hi := false) (n := 7) (k := 5) (sp := 1)
    (stk := []) (p := 6) (out := [numRecObj, colonRecObj, keyRecObj, openRecObj]) (iT := 6)
    (depth := 129) (acc := pvObj.tokens) (accCount := pvObj.count) (op := 0) (acc₀ := [])
    (accCount₀ := 0) (key := keyObj) (pv := pvObj) (t := t) (hep := rfl) (hlen := by decide)
    (hres := hres) (hsp := by decide) (hclose := by decide) (hcomma := by decide)
    (hop := by decide) (hdepth := by decide) (hnotClose := by decide)
    (hkey := parseKeyRev_docObjHalt) (hcolon := by decide) (hfirst := parseValueRev_pvObjHalt)
    (htail := htail) (hiT := by decide) (hacc := rfl) (hcount := rfl)).2.2.2.2.2

/-! ### C13 — the object end-of-input refusal -/

example : step Limits.default docObjEnd (entryPositions docObjEnd) [] false 6 .afterValue
    ⟨5, 1, 0, [], 6, [numRecObj, colonRecObj, keyRecObj, openRecObj]⟩ =
    .halt (refAt docObjEnd rExpectedComma 6) :=
  step_afterValue_object_halt Limits.default docObjEnd (entryPositions docObjEnd) [] false 6
    5 1 0 [] 6 [numRecObj, colonRecObj, keyRecObj, openRecObj] (by decide) rfl
    (by decide) (by decide)

/-- The reference's refusal word, observed separately from the walk's. -/
example : parseValueRev (ByteString.literal docObjEnd) 0 129 [] 0 =
    .fail (.invalid (.expectedCloseBrace 6)) := by
  obtain ⟨t, htail, htok, hcnt, htnext⟩ :=
    parseMembersTailRev_stop_done (ByteString.literal docObjEnd) 6 128 pvObj.tokens
      pvObj.count (by decide)
  have hres : ArrayTailResume docObjEnd (entryPositions docObjEnd) 6 5 6
      [numRecObj, colonRecObj, keyRecObj, openRecObj] pvObj.tokens pvObj.count :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact (objectValue_endOfInput (l := Limits.default) (bs := docObjEnd)
    (ep := entryPositions docObjEnd) (xp := []) (hi := false) (n := 6) (k := 5) (sp := 1)
    (stk := []) (p := 6) (out := [numRecObj, colonRecObj, keyRecObj, openRecObj]) (iT := 6)
    (depth := 129) (acc := pvObj.tokens) (accCount := pvObj.count) (op := 0) (acc₀ := [])
    (accCount₀ := 0) (key := keyObj) (pv := pvObj) (t := t) (hep := rfl) (hlen := by decide)
    (hres := hres) (hsp := by decide) (hge := by decide) (hop := by decide)
    (hdepth := by decide) (hnotClose := by decide) (hkey := parseKeyRev_docObjEnd)
    (hcolon := by decide) (hfirst := parseValueRev_pvObjEnd) (htail := htail)
    (hiT := by decide) (hacc := rfl) (hcount := rfl)).2.2.2.2.2

/-! ### C14 — a member value's refusal -/

example : parseValueRev (ByteString.literal docObjElemRef) 0 128 [] 0 =
    .fail (.invalid (.unexpectedByte 5 0x40)) := by
  have hval : ValueRefusalAt Limits.default docObjElemRef (entryPositions docObjElemRef) []
      false 7 4 1 0 [] 5 [] 127 [colonTok 4, keyObjElemRef.token, openBraceTok 0] 3
      (refAt docObjElemRef rUnexpectedByte 5) (.invalid (.unexpectedByte 5 0x40)) := by
    have h1 := value_phase_unexpected Limits.default docObjElemRef (entryPositions docObjElemRef)
      [] false 7 4 1 0 [] [] 5 127
      [colonTok 4, keyObjElemRef.token, openBraceTok 0] 3 0x40 rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨h1.1, h1.2⟩
  exact objectValue_elementRefusal (l := Limits.default) (bs := docObjElemRef)
    (ep := entryPositions docObjElemRef) (xp := []) (hi := false) (n := 7) (k := 4) (sp := 1)
    (frame := 0) (stk := []) (p := 5) (out := []) (depth := 128) (acc := [colonTok 4,
    keyObjElemRef.token, openBraceTok 0]) (accCount := 3) (o := refAt docObjElemRef rUnexpectedByte 5)
    (e := .invalid (.unexpectedByte 5 0x40)) (op := 0) (acc₀ := []) (accCount₀ := 0)
    (key := keyObjElemRef) (hval := hval) (hop := by decide) (hdepth := by decide)
    (hnotClose := by decide) (hkey := parseKeyRev_docObjElemRef) (hcolon := by decide)
    (hacc := rfl) (hcount := rfl) (hfirst := by decide)

example : step Limits.default docObjElemRef (entryPositions docObjElemRef) [] false 7
    .value ⟨4, 1, 0, [], 5, [colonRecObj, keyRecObj, openRecObj]⟩ =
    .halt (refAt docObjElemRef rUnexpectedByte 5) :=
  (value_phase_unexpected Limits.default docObjElemRef (entryPositions docObjElemRef) [] false
    7 4 1 0 [] [colonRecObj, keyRecObj, openRecObj] 5 127
    [colonTok 4, keyObjElemRef.token, openBraceTok 0] 3 0x40 rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1

/-! ### Axiom dependencies -/

/-- info: 'LeanLLVM.Refinement.ValueStepResume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ValueStepResume

/-- info: 'LeanLLVM.Refinement.ValueRefusalAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ValueRefusalAt

/-- info: 'LeanLLVM.Refinement.MemberKeyResume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MemberKeyResume

/-- info: 'LeanLLVM.Refinement.step_value_p_irrel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_value_p_irrel

/-- info: 'LeanLLVM.Refinement.step_afterValue_p_irrel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_afterValue_p_irrel

/-- info: 'LeanLLVM.Refinement.step_arrFirst_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_arrFirst_value

/-- info: 'LeanLLVM.Refinement.step_objFirst_key' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_objFirst_key

/-- info: 'LeanLLVM.Refinement.step_objKey_quote' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_objKey_quote

/-- info: 'LeanLLVM.Refinement.step_expectColon' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms step_expectColon

/-- info: 'LeanLLVM.Refinement.recordToken_recWord_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recordToken_recWord_colon

/-- info: 'LeanLLVM.Refinement.parseValueRev_array_nonempty_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_array_nonempty_done

/-- info: 'LeanLLVM.Refinement.parseValueRev_array_nonempty_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_array_nonempty_fail

/-- info: 'LeanLLVM.Refinement.parseValueRev_object_nonempty_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_object_nonempty_done

/-- info: 'LeanLLVM.Refinement.parseValueRev_object_nonempty_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_object_nonempty_fail

/-- info: 'LeanLLVM.Refinement.parseValueRev_array_first_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_array_first_fail

/-- info: 'LeanLLVM.Refinement.parseValueRev_array_tail_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_array_tail_fail

/-- info: 'LeanLLVM.Refinement.parseValueRev_object_value_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_object_value_fail

/-- info: 'LeanLLVM.Refinement.parseValueRev_object_tail_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseValueRev_object_tail_fail

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_stop_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseElemsTailRev_stop_done

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_stop_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMembersTailRev_stop_done

/-- info: 'LeanLLVM.Refinement.parseElemsTailRev_comma_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseElemsTailRev_comma_fail

/-- info: 'LeanLLVM.Refinement.parseMembersTailRev_comma_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMembersTailRev_comma_fail

/-- info: 'LeanLLVM.Refinement.valueTail_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTail_resume

/-- info: 'LeanLLVM.Refinement.arrayTail_comma_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrayTail_comma_of_value

/-- info: 'LeanLLVM.Refinement.arrayValue_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrayValue_close

/-- info: 'LeanLLVM.Refinement.arrayValue_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrayValue_halt

/-- info: 'LeanLLVM.Refinement.arrayValue_endOfInput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrayValue_endOfInput

/-- info: 'LeanLLVM.Refinement.arrayValue_elementRefusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arrayValue_elementRefusal

/-- info: 'LeanLLVM.Refinement.objectMember_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objectMember_resume

/-- info: 'LeanLLVM.Refinement.objectValue_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objectValue_close

/-- info: 'LeanLLVM.Refinement.objectValue_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objectValue_halt

/-- info: 'LeanLLVM.Refinement.objectValue_endOfInput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objectValue_endOfInput

/-- info: 'LeanLLVM.Refinement.objectValue_elementRefusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms objectValue_elementRefusal

end LeanLLVM.Refinement
