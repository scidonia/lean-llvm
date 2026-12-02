import LeanLLVM.JSON.Refinement.JsonTapeStringPhase

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The fixtures -/

/-- `"ab"` -/
def docPlain : List UInt8 := [0x22, 0x61, 0x62, 0x22]

/-- `"a\"b"` -/
def docEscQuote : List UInt8 := [0x22, 0x61, 0x5C, 0x22, 0x62, 0x22]

/-- `"a\\b"` -/
def docEscBack : List UInt8 := [0x22, 0x61, 0x5C, 0x5C, 0x62, 0x22]

/-- `"\u0041"` -/
def docUchar : List UInt8 :=
  [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]

/-- `"\uD83D\uDE00"` -/
def docPair : List UInt8 :=
  [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44, 0x45, 0x30, 0x30, 0x22]

/-- `"\q"` -/
def docBadEsc : List UInt8 := [0x22, 0x5C, 0x71, 0x22]

/-- `"\uD800"` -/
def docLoneSur : List UInt8 := [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]

/-- `"\u0001"` as a raw control byte -/
def docCtl : List UInt8 := [0x22, 0x01, 0x22]

/-- `"a\` — a trailing backslash -/
def docTrunc : List UInt8 := [0x22, 0x61, 0x5C]

/-- `{"a":1}` -/
def docObj : List UInt8 := [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]


/-- The stop-only observation of the reference body scan. -/
def scanStop (bs : Bytes) (i off : Nat) : Except ScanError Nat :=
  match scanCharsEnd bs i off with
  | .error e => .error e
  | .ok p => .ok p.2.val

/-- An all-ASCII byte list is a string of complete UTF-8 characters. -/
theorem utf8Chars_literal_of_ascii' (l : List UInt8)
    (h : ∀ x ∈ l, x.toNat < 0x80) : Utf8Chars (ByteString.literal l) := by
  induction l with
  | nil => exact Utf8Spans.nil _
  | cons b bs ih =>
      rw [ByteString.literal_cons]
      refine Utf8Spans.char (Utf8Char.one (b := b) (rest := ByteString.literal bs) ?_)
        (ih (fun x hx => h x (by simp [hx])))
      exact h b (by simp)

/-! ### Computed values -/

#guard decide (epAt (entryPositions docPlain) docPlain.length 1 = 3)
#guard decide (bodyEscapes (stagedEscapes docPlain) 0 3 = bodyPositions (stringBody docPlain 0 3))
#guard (match walkBody docPlain (stagedEscapes docPlain) (anyHi docPlain) 0 3 with | .ok _ => true | _ => false)
#guard (match scanStop (ByteString.literal docPlain) 1 0 with | .ok 4 => true | _ => false)
#guard decide (stagedEscapes docPlain = [])

#guard decide (epAt (entryPositions docEscQuote) docEscQuote.length 1 = 5)
#guard decide
  (bodyEscapes (stagedEscapes docEscQuote) 0 5 = bodyPositions (stringBody docEscQuote 0 5))
#guard (match walkBody docEscQuote (stagedEscapes docEscQuote) (anyHi docEscQuote) 0 5 with | .ok _ => true | _ => false)
#guard (match scanStop (ByteString.literal docEscQuote) 1 0 with | .ok 6 => true | _ => false)
#guard decide (stagedEscapes docEscQuote = [2])

#guard decide (epAt (entryPositions docEscBack) docEscBack.length 1 = 5)
#guard decide
  (bodyEscapes (stagedEscapes docEscBack) 0 5 = bodyPositions (stringBody docEscBack 0 5))
#guard (match walkBody docEscBack (stagedEscapes docEscBack) (anyHi docEscBack) 0 5 with | .ok _ => true | _ => false)
#guard (match scanStop (ByteString.literal docEscBack) 1 0 with | .ok 6 => true | _ => false)
#guard decide (stagedEscapes docEscBack = [2])

#guard decide (epAt (entryPositions docUchar) docUchar.length 1 = 7)
#guard decide
  (bodyEscapes (stagedEscapes docUchar) 0 7 = bodyPositions (stringBody docUchar 0 7))
#guard (match walkBody docUchar (stagedEscapes docUchar) (anyHi docUchar) 0 7 with | .ok _ => true | _ => false)
#guard (match scanStop (ByteString.literal docUchar) 1 0 with | .ok 8 => true | _ => false)
#guard decide (stagedEscapes docUchar = [1])

#guard decide (epAt (entryPositions docPair) docPair.length 1 = 13)
#guard decide
  (bodyEscapes (stagedEscapes docPair) 0 13 = bodyPositions (stringBody docPair 0 13))
#guard (match walkBody docPair (stagedEscapes docPair) (anyHi docPair) 0 13 with | .ok _ => true | _ => false)
#guard (match scanStop (ByteString.literal docPair) 1 0 with | .ok 14 => true | _ => false)
#guard decide (stagedEscapes docPair = [1, 7])

#guard decide (epAt (entryPositions docBadEsc) docBadEsc.length 1 = 3)
#guard (match walkBody docBadEsc (stagedEscapes docBadEsc) (anyHi docBadEsc) 0 3 with
   | .error r => r.reason == rBadEscape
   | .ok _ => false)
#guard (match scanStop (ByteString.literal docBadEsc) 1 0 with | .error (.badEscape 0) => true | _ => false)

#guard decide (epAt (entryPositions docLoneSur) docLoneSur.length 1 = 7)
#guard (match walkBody docLoneSur (stagedEscapes docLoneSur) (anyHi docLoneSur) 0 7 with
   | .error r => r.reason == rUnpairedSurrogate
   | .ok _ => false)
#guard (match scanStop (ByteString.literal docLoneSur) 1 0 with
  | .error (.unpairedSurrogate 0) => true | _ => false)

#guard decide (epAt (entryPositions docCtl) docCtl.length 1 = 2)
#guard (match walkBody docCtl (stagedEscapes docCtl) (anyHi docCtl) 0 2 with
   | .error r => r.reason == rControlCharacter
   | .ok _ => false)
#guard (match scanStop (ByteString.literal docCtl) 1 0 with
  | .error (.controlCharacter 0) => true | _ => false)

#guard decide (epAt (entryPositions docTrunc) docTrunc.length 1 = docTrunc.length)
#guard (match scanStop (ByteString.literal docTrunc) 1 0 with | .error .ended => true | _ => false)

/-! ### Interface examples -/

example :
    step Limits.default docPlain (entryPositions docPlain) (stagedEscapes docPlain)
        (anyHi docPlain) docPlain.length .stringValue ⟨1, 0, 0, [], 0, []⟩ =
      .cont .afterValue ⟨2, 0, 0, [], 0, [recWord 10 0 4]⟩ :=
  (step_stringValue_ok (l := Limits.default) (bs := docPlain)
    (ep := entryPositions docPlain) (xp := stagedEscapes docPlain) (hi := anyHi docPlain)
    (n := docPlain.length) (k0 := 0) (sp := 0) (frame := 0) (stk := []) (p := 0)
    (out := []) (depth := 128) (acc := []) (accCount := 0)
    (hep := rfl) (hn := rfl) (hlen := by decide) (hp := by decide)
    (hentry := by decide) (hbyte := by decide) (houtside := by decide)
    (hnext := by decide) (hxp := rfl) (hhi := rfl)
    (hutf8 := utf8Chars_literal_of_ascii' _ (by decide)) (hwalk := by rfl)).1

example :
    step Limits.default docEscQuote (entryPositions docEscQuote)
        (stagedEscapes docEscQuote) (anyHi docEscQuote) docEscQuote.length
        .stringValue ⟨1, 0, 0, [], 0, []⟩ =
      .cont .afterValue ⟨2, 0, 0, [], 0, [recWord 10 0 6]⟩ :=
  (step_stringValue_ok (l := Limits.default) (bs := docEscQuote)
    (ep := entryPositions docEscQuote) (xp := stagedEscapes docEscQuote)
    (hi := anyHi docEscQuote) (n := docEscQuote.length) (k0 := 0) (sp := 0)
    (frame := 0) (stk := []) (p := 0) (out := []) (depth := 128) (acc := [])
    (accCount := 0)
    (hep := rfl) (hn := rfl) (hlen := by decide) (hp := by decide)
    (hentry := by decide) (hbyte := by decide) (houtside := by decide)
    (hnext := by decide) (hxp := rfl) (hhi := rfl)
    (hutf8 := utf8Chars_literal_of_ascii' _ (by decide)) (hwalk := by rfl)).1

example :
    step Limits.default docBadEsc (entryPositions docBadEsc) (stagedEscapes docBadEsc)
        (anyHi docBadEsc) docBadEsc.length .stringValue ⟨1, 0, 0, [], 0, []⟩ =
      .halt (.refused { status := statusInvalid, reason := rBadEscape, offset := 1 }) :=
  (step_stringValue_refusal (l := Limits.default) (bs := docBadEsc)
    (ep := entryPositions docBadEsc) (xp := stagedEscapes docBadEsc)
    (hi := anyHi docBadEsc) (n := docBadEsc.length) (k0 := 0) (sp := 0) (frame := 0)
    (stk := []) (p := 0) (out := [])
    (r := { status := statusInvalid, reason := rBadEscape, offset := 1 })
    (depth := 128) (acc := []) (accCount := 0)
    (hep := rfl) (hn := rfl) (hp := by decide) (hentry := by decide)
    (hbyte := by decide) (houtside := by decide) (hnext := by decide)
    (hxp := rfl) (hhi := rfl)
    (hutf8 := utf8Chars_literal_of_ascii' _ (by decide)) (hwalk := by rfl)).1

example :
    step Limits.default docTrunc (entryPositions docTrunc) (stagedEscapes docTrunc)
        (anyHi docTrunc) docTrunc.length .stringValue ⟨1, 0, 0, [], 0, []⟩ =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := 0 }) :=
  (step_stringValue_unterminated (l := Limits.default) (bs := docTrunc)
    (ep := entryPositions docTrunc) (xp := stagedEscapes docTrunc) (hi := anyHi docTrunc)
    (n := docTrunc.length) (k0 := 0) (sp := 0) (frame := 0) (stk := []) (p := 0)
    (out := []) (depth := 128) (acc := []) (accCount := 0)
    (hep := rfl) (hn := rfl) (hp := by decide) (hentry := by decide)
    (hbyte := by decide) (houtside := by decide) (hclose := by decide)).1

example :
    step Limits.default docObj (entryPositions docObj) (stagedEscapes docObj)
        (anyHi docObj) docObj.length .keyBody ⟨2, 0, 0, [], 1, []⟩ =
      .cont .expectColon ⟨3, 0, 0, [], 1, [recWord 10 1 4]⟩ :=
  (step_keyBody_ok (l := Limits.default) (bs := docObj) (ep := entryPositions docObj)
    (xp := stagedEscapes docObj) (hi := anyHi docObj) (n := docObj.length) (k0 := 1)
    (sp := 0) (frame := 0) (stk := []) (p := 1) (out := [])
    (hep := rfl) (hn := rfl) (hlen := by decide) (hp := by decide)
    (hentry := by decide) (hbyte := by decide) (houtside := by decide)
    (hnext := by decide) (hxp := rfl) (hhi := rfl)
    (hutf8 := utf8Chars_literal_of_ascii' _ (by decide)) (hwalk := by rfl)).1

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.step_stringValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_stringValue_ok

/-- info: 'LeanLLVM.Refinement.step_stringValue_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_stringValue_refusal

/-- info: 'LeanLLVM.Refinement.step_stringValue_unterminated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_stringValue_unterminated

/-- info: 'LeanLLVM.Refinement.step_keyBody_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_keyBody_ok

/-- info: 'LeanLLVM.Refinement.walkBody_iff_scanCharsEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walkBody_iff_scanCharsEnd

/-- info: 'LeanLLVM.Refinement.walkBody_iff_validatePositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walkBody_iff_validatePositions

/-- info: 'LeanLLVM.Refinement.scanCharsEnd_iff_validatePositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scanCharsEnd_iff_validatePositions

/-- info: 'LeanLLVM.Refinement.scanCharsEnd_stop_first_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scanCharsEnd_stop_first_quote

/-- info: 'LeanLLVM.Refinement.bodyScan_sur_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bodyScan_sur_iff

/-- info: 'LeanLLVM.Refinement.bodyScan_nc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bodyScan_nc_iff

/-- info: 'LeanLLVM.Refinement.bodyScan_sur_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bodyScan_sur_none_iff

/-- info: 'LeanLLVM.Refinement.bodyScan_nc_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bodyScan_nc_none_iff

/-- info: 'LeanLLVM.Refinement.bodyEscapes_staged_eq_bodyPositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bodyEscapes_staged_eq_bodyPositions

/-- info: 'LeanLLVM.Refinement.spaced_bodyEscapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spaced_bodyEscapes

/-- info: 'LeanLLVM.Refinement.body_noquote_of_no_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_noquote_of_no_entry

/-- info: 'LeanLLVM.Refinement.step_keyBody_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_keyBody_refusal

/-- info: 'LeanLLVM.Refinement.step_keyBody_unterminated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_keyBody_unterminated

/-- info: 'LeanLLVM.Refinement.recordToken_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recordToken_string

end LeanLLVM.Refinement
