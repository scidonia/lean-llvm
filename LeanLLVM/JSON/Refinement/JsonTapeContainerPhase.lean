/-
# The container phase

The walk's array and object bodies, against the reference parser's element and
member tails.  P13's `ArrayTailResume` and its after-value drivers are consumed,
not restated; the object member continuation follows by instantiation with the
key body as a premise.  Early refusals are stated alongside the successful
resumes, and no completed top-level parser theorem is assumed.

The combined `∃ res` success result and the combined failure results in
`arrayValue_close`, `arrayValue_halt`, `arrayValue_endOfInput` and the
`objectValue_*` analogues take `hiT : iT = pv.next` and `hacc : pv.tokens = acc`,
with `pv` fixed by `hfirst` at the **first** value (or member) of the body.  They
therefore assemble only the body's terminal step: the tail stopped at the first
value's end, one element (or member).  A later element's close or refusal is not
stated by these results; it follows from the `∀ t` continuations under the
whole-run premise.

Seven pinned lemmas have no caller in this module because they are the next
node's interface: `step_arrFirst_value`, `step_objFirst_key`,
`recordToken_recWord_colon`, `parseValueRev_array_tail_fail`,
`parseValueRev_object_tail_fail`, `parseElemsTailRev_comma_fail`, and
`parseMembersTailRev_comma_fail`.  The `MemberKeyResume` instances used here are
discharged by `decide` on `walkBody` until N4's module lands; N4/N5 must consume
this structure, or a compatible statement.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValuePhase

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### Step irrelevance of the carried position -/

/-- The `.value` step ignores the state's `p` field. -/
theorem step_value_p_irrel (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p q : Nat) (out : List UInt64) :
    step l bs ep xp hi n .value ⟨k, sp, frame, stk, p, out⟩ =
      step l bs ep xp hi n .value ⟨k, sp, frame, stk, q, out⟩ := by
  rfl

/-- The `.afterValue` step ignores the state's `p` field. -/
theorem step_afterValue_p_irrel (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p q : Nat) (out : List UInt64) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
      step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, q, out⟩ := by
  rfl

/-! ### Entry byte steps -/

/-- A non-closing `.arrFirst` enters the first element at the entry cursor. -/
theorem step_arrFirst_value (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hopen : atB bs (epAt ep n k) ≠ 0x5D) :
    step l bs ep xp hi n .arrFirst ⟨k, sp, frame, stk, p, out⟩ =
      .cont .value ⟨k, sp, frame, stk, epAt ep n k, out⟩ := by
  simp [step, hopen]

/-- A quoted `.objFirst` enters the key body at the quote cursor. -/
theorem step_objFirst_key (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : atB bs (epAt ep n k) ≠ 0x7D)
    (hquote : atB bs (epAt ep n k) = 0x22) :
    step l bs ep xp hi n .objFirst ⟨k, sp, frame, stk, p, out⟩ =
      .cont .keyBody ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ := by
  simp [step, hclose, hquote]

/-- A quoted `.objKey` enters the key body at the quote cursor. -/
theorem step_objKey_quote (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hquote : atB bs (epAt ep n k) = 0x22) :
    step l bs ep xp hi n .objKey ⟨k, sp, frame, stk, p, out⟩ =
      .cont .keyBody ⟨k + 1, sp, frame, stk, epAt ep n k, out⟩ := by
  simp [step, hquote]

/-- A colon `.expectColon` enters the member value with the colon record. -/
theorem step_expectColon (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hcolon : atB bs (epAt ep n k) = 0x3A) :
    step l bs ep xp hi n .expectColon ⟨k, sp, frame, stk, p, out⟩ =
      .cont .value ⟨k + 1, sp, frame, stk, epAt ep n k,
        recWord 5 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
  simp [step, hcolon]

/-- The colon record decodes to the colon token. -/
theorem recordToken_recWord_colon {p : Nat} (h0 : p < 2 ^ 30) (h1 : p + 1 < 2 ^ 30) :
    recordToken (recWord 5 p (p + 1)) = Token.punct Punct.colon ⟨p, p + 1⟩ := by
  rw [recordToken_eq_tokenOf]
  exact tokenOf_recWord (t := Token.punct Punct.colon ⟨p, p + 1⟩) h0 h1

/-! ### Reference-side assembly -/

/-- Non-empty array body: the enclosing value parse completes. -/
theorem parseValueRev_array_nonempty_done {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat}
    (hget : bsL[op]? = some 0x5B) (hdepth : depth ≠ 0)
    {pv : ParsedRev (skipFrom bsL (op + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (op + 1)) (depth - 1)
        (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc) (accCount + 1) = .done pv)
    {t : ArrayTailRev pv.next}
    (htail : parseElemsTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .done t)
    (hclose : ByteAtB bsL t.next 0x5D = true)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x5D = false) :
    ∃ pv' : ParsedRev op,
      parseValueRev bsL op depth acc accCount = .done pv' ∧
      pv'.tokens = Token.punct Punct.closeBracket ⟨t.next, t.next + 1⟩ :: t.tokens ∧
      pv'.count = t.count + 1 ∧ pv'.next = t.next + 1 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hfirst]
    split
    · rename_i e he; cases he
    · rename_i pv0 he; cases he
      rw [htail]
      split
      · rename_i e he; cases he
      · rename_i t0 he; cases he
        rw [ite_eq_left hclose]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- Non-empty array body with a bad tail byte: the enclosing value parse fails. -/
theorem parseValueRev_array_nonempty_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat}
    (hget : bsL[op]? = some 0x5B) (hdepth : depth ≠ 0)
    {pv : ParsedRev (skipFrom bsL (op + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (op + 1)) (depth - 1)
        (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc) (accCount + 1) = .done pv)
    {t : ArrayTailRev pv.next}
    (htail : parseElemsTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .done t)
    (hclose : ByteAtB bsL t.next 0x5D = false)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x5D = false) :
    parseValueRev bsL op depth acc accCount
      = .fail (.invalid (.expectedCloseBracket t.next)) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hfirst]
    split
    · rename_i e he; cases he
    · rename_i pv0 he; cases he
      rw [htail]
      split
      · rename_i e he; cases he
      · rename_i t0 he; cases he
        rw [ite_eq_right (by rw [hclose]; decide)]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- Non-empty object body: the enclosing value parse completes. -/
theorem parseValueRev_object_nonempty_done {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat}
    (hget : bsL[op]? = some 0x7B) (hdepth : depth ≠ 0)
    {k : KeyRev (skipFrom bsL (op + 1))}
    (hkey : parseKeyRev bsL (skipFrom bsL (op + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    {pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token :: Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc) (accCount + 3) = .done pv)
    {t : ObjectTailRev pv.next}
    (htail : parseMembersTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .done t)
    (hclose : ByteAtB bsL t.next 0x7D = true)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x7D = false) :
    ∃ pv' : ParsedRev op,
      parseValueRev bsL op depth acc accCount = .done pv' ∧
      pv'.tokens = Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩ :: t.tokens ∧
      pv'.count = t.count + 1 ∧ pv'.next = t.next + 1 := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hkey]
    split
    · rename_i e he; cases he
    · rename_i k0 he; cases he
      split
      · rename_i hbad
        rw [hcolon] at hbad
        simp at hbad
      · rename_i hcolonok
        rw [hfirst]
        split
        · rename_i e he; cases he
        · rename_i pv0 he; cases he
          rw [htail]
          split
          · rename_i e he; cases he
          · rename_i t0 he; cases he
            rw [ite_eq_left hclose]
            exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- Non-empty object body with a bad tail byte: the enclosing value parse fails. -/
theorem parseValueRev_object_nonempty_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat}
    (hget : bsL[op]? = some 0x7B) (hdepth : depth ≠ 0)
    {k : KeyRev (skipFrom bsL (op + 1))}
    (hkey : parseKeyRev bsL (skipFrom bsL (op + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    {pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token :: Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc) (accCount + 3) = .done pv)
    {t : ObjectTailRev pv.next}
    (htail : parseMembersTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .done t)
    (hclose : ByteAtB bsL t.next 0x7D = false)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x7D = false) :
    parseValueRev bsL op depth acc accCount
      = .fail (.invalid (.expectedCloseBrace t.next)) := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hkey]
    split
    · rename_i e he; cases he
    · rename_i k0 he; cases he
      split
      · rename_i hbad
        rw [hcolon] at hbad
        simp at hbad
      · rename_i hcolonok
        rw [hfirst]
        split
        · rename_i e he; cases he
        · rename_i pv0 he; cases he
          rw [htail]
          split
          · rename_i e he; cases he
          · rename_i t0 he; cases he
            rw [ite_eq_right (by rw [hclose]; decide)]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- An array whose first element fails propagates the same error. -/
theorem parseValueRev_array_first_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat} {e : ParseError}
    (hget : bsL[op]? = some 0x5B) (hdepth : depth ≠ 0)
    (hfirst : parseValueRev bsL (skipFrom bsL (op + 1)) (depth - 1)
        (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc) (accCount + 1) = .fail e)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x5D = false) :
    parseValueRev bsL op depth acc accCount = .fail e := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hfirst]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- An array whose element tail fails propagates the same error. -/
theorem parseValueRev_array_tail_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat} {e : ParseError}
    (hget : bsL[op]? = some 0x5B) (hdepth : depth ≠ 0)
    {pv : ParsedRev (skipFrom bsL (op + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (op + 1)) (depth - 1)
        (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc) (accCount + 1) = .done pv)
    {t : ArrayTailRev pv.next}
    (htail : parseElemsTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .fail e)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x5D = false) :
    parseValueRev bsL op depth acc accCount = .fail e := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hfirst]
    split
    · rename_i e he; cases he
    · rename_i pv0 he; cases he
      rw [htail]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- An object whose first member value fails propagates the same error. -/
theorem parseValueRev_object_value_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat} {e : ParseError}
    (hget : bsL[op]? = some 0x7B) (hdepth : depth ≠ 0)
    {k : KeyRev (skipFrom bsL (op + 1))}
    (hkey : parseKeyRev bsL (skipFrom bsL (op + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    (hfirst : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token :: Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc) (accCount + 3) = .fail e)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x7D = false) :
    parseValueRev bsL op depth acc accCount = .fail e := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hkey]
    split
    · rename_i e he; cases he
    · rename_i k0 he; cases he
      split
      · rename_i hbad
        rw [hcolon] at hbad
        simp at hbad
      · rename_i hcolonok
        rw [hfirst]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- An object whose member tail fails propagates the same error. -/
theorem parseValueRev_object_tail_fail {bsL : Bytes} {op depth : Nat}
    {acc : List Token} {accCount : Nat} {e : ParseError}
    (hget : bsL[op]? = some 0x7B) (hdepth : depth ≠ 0)
    {k : KeyRev (skipFrom bsL (op + 1))}
    (hkey : parseKeyRev bsL (skipFrom bsL (op + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    {pv : ParsedRev (skipFrom bsL (skipFrom bsL k.next + 1))}
    (hfirst : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) (depth - 1)
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token :: Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc) (accCount + 3) = .done pv)
    {t : ObjectTailRev pv.next}
    (htail : parseMembersTailRev bsL pv.next (depth - 1) pv.tokens pv.count = .fail e)
    (hnotClose : ByteAtB bsL (skipFrom bsL (op + 1)) 0x7D = false) :
    parseValueRev bsL op depth acc accCount = .fail e := by
  rw [parseValueRev.eq_def]
  split
  · rename_i heq; rw [hget] at heq; cases heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · dsimp only
    rw [ite_eq_right hdepth, ite_eq_right (by rw [hnotClose]; decide), hkey]
    split
    · rename_i e he; cases he
    · rename_i k0 he; cases he
      split
      · rename_i hbad
        rw [hcolon] at hbad
        simp at hbad
      · rename_i hcolonok
        rw [hfirst]
        split
        · rename_i e he; cases he
        · rename_i pv0 he; cases he
          rw [htail]
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp at heq
  · rename_i heq; rw [hget] at heq; simp only [Option.some.injEq] at heq; cases heq; simp_all

/-- An element tail that stops keeps the accumulator and count. -/
theorem parseElemsTailRev_stop_done (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hnc : bsL[skipFrom bsL i]? ≠ some 0x2C) :
    ∃ t : ArrayTailRev i,
      parseElemsTailRev bsL i depth acc accCount = .done t ∧
      t.tokens = acc ∧ t.count = accCount ∧ t.next = skipFrom bsL i := by
  rw [parseElemsTailRev.eq_def]
  split
  · rename_i heq
    exact absurd heq hnc
  · rename_i hnc'
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- A member tail that stops keeps the accumulator and count. -/
theorem parseMembersTailRev_stop_done (bsL : Bytes) (i depth : Nat) (acc : List Token)
    (accCount : Nat) (hnc : bsL[skipFrom bsL i]? ≠ some 0x2C) :
    ∃ t : ObjectTailRev i,
      parseMembersTailRev bsL i depth acc accCount = .done t ∧
      t.tokens = acc ∧ t.count = accCount ∧ t.next = skipFrom bsL i := by
  rw [parseMembersTailRev.eq_def]
  split
  · rename_i heq
    exact absurd heq hnc
  · rename_i hnc'
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- An element tail whose next value fails propagates that error. -/
theorem parseElemsTailRev_comma_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError}
    (hc : bsL[skipFrom bsL i]? = some 0x2C)
    (hpv : parseValueRev bsL (skipFrom bsL (skipFrom bsL i + 1)) depth
        (Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 1) = .fail e) :
    parseElemsTailRev bsL i depth acc accCount = .fail e := by
  rw [parseElemsTailRev.eq_def]
  split
  · rename_i heq
    simp only [hpv]
  · rename_i hnc'
    exact absurd hc hnc'

/-- A member tail whose next member value fails propagates that error. -/
theorem parseMembersTailRev_comma_fail {bsL : Bytes} {i depth : Nat} {acc : List Token}
    {accCount : Nat} {e : ParseError}
    (hc : bsL[skipFrom bsL i]? = some 0x2C)
    {k : KeyRev (skipFrom bsL (skipFrom bsL i + 1))}
    (hkey : parseKeyRev bsL (skipFrom bsL (skipFrom bsL i + 1)) = .done k)
    (hcolon : ByteAtB bsL (skipFrom bsL k.next) 0x3A = true)
    (hpv : parseValueRev bsL (skipFrom bsL (skipFrom bsL k.next + 1)) depth
        (Token.punct Punct.colon ⟨skipFrom bsL k.next, skipFrom bsL k.next + 1⟩ ::
          k.token ::
          Token.punct Punct.comma ⟨skipFrom bsL i, skipFrom bsL i + 1⟩ :: acc)
        (accCount + 3) = .fail e) :
    parseMembersTailRev bsL i depth acc accCount = .fail e := by
  rw [parseMembersTailRev.eq_def]
  split
  · rename_i heq
    simp [hkey, hcolon, hpv]
  · rename_i hnc'
    exact absurd hc hnc'

/-! ### Premise records -/

/-- A completed element value: the walk reaches `.afterValue` and the reference's
value call at the walk's own cursor is done with the named result. -/
structure ValueStepResume (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat)
    (pv : ParsedRev (epAt ep n k)) (rec : UInt64) : Prop where
  walk : step l bs ep xp hi n .value ⟨k, sp, frame, stk, p, out⟩ =
    .cont .afterValue ⟨k + 1, sp, frame, stk, epAt ep n k, rec :: out⟩
  ref : parseValueRev (ByteString.literal bs) (epAt ep n k) depth acc accCount = .done pv
  output : (rec :: out).map recordToken = pv.tokens
  count : pv.count = pv.tokens.length
  cursor : epAt ep n (k + 1) = skipFrom (ByteString.literal bs) pv.next

/-- An element value refusal: the walk halts and the reference's value call at
the walk's own cursor fails with the named error. -/
structure ValueRefusalAt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat) (o : POut) (e : ParseError) : Prop where
  walk : step l bs ep xp hi n .value ⟨k, sp, frame, stk, p, out⟩ = .halt o
  ref : parseValueRev (ByteString.literal bs) (epAt ep n k) depth acc accCount = .fail e

/-- A completed object member key: the walk reaches `.expectColon`, the reference
key parse is done at the key cursor, and the key's token and colon position are
aligned. -/
structure MemberKeyResume (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (key : KeyRev p) (keyRec : UInt64) : Prop where
  walk : step l bs ep xp hi n .keyBody ⟨k, sp, frame, stk, p, out⟩ =
    .cont .expectColon ⟨k + 1, sp, frame, stk, p, keyRec :: out⟩
  keyDone : parseKeyRev (ByteString.literal bs) p = .done key
  token : key.token = recordToken keyRec
  colonAt : epAt ep n (k + 1) = skipFrom (ByteString.literal bs) key.next

/-! ### The container phase -/

/-- Consuming a completed value re-establishes P13's after-value invariant at the
next index, with the reference's own tokens and count. -/
theorem valueTail_resume (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (pv : ParsedRev (epAt ep n k)) (rec : UInt64)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hval : ValueStepResume l bs ep xp hi n k sp frame stk p out depth acc accCount pv rec) :
    ArrayTailResume bs ep n (k + 1) pv.next (rec :: out) pv.tokens pv.count := by
  exact ⟨hval.cursor, hval.output, hval.count, hres.len⟩

/-- The array body's recursion step: element consumed at `.value`, comma consumed
at `.afterValue`, walk at `.value` for the next element, with P13's comma branch
and the renewed invariant at the next `.value`. -/
theorem arrayTail_comma_of_value (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (pv : ParsedRev (epAt ep n k)) (rec : UInt64)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hval : ValueStepResume l bs ep xp hi n k sp frame stk p out depth acc accCount pv rec)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n (k + 1)) = 0x2C) :
    ArrayTailResume bs ep n (k + 1) pv.next (rec :: out) pv.tokens pv.count ∧
    step l bs ep xp hi n .afterValue
        ⟨k + 1, sp, frame, stk, epAt ep n k, rec :: out⟩ =
      .cont .value ⟨k + 2, sp, frame, stk, epAt ep n (k + 1),
        recWord 4 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) :: rec :: out⟩ ∧
    ArrayTailResume bs ep n (k + 2) (skipFrom (ByteString.literal bs) pv.next + 1)
        (recWord 4 (epAt ep n (k + 1)) (epAt ep n (k + 1) + 1) :: rec :: out)
        (Token.punct Punct.comma ⟨epAt ep n (k + 1), epAt ep n (k + 1) + 1⟩ ::
          pv.tokens)
        (pv.count + 1) ∧
    (∀ t, parseElemsTailRev (ByteString.literal bs) pv.next depth pv.tokens pv.count = .done t →
        ∃ (pv2 : ParsedRev (skipFrom (ByteString.literal bs)
                (skipFrom (ByteString.literal bs) pv.next + 1)))
          (t0 : ArrayTailRev pv2.next),
          parseValueRev (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) pv.next + 1))
              depth
              (Token.punct Punct.comma
                 ⟨skipFrom (ByteString.literal bs) pv.next,
                  skipFrom (ByteString.literal bs) pv.next + 1⟩ ::
                pv.tokens)
              (pv.count + 1) = .done pv2 ∧
          parseElemsTailRev (ByteString.literal bs) pv2.next depth pv2.tokens pv2.count = .done t0 ∧
          t.tokens = t0.tokens ∧ t.count = t0.count ∧ t.next = t0.next) := by
  have hres' : ArrayTailResume bs ep n (k + 1) pv.next (rec :: out) pv.tokens pv.count :=
    valueTail_resume l bs ep xp hi n k sp frame stk p out iT depth acc accCount pv rec hres hval
  have hpLt : epAt ep n (k + 1) < bs.length :=
    atB_lt_of_ne_zero (by rw [hbyte]; decide)
  have hp : epAt ep n (k + 1) < 2 ^ 30 := by omega
  have hp1 : epAt ep n (k + 1) + 1 < 2 ^ 30 := by omega
  have hc := arrayTail_comma l bs ep xp hi n (k + 1) sp frame stk (rec :: out)
    pv.next depth pv.tokens pv.count hres' hsp hframe hbyte hp hp1
  refine ⟨hres', ?_, ?_, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n (k + 1) sp frame stk
      (epAt ep n k) (epAt ep n (k + 1)) (rec :: out)]
    exact hc.1
  · refine ⟨?_, hc.2.1, ?_, hres.len⟩
    · have hdelim : IsDelimB (alignByte bs (epAt ep n (k + 1))) = true := by
        rw [alignByte_eq_atB hpLt, hbyte]; decide
      have hgo : epAt ep n ((k + 1) + 1) =
          skipFrom (ByteString.literal bs) (epAt ep n (k + 1) + 1) := by
        have hp' : epAt ep n (k + 1) =
            epAt (entryPositions bs) bs.length (k + 1) := by rw [hep, hres.len]
        have h := epAt_succ_of_delim bs (k + 1) (epAt ep n (k + 1)) hp' hdelim
        simpa [← hep, ← hres.len] using h
      rw [hgo]
      exact hc.2.2.1.symm
    · rw [hval.count, List.length_cons]
  · exact hc.2.2.2

/-- The array body's exit: the close and pop steps, the record decode, P13's
close driver projections, the terminal-case completion of the first element's
enclosing value parse, and the skipped next entry. -/
theorem arrayValue_close (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (pv : ParsedRev (skipFrom (ByteString.literal bs) (op + 1)))
    (t : ArrayTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x5D)
    (hop : (ByteString.literal bs)[op]? = some 0x5B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x5D = false)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) (depth - 1)
      (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 1) = .done pv)
    (htail : parseElemsTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
        .cont .closeArr ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .closeArr
        ⟨k + 1, sp, frame, stk, epAt ep n k,
          recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 1 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x5D = true ∧
    (∃ res : ParsedRev op,
      parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ = .done res ∧
      res.tokens = Token.punct Punct.closeBracket ⟨epAt ep n k, epAt ep n k + 1⟩ :: t.tokens ∧
      res.count = t.count + 1 ∧
      res.next = epAt ep n k + 1) ∧
    epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (epAt ep n k + 1) := by
  subst iT
  have hpLt : epAt ep n k < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
  have hp : epAt ep n k < 2 ^ 30 := by omega
  have hp1 : epAt ep n k + 1 < 2 ^ 30 := by omega
  have hc := arrayTail_close l bs ep xp hi n k sp frame stk out
    pv.next (depth - 1) acc accCount hres hsp hframe hbyte hp hp1
  have htail' : parseElemsTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  have hproj := hc.2.2.2.1 t htail
  refine ⟨?_, hc.2.1, hc.2.2.1, hproj.1, hproj.2.1, hproj.2.2,
    hc.2.2.2.2, ?_, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp frame stk p (epAt ep n k) out]
    exact hc.1
  · obtain ⟨res, hdone, htoks, hcnt', hnext'⟩ :=
      parseValueRev_array_nonempty_done hop hdepth hfirst htail'
        (by rw [hproj.2.2]; exact hc.2.2.2.2) hnotClose
    refine ⟨res, hdone, ?_, hcnt', ?_⟩
    · rw [← hproj.2.2]; exact htoks
    · rw [← hproj.2.2]; exact hnext'
  · have hdelim : IsDelimB (alignByte bs (epAt ep n k)) = true := by
      rw [alignByte_eq_atB hpLt, hbyte]; decide
    have hp' : epAt ep n k = epAt (entryPositions bs) bs.length k := by rw [hep, hres.len]
    have h := epAt_succ_of_delim bs k (epAt ep n k) hp' hdelim
    simpa [← hep, ← hres.len] using h

/-- The array body's tail-byte refusal: the walk halts with the expected-comma
word, P13's projections hold, and the enclosing reference array fails with the
expected-close-bracket word. -/
theorem arrayValue_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (pv : ParsedRev (skipFrom (ByteString.literal bs) (op + 1)))
    (t : ArrayTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hopen : atB bs (epAt ep n k) ≠ 0x5D) (hcomma : atB bs (epAt ep n k) ≠ 0x2C)
    (hop : (ByteString.literal bs)[op]? = some 0x5B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x5D = false)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) (depth - 1)
      (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 1) = .done pv)
    (htail : parseElemsTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
        .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x5D = false ∧
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ =
      .fail (.invalid (.expectedCloseBracket (epAt ep n k))) := by
  subst iT
  have hc := arrayTail_halt l bs ep xp hi n k sp frame stk out
    pv.next (depth - 1) acc accCount hres hsp hframe hopen hcomma
  have htail' : parseElemsTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  have hproj := hc.2.1 t htail
  refine ⟨?_, hproj.1, hproj.2.1, hproj.2.2, hc.2.2, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp frame stk p (epAt ep n k) out]
    exact hc.1
  · have hclose : ByteAtB (ByteString.literal bs) t.next 0x5D = false := by
      rw [hproj.2.2]; exact hc.2.2
    have hf := parseValueRev_array_nonempty_fail hop hdepth hfirst htail' hclose hnotClose
    rwa [hproj.2.2] at hf

/-- The array body's end-of-input refusal: the same halt, projections, false
close test, and enclosing failure as the tail-byte case, with the byte facts
derived from end of input. -/
theorem arrayValue_endOfInput (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (pv : ParsedRev (skipFrom (ByteString.literal bs) (op + 1)))
    (t : ArrayTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0) (hframe : frame ≠ 0)
    (hge : n ≤ epAt ep n k)
    (hop : (ByteString.literal bs)[op]? = some 0x5B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x5D = false)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) (depth - 1)
      (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 1) = .done pv)
    (htail : parseElemsTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, frame, stk, p, out⟩ =
        .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x5D = false ∧
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ =
      .fail (.invalid (.expectedCloseBracket (epAt ep n k))) := by
  subst iT
  have hle : bs.length ≤ epAt ep n k := by rw [← hres.len]; exact hge
  have h0 : atB bs (epAt ep n k) = 0 := atB_of_le hle
  have hopen : atB bs (epAt ep n k) ≠ 0x5D := by rw [h0]; decide
  have hcomma : atB bs (epAt ep n k) ≠ 0x2C := by rw [h0]; decide
  have hc := arrayTail_halt l bs ep xp hi n k sp frame stk out
    pv.next (depth - 1) acc accCount hres hsp hframe hopen hcomma
  have htail' : parseElemsTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  have hproj := hc.2.1 t htail
  refine ⟨?_, hproj.1, hproj.2.1, hproj.2.2, hc.2.2, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp frame stk p (epAt ep n k) out]
    exact hc.1
  · have hclose : ByteAtB (ByteString.literal bs) t.next 0x5D = false := by
      rw [hproj.2.2]; exact hc.2.2
    have hf := parseValueRev_array_nonempty_fail hop hdepth hfirst htail' hclose hnotClose
    rwa [hproj.2.2] at hf

/-- The first array element's own value-phase refusal propagates to the enclosing
array value parse with the same error. -/
theorem arrayValue_elementRefusal (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat) (o : POut) (e : ParseError)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (hval : ValueRefusalAt l bs ep xp hi n k sp frame stk p out (depth - 1) acc accCount o e)
    (hop : (ByteString.literal bs)[op]? = some 0x5B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x5D = false)
    (hacc : acc = Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc₀)
    (hcount : accCount = accCount₀ + 1)
    (hfirst : epAt ep n k = skipFrom (ByteString.literal bs) (op + 1)) :
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ = .fail e := by
  have hv : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) (depth - 1)
      (Token.punct Punct.openBracket ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 1) = .fail e := by
    have h := hval.ref
    rw [hfirst, hacc, hcount] at h
    exact h
  exact parseValueRev_array_first_fail hop hdepth hv hnotClose

/-- The object member continuation by instantiation: P13's after-value comma
step and the walk's `.objKey -> .keyBody -> .expectColon -> .value -> .afterValue`
with the key and value premises, and the renewed invariant. -/
theorem objectMember_resume (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (key : KeyRev (epAt ep n (k + 1))) (keyRec : UInt64)
    (pv : ParsedRev (epAt ep n (k + 4))) (rec : UInt64)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x2C)
    (hquote : atB bs (epAt ep n (k + 1)) = 0x22)
    (hkey : MemberKeyResume l bs ep xp hi n (k + 2) sp 0 stk (epAt ep n (k + 1))
      (recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out) key keyRec)
    (hcolRef : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
      0x3A = true)
    (hval : ValueStepResume l bs ep xp hi n (k + 4) sp 0 stk (epAt ep n (k + 3))
      (recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out)
      depth
      (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
          skipFrom (ByteString.literal bs) key.next + 1⟩ ::
        key.token ::
        Token.punct Punct.comma ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc)
      (accCount + 3) pv rec) :
    step l bs ep xp hi n .afterValue ⟨k, sp, 0, stk, p, out⟩ =
        .cont .objKey ⟨k + 1, sp, 0, stk, epAt ep n k,
          recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .objKey ⟨k + 1, sp, 0, stk, epAt ep n k,
          recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .keyBody ⟨k + 2, sp, 0, stk, epAt ep n (k + 1),
          recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .keyBody ⟨k + 2, sp, 0, stk, epAt ep n (k + 1),
          recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .expectColon ⟨k + 3, sp, 0, stk, epAt ep n (k + 1),
          keyRec :: recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .expectColon ⟨k + 3, sp, 0, stk, epAt ep n (k + 1),
          keyRec :: recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .value ⟨k + 4, sp, 0, stk, epAt ep n (k + 3),
          recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
            recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .value ⟨k + 4, sp, 0, stk, epAt ep n (k + 3),
          recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
            recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
        .cont .afterValue ⟨k + 5, sp, 0, stk, epAt ep n (k + 4),
          rec :: recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
            recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    epAt ep n (k + 1) = skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) iT + 1) ∧
    epAt ep n (k + 4) = skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) key.next + 1) ∧
    ArrayTailResume bs ep n (k + 5) pv.next
      (rec :: recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out)
      pv.tokens pv.count ∧
    (∀ t, parseMembersTailRev (ByteString.literal bs) iT depth acc accCount = .done t →
        ∃ (pv2 : ParsedRev (skipFrom (ByteString.literal bs)
                (skipFrom (ByteString.literal bs) key.next + 1)))
          (t0 : ObjectTailRev pv2.next),
          parseKeyRev (ByteString.literal bs) (epAt ep n (k + 1)) =
            .done key ∧
          ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
            0x3A = true ∧
          parseValueRev (ByteString.literal bs)
              (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1))
              depth
              (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
                  skipFrom (ByteString.literal bs) key.next + 1⟩ ::
                key.token ::
                Token.punct Punct.comma ⟨skipFrom (ByteString.literal bs) iT,
                    skipFrom (ByteString.literal bs) iT + 1⟩ :: acc)
              (accCount + 3) = .done pv2 ∧
          parseMembersTailRev (ByteString.literal bs) pv2.next depth pv2.tokens pv2.count =
            .done t0 ∧
          t.tokens = t0.tokens ∧ t.count = t0.count ∧ t.next = t0.next) := by
  have hpLt : epAt ep n k < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
  have hp : epAt ep n k < 2 ^ 30 := by omega
  have hp1 : epAt ep n k + 1 < 2 ^ 30 := by omega
  have hc := objectTail_comma l bs ep xp hi n k sp stk out iT depth acc accCount
    hres hsp hbyte hp hp1
  have hstep1 : step l bs ep xp hi n .afterValue ⟨k, sp, 0, stk, p, out⟩ =
      .cont .objKey ⟨k + 1, sp, 0, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
    rw [step_afterValue_p_irrel l bs ep xp hi n k sp 0 stk p (epAt ep n k) out]
    exact hc.1
  have hstep2 : step l bs ep xp hi n .objKey ⟨k + 1, sp, 0, stk, epAt ep n k,
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .keyBody ⟨k + 2, sp, 0, stk, epAt ep n (k + 1),
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
    simpa using step_objKey_quote l bs ep xp hi n (k + 1) sp 0 stk
      (epAt ep n k) (recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out) hquote
  have hcolAt : atB bs (epAt ep n (k + 3)) = 0x3A := by
    have hsl : (ByteString.literal bs)[skipFrom (ByteString.literal bs) key.next]? =
        some 0x3A := by
      rw [← byteAtB_eq_true_iff]
      exact hcolRef
    rw [ByteString.getElem?_literal] at hsl
    rw [← hkey.colonAt] at hsl
    exact atB_eq_of_getElem? hsl
  have hstep4 : step l bs ep xp hi n .expectColon ⟨k + 3, sp, 0, stk,
        epAt ep n (k + 1), keyRec :: recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .value ⟨k + 4, sp, 0, stk, epAt ep n (k + 3),
        recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
          recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out⟩ := by
    simpa using step_expectColon l bs ep xp hi n (k + 3) sp 0 stk
      (epAt ep n (k + 1)) (keyRec :: recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out)
      hcolAt
  have hgo1 : epAt ep n (k + 1) =
      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) iT + 1) := by
    have hdelim : IsDelimB (alignByte bs (epAt ep n k)) = true := by
      rw [alignByte_eq_atB hpLt, hbyte]; decide
    have hp' : epAt ep n k = epAt (entryPositions bs) bs.length k := by rw [hep, hres.len]
    have h := epAt_succ_of_delim bs k (epAt ep n k) hp' hdelim
    have h2 : epAt ep n (k + 1) =
        skipFrom (ByteString.literal bs) (epAt ep n k + 1) := by
      simpa [← hep, ← hres.len] using h
    rw [h2, hres.cursor]
  have hgo2 : epAt ep n (k + 4) =
      skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1) := by
    have hlt : epAt ep n (k + 3) < bs.length :=
      atB_lt_of_ne_zero (by rw [hcolAt]; decide)
    have hdelim : IsDelimB (alignByte bs (epAt ep n (k + 3))) = true := by
      rw [alignByte_eq_atB hlt, hcolAt]; decide
    have hp' : epAt ep n (k + 3) = epAt (entryPositions bs) bs.length (k + 3) := by
      rw [hep, hres.len]
    have h := epAt_succ_of_delim bs (k + 3) (epAt ep n (k + 3)) hp' hdelim
    have h2 : epAt ep n ((k + 3) + 1) =
        skipFrom (ByteString.literal bs) (epAt ep n (k + 3) + 1) := by
      simpa [← hep, ← hres.len] using h
    rw [h2, hkey.colonAt]
  have hres' : ArrayTailResume bs ep n (k + 5) pv.next
      (rec :: recWord 5 (epAt ep n (k + 3)) (epAt ep n (k + 3) + 1) :: keyRec ::
        recWord 4 (epAt ep n k) (epAt ep n k + 1) :: out)
      pv.tokens pv.count :=
    ⟨hval.cursor, hval.output, hval.count, hres.len⟩
  refine ⟨hstep1, hstep2, hkey.walk, hstep4, hval.walk, hgo1, hgo2, hres', ?_⟩
  intro t ht
  obtain ⟨k', pv2, t0, hk', hcol', hval2, htail2, htok, hcnt, hnext⟩ :=
    hc.2.2.2 t ht
  have hnt : k'.next = key.next ∧ k'.token = key.token := by
    have bridge : ∀ {E S : Nat} (h : E = S) {keyE : KeyRev E} {keyS : KeyRev S},
        parseKeyRev (ByteString.literal bs) E = .done keyE →
        parseKeyRev (ByteString.literal bs) S = .done keyS →
        keyS.next = keyE.next ∧ keyS.token = keyE.token := by
      intro E S h keyE keyS hE hS
      subst h
      have hd : (Step.done keyE : Step (KeyRev E)) = Step.done keyS := by
        rw [← hE, hS]
      cases hd
      exact ⟨rfl, rfl⟩
    exact bridge hgo1 hkey.keyDone hk'
  rw [← hnt.1, ← hnt.2]
  exact ⟨pv2, t0, hkey.keyDone, hcol', hval2, htail2, htok, hcnt, hnext⟩

/-- The object body's exit: the close and pop steps, the record decode, P13's
close driver projections, the terminal-case completion of the first member's
enclosing object value parse, and the skipped next entry. -/
theorem objectValue_close (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (key : KeyRev (skipFrom (ByteString.literal bs) (op + 1)))
    (pv : ParsedRev (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) key.next + 1)))
    (t : ObjectTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0)
    (hbyte : atB bs (epAt ep n k) = 0x7D)
    (hop : (ByteString.literal bs)[op]? = some 0x7B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x7D = false)
    (hkey : parseKeyRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) = .done key)
    (hcolon : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
      0x3A = true)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1))
      (depth - 1)
      (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
          skipFrom (ByteString.literal bs) key.next + 1⟩ ::
        key.token ::
        Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 3) = .done pv)
    (htail : parseMembersTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, 0, stk, p, out⟩ =
        .cont .closeObj ⟨k + 1, sp, 0, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    step l bs ep xp hi n .closeObj ⟨k + 1, sp, 0, stk, epAt ep n k,
          recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ =
      .cont .afterValue ⟨k + 1, sp - 1, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
    (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out).map recordToken =
      Token.punct Punct.closeBrace ⟨epAt ep n k, epAt ep n k + 1⟩ :: acc ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x7D = true ∧
    (∃ res : ParsedRev op,
      parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ = .done res ∧
      res.tokens = Token.punct Punct.closeBrace ⟨epAt ep n k, epAt ep n k + 1⟩ :: t.tokens ∧
      res.count = t.count + 1 ∧
      res.next = epAt ep n k + 1) ∧
    epAt ep n (k + 1) = skipFrom (ByteString.literal bs) (epAt ep n k + 1) := by
  subst iT
  have hpLt : epAt ep n k < bs.length := atB_lt_of_ne_zero (by rw [hbyte]; decide)
  have hp : epAt ep n k < 2 ^ 30 := by omega
  have hp1 : epAt ep n k + 1 < 2 ^ 30 := by omega
  have hc := objectTail_close l bs ep xp hi n k sp stk out pv.next (depth - 1) acc accCount
    hres hsp hbyte hp hp1
  have hproj := hc.2.2.1 t htail
  have htail' : parseMembersTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  refine ⟨?_, ?_, hc.2.1, hproj.1, hproj.2.1, hproj.2.2, hc.2.2.2, ?_, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp 0 stk p (epAt ep n k) out]
    exact hc.1
  · simp [step, hsp]
  · obtain ⟨res, hdone, htoks, hcnt', hnext'⟩ :=
      parseValueRev_object_nonempty_done hop hdepth hkey hcolon hfirst htail'
        (by rw [hproj.2.2]; exact hc.2.2.2) hnotClose
    refine ⟨res, hdone, ?_, hcnt', ?_⟩
    · rw [← hproj.2.2]; exact htoks
    · rw [← hproj.2.2]; exact hnext'
  · have hdelim : IsDelimB (alignByte bs (epAt ep n k)) = true := by
      rw [alignByte_eq_atB hpLt, hbyte]; decide
    have hp' : epAt ep n k = epAt (entryPositions bs) bs.length k := by rw [hep, hres.len]
    have h := epAt_succ_of_delim bs k (epAt ep n k) hp' hdelim
    simpa [← hep, ← hres.len] using h

/-- The object body's tail-byte refusal: the walk halts with the expected-comma
word, P13's projections hold, and the enclosing reference object fails with the
expected-close-brace word. -/
theorem objectValue_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (key : KeyRev (skipFrom (ByteString.literal bs) (op + 1)))
    (pv : ParsedRev (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) key.next + 1)))
    (t : ObjectTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0)
    (hclose : atB bs (epAt ep n k) ≠ 0x7D) (hcomma : atB bs (epAt ep n k) ≠ 0x2C)
    (hop : (ByteString.literal bs)[op]? = some 0x7B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x7D = false)
    (hkey : parseKeyRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) = .done key)
    (hcolon : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
      0x3A = true)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1))
      (depth - 1)
      (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
          skipFrom (ByteString.literal bs) key.next + 1⟩ ::
        key.token ::
        Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 3) = .done pv)
    (htail : parseMembersTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, 0, stk, p, out⟩ =
        .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x7D = false ∧
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ =
      .fail (.invalid (.expectedCloseBrace (epAt ep n k))) := by
  subst iT
  have hc := objectTail_halt l bs ep xp hi n k sp stk out pv.next (depth - 1)
    acc accCount hres hsp hclose hcomma
  have hproj := hc.2.1 t htail
  have htail' : parseMembersTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  refine ⟨?_, hproj.1, hproj.2.1, hproj.2.2, hc.2.2, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp 0 stk p (epAt ep n k) out]
    exact hc.1
  · have hclose' : ByteAtB (ByteString.literal bs) t.next 0x7D = false := by
      rw [hproj.2.2]; exact hc.2.2
    have hf := parseValueRev_object_nonempty_fail hop hdepth hkey hcolon hfirst htail'
      hclose' hnotClose
    rwa [hproj.2.2] at hf

/-- The object body's end-of-input refusal: the same halt, projections, false
close test, and enclosing failure, with the byte facts derived from end of
input. -/
theorem objectValue_endOfInput (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k sp : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (iT depth : Nat) (acc : List Token) (accCount : Nat)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (key : KeyRev (skipFrom (ByteString.literal bs) (op + 1)))
    (pv : ParsedRev (skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) key.next + 1)))
    (t : ObjectTailRev iT)
    (hep : ep = entryPositions bs) (hlen : bs.length < 2 ^ 30)
    (hres : ArrayTailResume bs ep n k iT out acc accCount)
    (hsp : sp ≠ 0)
    (hge : n ≤ epAt ep n k)
    (hop : (ByteString.literal bs)[op]? = some 0x7B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x7D = false)
    (hkey : parseKeyRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) = .done key)
    (hcolon : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
      0x3A = true)
    (hfirst : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1))
      (depth - 1)
      (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
          skipFrom (ByteString.literal bs) key.next + 1⟩ ::
        key.token ::
        Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 3) = .done pv)
    (htail : parseMembersTailRev (ByteString.literal bs) iT (depth - 1) acc accCount = .done t)
    (hiT : iT = pv.next)
    (hacc : pv.tokens = acc) (hcount : pv.count = accCount) :
    step l bs ep xp hi n .afterValue ⟨k, sp, 0, stk, p, out⟩ =
        .halt (refAt bs rExpectedComma (epAt ep n k)) ∧
    t.tokens = acc ∧ t.count = accCount ∧ t.next = epAt ep n k ∧
    ByteAtB (ByteString.literal bs) (epAt ep n k) 0x7D = false ∧
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ =
      .fail (.invalid (.expectedCloseBrace (epAt ep n k))) := by
  subst iT
  have hle : bs.length ≤ epAt ep n k := by rw [← hres.len]; exact hge
  have h0 : atB bs (epAt ep n k) = 0 := atB_of_le hle
  have hclose : atB bs (epAt ep n k) ≠ 0x7D := by rw [h0]; decide
  have hcomma : atB bs (epAt ep n k) ≠ 0x2C := by rw [h0]; decide
  have hc := objectTail_halt l bs ep xp hi n k sp stk out pv.next (depth - 1)
    acc accCount hres hsp hclose hcomma
  have hproj := hc.2.1 t htail
  have htail' : parseMembersTailRev (ByteString.literal bs) pv.next (depth - 1)
      pv.tokens pv.count = .done t := by
    rw [hacc, hcount]; exact htail
  refine ⟨?_, hproj.1, hproj.2.1, hproj.2.2, hc.2.2, ?_⟩
  · rw [step_afterValue_p_irrel l bs ep xp hi n k sp 0 stk p (epAt ep n k) out]
    exact hc.1
  · have hclose' : ByteAtB (ByteString.literal bs) t.next 0x7D = false := by
      rw [hproj.2.2]; exact hc.2.2
    have hf := parseValueRev_object_nonempty_fail hop hdepth hkey hcolon hfirst htail'
      hclose' hnotClose
    rwa [hproj.2.2] at hf

/-- The first object member's own value-phase refusal propagates to the
enclosing object value parse with the same error. -/
theorem objectValue_elementRefusal (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat) (o : POut) (e : ParseError)
    (op : Nat) (acc₀ : List Token) (accCount₀ : Nat)
    (key : KeyRev (skipFrom (ByteString.literal bs) (op + 1)))
    (hval : ValueRefusalAt l bs ep xp hi n k sp frame stk p out (depth - 1)
      acc accCount o e)
    (hop : (ByteString.literal bs)[op]? = some 0x7B) (hdepth : depth ≠ 0)
    (hnotClose : ByteAtB (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) 0x7D = false)
    (hkey : parseKeyRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (op + 1)) = .done key)
    (hcolon : ByteAtB (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next)
      0x3A = true)
    (hacc : acc = Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
        skipFrom (ByteString.literal bs) key.next + 1⟩ :: key.token ::
        Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc₀)
    (hcount : accCount = accCount₀ + 3)
    (hfirst : epAt ep n k = skipFrom (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) key.next + 1)) :
    parseValueRev (ByteString.literal bs) op depth acc₀ accCount₀ = .fail e := by
  have hv : parseValueRev (ByteString.literal bs)
      (skipFrom (ByteString.literal bs) (skipFrom (ByteString.literal bs) key.next + 1))
      (depth - 1)
      (Token.punct Punct.colon ⟨skipFrom (ByteString.literal bs) key.next,
          skipFrom (ByteString.literal bs) key.next + 1⟩ ::
        key.token ::
        Token.punct Punct.openBrace ⟨op, op + 1⟩ :: acc₀) (accCount₀ + 3) = .fail e := by
    have h := hval.ref
    rw [hfirst, hacc, hcount] at h
    exact h
  exact parseValueRev_object_value_fail hop hdepth hkey hcolon hv hnotClose

end LeanLLVM.Refinement
