/-
The parse operation interface: one replaceable whitespace skip, and the parser
proved once against it.

`SkipOp` carries a skip function and the law that fixes its result on every byte
string and cursor.  The law mentions no document, no value and no tape, so a
kernel that satisfies it may replace the scalar skip without reopening a single
grammar case: `parseBytes_op_eq` lifts a full parser equality, and
`parseRef_sound_op` / `parseRef_complete_op` are the existing correctness
theorems restated at the parameterised entry.

The scalar parser is the instance at `SkipOp.scalar`
(`parseBytes_op_scalar`), and the parameterisation is proved equal to the
existing recursion by that recursion's own measure, `bs.length - i`.
-/
import LeanLLVM.JSON.Correct

namespace LeanLLVM.JSON

/-- One replaceable whitespace-skip operation.  `run bs i` is the index of the
first non-whitespace byte at or after `i`; `law` ties it to the scalar
`skipFrom` for every byte string and cursor, so the contract names no document. -/
structure SkipOp where
  run : Bytes → Nat → Nat
  law : ∀ (bs : Bytes) (i : Nat), run bs i = skipFrom bs i

namespace SkipOp

/-- The scalar baseline: the operation the reference parser already uses. -/
def scalar : SkipOp := ⟨skipFrom, fun _ _ => rfl⟩

/-- Every implementation returns the cursor it was given or a later one. -/
theorem run_ge (op : SkipOp) (bs : Bytes) (i : Nat) : i ≤ op.run bs i := by
  rw [op.law]
  exact skipFrom_ge bs i

/-- In range, every implementation stays inside the input. -/
theorem run_le_length (op : SkipOp) {bs : Bytes} {i : Nat} (h : i ≤ bs.length) :
    op.run bs i ≤ bs.length := by
  rw [op.law]
  exact skipFrom_le_length bs i h

/-- Past the end every implementation returns its cursor, as `skipFrom` does. -/
theorem run_eq_self_of_le_length (op : SkipOp) {bs : Bytes} {i : Nat}
    (h : bs.length ≤ i) : op.run bs i = i := by
  rw [op.law, skipFrom_def]
  have hs := spaceRun_le_length (bs.drop i)
  rw [ByteString.length_drop] at hs
  have hz : bs.length - i = 0 := by omega
  omega

/-- A lookup at or past the operation's result found nothing. -/
theorem getElem?_run_eq_none (op : SkipOp) {bs : Bytes} {i j : Nat}
    (h : bs.length ≤ j) (hj : j = op.run bs i) : bs[j]? = none := by
  subst hj
  rw [ByteString.getElem?_eq_data, Array.getElem?_eq_none_iff]
  exact h

end SkipOp

/-! ### The parser, parameterised by the operation -/

mutual

/-- Parse one value at `i`, skipping whitespace with `op`.  The body is the
scalar parser's, with `skipFrom` replaced by `op.run`; the progress proofs use
the operation's law through `SkipOp.run_ge`. -/
def parseValue_op (op : SkipOp) (bs : Bytes) (i depth : Nat) : Step (Parsed i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := op.run bs (i + 1)
        have hfirst : i < first := by have := SkipOp.run_ge op bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { tokens := [.punct .openBracket ⟨i, i + 1⟩,
                             .punct .closeBracket ⟨first, first + 1⟩]
                  value := .array []
                  next := first + 1
                  consumed := by omega }
        else
          match parseValue_op op bs first (depth - 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTail_op op bs pv.next (depth - 1) with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { tokens := .punct .openBracket ⟨i, i + 1⟩ ::
                                   pv.tokens ++ t.tokens ++
                                   [.punct .closeBracket ⟨t.next, t.next + 1⟩]
                        value := .array (pv.value :: t.values)
                        next := t.next + 1
                        consumed := by
                          have := t.moved
                          omega }
              else .fail (.invalid (.expectedCloseBracket t.next))
  | some 0x7B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := op.run bs (i + 1)
        have hfirst : i < first := by have := SkipOp.run_ge op bs (i + 1); omega
        if decide (bs[first]? = some 0x7D) then
          .done { tokens := [.punct .openBrace ⟨i, i + 1⟩,
                             .punct .closeBrace ⟨first, first + 1⟩]
                  value := .object []
                  next := first + 1
                  consumed := by omega }
        else
          match parseKey bs first with
          | .fail e => .fail e
          | .done k =>
            have hknext : i < k.next := by have := k.consumed; omega
            have hcolon : i < op.run bs k.next := by
              have h1 := SkipOp.run_ge op bs k.next; omega
            if !decide (bs[op.run bs k.next]? = some 0x3A) then
              .fail (.invalid (.expectedColon (op.run bs k.next)))
            else
              have hcolonpos : i < op.run bs (op.run bs k.next + 1) := by
                have h1 := SkipOp.run_ge op bs (op.run bs k.next + 1)
                omega
              match parseValue_op op bs (op.run bs (op.run bs k.next + 1)) (depth - 1) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := SkipOp.run_ge op bs (op.run bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTail_op op bs pv.next (depth - 1) with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { tokens := .punct .openBrace ⟨i, i + 1⟩ :: k.token ::
                                       [.punct .colon ⟨op.run bs k.next,
                                                       op.run bs k.next + 1⟩] ++
                                       pv.tokens ++ t.tokens ++
                                       [.punct .closeBrace ⟨t.next, t.next + 1⟩]
                            value := .object ((k.name, pv.value) :: t.members)
                            next := t.next + 1
                            consumed := by
                              have := t.moved
                              omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseString bs i
  | some 0x74 => parseLiteral bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
  | some 0x66 =>
      parseLiteral bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false (by decide)
  | some 0x6E =>
      parseLiteral bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumber bs i
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

/-- The element tail, with the operation's skip. -/
def parseElemsTail_op (op : SkipOp) (bs : Bytes) (i depth : Nat) : Step (ArrayTail i) :=
  match hc : bs[op.run bs i]? with
  | some 0x2C =>
      have hcomma : op.run bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := SkipOp.run_ge op bs i; omega
      have hpos : i < op.run bs (op.run bs i + 1) := by
        have h1 := SkipOp.run_ge op bs i
        have h2 := SkipOp.run_ge op bs (op.run bs i + 1)
        omega
      match parseValue_op op bs (op.run bs (op.run bs i + 1)) depth with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTail_op op bs pv.next depth with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := .punct .comma ⟨op.run bs i, op.run bs i + 1⟩ ::
                             pv.tokens ++ t.tokens
                  values := pv.value :: t.values
                  next := t.next
                  moved := by have := t.moved; omega }
  | _ => .done { tokens := [], values := [], next := op.run bs i,
                 moved := by have := SkipOp.run_ge op bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

/-- The member tail, with the operation's skip. -/
def parseMembersTail_op (op : SkipOp) (bs : Bytes) (i depth : Nat) : Step (ObjectTail i) :=
  match hc : bs[op.run bs i]? with
  | some 0x2C =>
      have hcomma : op.run bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := SkipOp.run_ge op bs i; omega
      have hpos : i < op.run bs (op.run bs i + 1) := by
        have h1 := SkipOp.run_ge op bs i
        have h2 := SkipOp.run_ge op bs (op.run bs i + 1)
        omega
      match parseKey bs (op.run bs (op.run bs i + 1)) with
      | .fail e => .fail e
      | .done k =>
        have hknext : i < k.next := by have := k.consumed; omega
        have hcolon : i < op.run bs k.next := by
          have h1 := SkipOp.run_ge op bs k.next; omega
        if !decide (bs[op.run bs k.next]? = some 0x3A) then
          .fail (.invalid (.expectedColon (op.run bs k.next)))
        else
          have hcolonpos : i < op.run bs (op.run bs k.next + 1) := by
            have h1 := SkipOp.run_ge op bs (op.run bs k.next + 1)
            omega
          match parseValue_op op bs (op.run bs (op.run bs k.next + 1)) depth with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := SkipOp.run_ge op bs (op.run bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTail_op op bs pv.next depth with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := .punct .comma ⟨op.run bs i, op.run bs i + 1⟩ ::
                                 k.token ::
                                 [.punct .colon ⟨op.run bs k.next,
                                                 op.run bs k.next + 1⟩] ++
                                 pv.tokens ++ t.tokens
                      members := (k.name, pv.value) :: t.members
                      next := t.next
                      moved := by have := t.moved; omega }
  | _ => .done { tokens := [], members := [], next := op.run bs i,
                 moved := by have := SkipOp.run_ge op bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document parse, parameterised by the skip.  Outcome priority is
the scalar parser's: input length, byte-order mark, syntax, token capacity. -/
def parseBytes_op (op : SkipOp) (l : Limits) (bs : Bytes) : ParseResult :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValue_op op bs (op.run bs 0) l.maxDepth with
    | .done p =>
        if op.run bs p.next < bs.length then
          .error (.invalid (.trailingData (op.run bs p.next)))
        else if p.tokens.length ≤ l.maxTokens then .ok ⟨bs, p.tokens⟩
        else .error .outOfCapacity
    | .fail e => .error e


/-! ### The scalar instance, and the substitution lemma

The comparison is made with the skip fixed to `skipFrom` and the law left
abstract, so both recursions compute at syntactically the same index.  It is the
parser's own well-founded induction: every recursive call is at a strictly
greater index, so the induction hypothesis is available at the callee's index,
and the branch structure is the parser's own.  No grammar case is reproved: each
branch only replaces a recursive call by its induction hypothesis.

That fixes the skip function but not the operation: `SkipOp.eq_scalar` shows any
`SkipOp` is this one up to its (propositional) law field, so the general lemmas
below are one `rw` away and mention no document. -/

/-- Every `SkipOp` is the scalar one: the difference can only be the proof that
the skip equals `skipFrom`, and that field is a proposition. -/
theorem SkipOp.eq_scalar (op : SkipOp) : op = SkipOp.scalar := by
  obtain ⟨run, law⟩ := op
  have hrun : run = skipFrom := funext (fun bs => funext (fun i => law bs i))
  subst hrun
  rfl

/-- The parameterised parser with the skip fixed to `skipFrom` and the law
abstract agrees with the reference recursion at every index and depth. -/
private theorem parseValue_aux (l : ∀ (bs : Bytes) (i : Nat), skipFrom bs i = skipFrom bs i)
    (bs : Bytes) :
    ∀ n (i depth : Nat), bs.length - i ≤ n →
      (parseValue_op ⟨skipFrom, l⟩ bs i depth = parseValue bs i depth ∧
       parseElemsTail_op ⟨skipFrom, l⟩ bs i depth = parseElemsTail bs i depth ∧
       parseMembersTail_op ⟨skipFrom, l⟩ bs i depth = parseMembersTail bs i depth) := by
  intro n
  induction n with
  | zero =>
    intro i depth hi
    have hge : bs.length ≤ i := by omega
    have hnone : bs[i]? = none := by
      cases h : bs[i]? with
      | none => rfl
      | some b => exact absurd (length_gt_of_get? h) (by omega)
    have hop : (⟨skipFrom, l⟩ : SkipOp).run bs i = i :=
      SkipOp.run_eq_self_of_le_length ⟨skipFrom, l⟩ hge
    have hskip : skipFrom bs i = i := hop
    have hnone' : bs[skipFrom bs i]? = none := by rw [hskip]; exact hnone
    refine ⟨?_, ?_, ?_⟩
    · rw [parseValue_op.eq_def, parseValue.eq_def]
      dsimp only
      rw [hnone]
    · rw [parseElemsTail_op.eq_def, parseElemsTail.eq_def]
      dsimp only
      rw [hnone']
    · rw [parseMembersTail_op.eq_def, parseMembersTail.eq_def]
      dsimp only
      rw [hnone']
  | succ n ih =>
    intro i depth hi
    refine ⟨?_, ?_, ?_⟩
    · rw [parseValue_op.eq_def, parseValue.eq_def]
      dsimp only
      cases hb : bs[i]? with
      | none => split <;> simp_all
      | some b =>
        split <;> simp_all
        all_goals (try subst b)
        all_goals (try (split <;> simp_all))
        all_goals (try subst b)
        case h_2.isFalse =>
          by_cases hcl : bs[skipFrom bs (i + 1)]? = some 0x5D
          · simp only [hcl, if_true, if_false]
          · simp only [hcl, if_true, if_false]
            rw [(ih (skipFrom bs (i + 1)) (depth - 1) (by
              have := skipFrom_ge bs (i + 1); omega)).1]
            rcases hcall : parseValue bs (skipFrom bs (i + 1)) (depth - 1) with pv | e
            · dsimp only
              rw [(ih pv.next (depth - 1) (by
                have := pv.consumed; have := skipFrom_ge bs (i + 1); omega)).2.1]
              rcases htail : parseElemsTail bs pv.next (depth - 1) with t | e
              · dsimp only <;> rfl
              · rfl
            · rfl
        case h_3.isFalse =>
          by_cases hcl : bs[skipFrom bs (i + 1)]? = some 0x7D
          · simp only [hcl, if_true, if_false]
          · simp only [hcl, if_true, if_false]
            rcases hkey : parseKey bs (skipFrom bs (i + 1)) with k | e
            · by_cases hcolon : bs[skipFrom bs k.next]? = some 0x3A
              · simp only [hcolon, if_true, if_false]
                rw [(ih (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) (by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := skipFrom_ge bs k.next
                  have h3 := k.consumed
                  have h4 := skipFrom_ge bs (i + 1)
                  have h5 := skipFrom_ge bs k.next
                  omega)).1]
                rcases hcall : parseValue bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) with pv | e
                · dsimp only
                  rw [(ih pv.next (depth - 1) (by
                    have h1 := pv.consumed
                    have h2 := skipFrom_ge bs (skipFrom bs k.next + 1)
                    have h3 := k.consumed
                    have h4 := skipFrom_ge bs (i + 1)
                    have h5 := skipFrom_ge bs k.next
                    omega)).2.2]
                  rcases htail : parseMembersTail bs pv.next (depth - 1) with t | e
                  · dsimp only <;> rfl
                  · rfl
                · rfl
              · simp only [hcolon, if_true, if_false]
            · rfl
    · rw [parseElemsTail_op.eq_def, parseElemsTail.eq_def]
      dsimp only
      cases hc : bs[skipFrom bs i]? with
      | none => split <;> simp_all
      | some c =>
        by_cases hcomma : c = 0x2C
        · rw [hcomma]
          split <;> simp_all
          rw [(ih (skipFrom bs (skipFrom bs i + 1)) depth (by
            have h1 := skipFrom_ge bs (skipFrom bs i + 1)
            have h2 := skipFrom_ge bs i
            omega)).1]
          rcases hcall : parseValue bs (skipFrom bs (skipFrom bs i + 1)) depth with pv | e
          · dsimp only
            rw [(ih pv.next depth (by
              have h1 := pv.consumed
              have h2 := skipFrom_ge bs (skipFrom bs i + 1)
              have h3 := skipFrom_ge bs i
              omega)).2.1]
            rcases htail : parseElemsTail bs pv.next depth with t | e
            · dsimp only <;> rfl
            · rfl
          · rfl
        · split <;> simp_all
    · rw [parseMembersTail_op.eq_def, parseMembersTail.eq_def]
      dsimp only
      cases hc : bs[skipFrom bs i]? with
      | none => split <;> simp_all
      | some c =>
        by_cases hcomma : c = 0x2C
        · rw [hcomma]
          split <;> simp_all
          rcases hkey : parseKey bs (skipFrom bs (skipFrom bs i + 1)) with k | e
          · by_cases hcolon : bs[skipFrom bs k.next]? = some 0x3A
            · simp only [hcolon, if_true, if_false]
              rw [(ih (skipFrom bs (skipFrom bs k.next + 1)) depth (by
                have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                have h2 := skipFrom_ge bs k.next
                have h3 := k.consumed
                have h4 := skipFrom_ge bs (skipFrom bs i + 1)
                have h5 := skipFrom_ge bs i
                omega)).1]
              rcases hcall : parseValue bs (skipFrom bs (skipFrom bs k.next + 1)) depth with pv | e
              · dsimp only
                rw [(ih pv.next depth (by
                  have h1 := pv.consumed
                  have h2 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h3 := k.consumed
                  have h4 := skipFrom_ge bs (skipFrom bs i + 1)
                  have h5 := skipFrom_ge bs i
                  have h6 := skipFrom_ge bs k.next
                  omega)).2.2]
                rcases htail : parseMembersTail bs pv.next depth with t | e
                · dsimp only <;> rfl
                · rfl
              · rfl
            · simp only [hcolon, if_true, if_false]
          · rfl
        · split <;> simp_all

/-- The parameterised value parser at the scalar skip is the reference parser, at
every index and depth. -/
theorem parseValue_op_scalar (bs : Bytes) (i depth : Nat) :
    parseValue_op SkipOp.scalar bs i depth = parseValue bs i depth :=
  (parseValue_aux (fun _ _ => rfl) bs (bs.length - i) i depth (Nat.le_refl _)).1

/-- The parameterised element tail at the scalar skip is the reference tail. -/
theorem parseElemsTail_op_scalar (bs : Bytes) (i depth : Nat) :
    parseElemsTail_op SkipOp.scalar bs i depth = parseElemsTail bs i depth :=
  (parseValue_aux (fun _ _ => rfl) bs (bs.length - i) i depth (Nat.le_refl _)).2.1

/-- The parameterised member tail at the scalar skip is the reference tail. -/
theorem parseMembersTail_op_scalar (bs : Bytes) (i depth : Nat) :
    parseMembersTail_op SkipOp.scalar bs i depth = parseMembersTail bs i depth :=
  (parseValue_aux (fun _ _ => rfl) bs (bs.length - i) i depth (Nat.le_refl _)).2.2

/-- The substitution lemma at the value parser: any operation satisfying the law
gives the reference parse, for every byte string, index and depth. -/
theorem parseValue_op_eq (op : SkipOp) (bs : Bytes) (i depth : Nat) :
    parseValue_op op bs i depth = parseValue bs i depth := by
  rw [SkipOp.eq_scalar op]
  exact parseValue_op_scalar bs i depth

/-- The substitution lemma at the element tail. -/
theorem parseElemsTail_op_eq (op : SkipOp) (bs : Bytes) (i depth : Nat) :
    parseElemsTail_op op bs i depth = parseElemsTail bs i depth := by
  rw [SkipOp.eq_scalar op]
  exact parseElemsTail_op_scalar bs i depth

/-- The substitution lemma at the member tail. -/
theorem parseMembersTail_op_eq (op : SkipOp) (bs : Bytes) (i depth : Nat) :
    parseMembersTail_op op bs i depth = parseMembersTail bs i depth := by
  rw [SkipOp.eq_scalar op]
  exact parseMembersTail_op_scalar bs i depth

/-- The value parser at an explicit scalar structure: the same instantiation with
the law left abstract, which is the shape the unfolded body presents. -/
theorem parseValue_op_lit (law : ∀ (bs : Bytes) (i : Nat), skipFrom bs i = skipFrom bs i)
    (bs : Bytes) (i depth : Nat) :
    parseValue_op ⟨skipFrom, law⟩ bs i depth = parseValue bs i depth := by
  rw [SkipOp.eq_scalar ⟨skipFrom, law⟩]
  exact parseValue_op_scalar bs i depth

/-- The whole-document parse at the scalar operation is the reference entry. -/
theorem parseBytes_op_scalar (l : Limits) (bs : Bytes) :
    parseBytes_op SkipOp.scalar l bs = parseBytes l bs := by
  rw [parseBytes_op.eq_def, parseBytes.eq_def]
  dsimp only [SkipOp.scalar] at *
  rw [parseValue_op_lit]
  rcases h : parseValue bs (skipFrom bs 0) l.maxDepth with p | e
  · rfl
  · rfl

/-- **The substitution lemma.**  The whole-document parse through any operation
satisfying the `SkipOp` law is the reference `parseBytes`, for every byte string
and every limit configuration. -/
theorem parseBytes_op_eq (op : SkipOp) (l : Limits) (bs : Bytes) :
    parseBytes_op op l bs = parseBytes l bs := by
  rw [SkipOp.eq_scalar op]
  exact parseBytes_op_scalar l bs

/-- Soundness at the parameterised entry: a successful parse yields a tape over
the same bytes whose decode is the grammar value, and a syntax refusal excludes
every valid document. -/
theorem parseRef_sound_op (op : SkipOp) (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytes_op op l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytes_op op l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v) := by
  rw [parseBytes_op_eq]
  exact parseRef_sound l bs

/-- Completeness at the parameterised entry: every valid document inside the
limits is parsed, by the same operation, to a tape denoting its interpretation. -/
theorem parseRef_complete_op (op : SkipOp) (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytes_op op l bs = .ok t ∧ t.input = bs ∧ decodeTape t = some v := by
  rw [parseBytes_op_eq]
  exact parseRef_complete l bs v hvalid hinput hdepth htokens

end LeanLLVM.JSON
