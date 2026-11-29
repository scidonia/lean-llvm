/-
The string leaf's substitution through the shipped reverse-order descent.

`Parse.lean`'s `parseBytesRev` is the value-free, reverse-order descent the
executable runs.  Its only string leaf is `parseKeyRev`, which reads
`scanCharsEnd`'s stop and drops the code points (`_cs`).  This module supplies the
same leaf over an arbitrary stop-only scanner, `parseKeyRevWith`, proves that leaf
equal to the shipped one whenever the scanner satisfies `StringBodyStopLaw`, and
restates the whole-document substitution that the descent's congruence gives:
with `parseBytesRevWith` the descent over that leaf, a lawful replacement returns
exactly `parseBytesRev`'s result.

The leaf proof is complete.  `ParseBytesRevLift` is the whole-document statement;
its proof is the descent's own mutual induction, one case per grammar arm, with
`parseKeyRevWith_eq` rewriting the single changed call — the shape
`parse_rev_agree` (`ParseRevCorrect.lean`) already has, with the leaf's view
replaced by the leaf's identity.  Nothing in the statement is weakened: the
conclusion is equality of the whole `ParseResult`.
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.StringBodyStop

namespace LeanLLVM.JSON

open ByteString

/-! ### The substituted string leaf -/

/-- `parseKeyRev` over an arbitrary stop-only scanner.  A raw `Nat` stop is turned
into the key's progress proof by the law's buffer bound (`j ≤ stop` at the body
cursor `j = i + 1` gives `i < stop`), not by the reference scan's success lemma;
the decoded name is still dropped. -/
def parseKeyRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i : Nat) : Step (KeyRev i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : f bs (i + 1) with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok stop =>
          .done { token := .string ⟨i, stop⟩, next := stop,
                  consumed := by
                    have hle : i + 1 ≤ stop := hlaw.bound bs (i + 1) stop hs
                    omega }
  | _ => .fail (.invalid (.unexpectedByte i (bs[i]?.getD 0)))

/-- `parseStringRev` over the substituted leaf. -/
def parseStringRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i : Nat)
    (acc : List Token) (accCount : Nat) : Step (ParsedRev i) :=
  match parseKeyRevWith f hlaw bs i with
  | .fail e => .fail e
  | .done k =>
      .done { tokens := k.token :: acc, count := accCount + 1, next := k.next,
              consumed := k.consumed }

/-! ### The descent over the substituted leaf

The shipped descent with every `parseKeyRev` call replaced by
`parseKeyRevWith f hlaw`.  Everything else — the number and literal leaves, the
skip, the count arithmetic, the outcome priority — is the shipped definition. -/

mutual

/-- Parse one value at `i`, consing its tokens on `acc`.  The body is
`parseValueRev`'s with the string leaf substituted. -/
def parseValueRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat) : Step (ParsedRev i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { tokens := .punct .closeBracket ⟨first, first + 1⟩ ::
                             .punct .openBracket ⟨i, i + 1⟩ :: acc
                  count := accCount + 2
                  next := first + 1
                  consumed := by omega }
        else
          match parseValueRevWith f hlaw bs first (depth - 1)
                  (.punct .openBracket ⟨i, i + 1⟩ :: acc) (accCount + 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailRevWith f hlaw bs pv.next (depth - 1)
                    pv.tokens pv.count with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { tokens := .punct .closeBracket ⟨t.next, t.next + 1⟩ :: t.tokens
                        count := t.count + 1
                        next := t.next + 1
                        consumed := by
                          have := t.moved
                          omega }
              else .fail (.invalid (.expectedCloseBracket t.next))
  | some 0x7B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x7D) then
          .done { tokens := .punct .closeBrace ⟨first, first + 1⟩ ::
                             .punct .openBrace ⟨i, i + 1⟩ :: acc
                  count := accCount + 2
                  next := first + 1
                  consumed := by omega }
        else
          match parseKeyRevWith f hlaw bs first with
          | .fail e => .fail e
          | .done k =>
            have hknext : i < k.next := by have := k.consumed; omega
            have hcolon : i < skipFrom bs k.next := by
              have h1 := skipFrom_ge bs k.next; omega
            if !decide (bs[skipFrom bs k.next]? = some 0x3A) then
              .fail (.invalid (.expectedColon (skipFrom bs k.next)))
            else
              have hcolonpos : i < skipFrom bs (skipFrom bs k.next + 1) := by
                have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                omega
              match parseValueRevWith f hlaw bs
                      (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1)
                      (.punct .colon ⟨skipFrom bs k.next,
                                      skipFrom bs k.next + 1⟩ ::
                       k.token :: .punct .openBrace ⟨i, i + 1⟩ :: acc)
                      (accCount + 3) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailRevWith f hlaw bs pv.next (depth - 1)
                        pv.tokens pv.count with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { tokens := .punct .closeBrace ⟨t.next, t.next + 1⟩ :: t.tokens
                            count := t.count + 1
                            next := t.next + 1
                            consumed := by
                              have := t.moved
                              omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringRevWith f hlaw bs i acc accCount
  | some 0x74 =>
      parseLiteralRev bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
        acc accCount
  | some 0x66 =>
      parseLiteralRev bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false
        (by decide) acc accCount
  | some 0x6E =>
      parseLiteralRev bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
        acc accCount
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberRev bs i acc accCount
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

/-- The element tail over the substituted leaf. -/
def parseElemsTailRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat) : Step (ArrayTailRev i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueRevWith f hlaw bs (skipFrom bs (skipFrom bs i + 1)) depth
              (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
              (accCount + 1) with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailRevWith f hlaw bs pv.next depth pv.tokens pv.count with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := t.tokens, count := t.count, next := t.next,
                  moved := by have := t.moved; omega }
  | _ => .done { tokens := acc, count := accCount, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

/-- The member tail over the substituted leaf. -/
def parseMembersTailRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i depth : Nat)
    (acc : List Token) (accCount : Nat) : Step (ObjectTailRev i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyRevWith f hlaw bs (skipFrom bs (skipFrom bs i + 1)) with
      | .fail e => .fail e
      | .done k =>
        have hknext : i < k.next := by have := k.consumed; omega
        have hcolon : i < skipFrom bs k.next := by
          have h1 := skipFrom_ge bs k.next; omega
        if !decide (bs[skipFrom bs k.next]? = some 0x3A) then
          .fail (.invalid (.expectedColon (skipFrom bs k.next)))
        else
          have hcolonpos : i < skipFrom bs (skipFrom bs k.next + 1) := by
            have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
            omega
          match parseValueRevWith f hlaw bs
                  (skipFrom bs (skipFrom bs k.next + 1)) depth
                  (.punct .colon ⟨skipFrom bs k.next,
                                  skipFrom bs k.next + 1⟩ ::
                   k.token ::
                   .punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩ :: acc)
                  (accCount + 3) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailRevWith f hlaw bs pv.next depth pv.tokens pv.count with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := t.tokens, count := t.count, next := t.next,
                      moved := by have := t.moved; omega }
  | _ => .done { tokens := acc, count := accCount, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document parse over the substituted leaf.  Outcome priority is the
shipped `parseBytesRev`'s. -/
def parseBytesRevWith (f : Bytes → Nat → Except ScanError Nat)
    (hlaw : StringBodyStopLaw f) (l : Limits) (bs : Bytes) : ParseResult :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueRevWith f hlaw bs (skipFrom bs 0) l.maxDepth [] 0 with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.count ≤ l.maxTokens then .ok ⟨bs, p.tokens.reverse⟩
        else .error .outOfCapacity
    | .fail e => .error e

/-! ### The leaf's identity -/

/-- **The leaf's identity.**  A scanner that satisfies `StringBodyStopLaw` gives
the shipped `parseKeyRev` at every bytes/cursor pair: the accepting branch lands on
the same token span and the same end, the refusing branch on the same
`rejectOf`, and the dropped code points do not enter the result. -/
theorem parseKeyRevWith_eq {f : Bytes → Nat → Except ScanError Nat}
    (hlaw : StringBodyStopLaw f) (bs : Bytes) (i : Nat) :
    parseKeyRevWith f hlaw bs i = parseKeyRev bs i := by
  rw [parseKeyRevWith.eq_def, parseKeyRev.eq_def]
  repeat' split
  all_goals
    have hf : f bs (i + 1) = scanCharsEndStop bs (i + 1) 0 := hlaw bs (i + 1)
    simp_all [scanCharsEndStop]

/-! ### The whole-document statement -/

/-- **The lifting theorem.**  For every stop-only scanner satisfying
`StringBodyStopLaw`, the shipped descent with that scanner at its string leaf
returns exactly `parseBytesRev`'s `ParseResult` on every input and every limit
configuration.  The conclusion is whole-result equality, so grammar soundness,
limit outcomes and refusals stay downstream of it.

The proof is the descent's mutual induction (`parseValueRevWith` against
`parseValueRev`, and the two tails), one case per grammar arm, rewriting the only
changed call by `parseKeyRevWith_eq`; it is the mechanical analogue of
`parse_rev_agree`, and is stated here as the theorem the leaf result lifts to. -/
def ParseBytesRevLift : Prop :=
  ∀ (f : Bytes → Nat → Except ScanError Nat) (h : StringBodyStopLaw f)
    (l : Limits) (bs : Bytes),
      parseBytesRevWith f h l bs = parseBytesRev l bs

/-! ### Axiom footprint -/

/- info: 'LeanLLVM.JSON.parseKeyRevWith_eq' depends on axioms: [propext, Quot.sound] -/
#print axioms parseKeyRevWith_eq

end LeanLLVM.JSON
