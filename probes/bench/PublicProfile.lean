/-
The public entry's phase profile.

It measures the same call as `PublicBench`, `parseBytes Limits.default bs`, and
then re-runs the parse through the same recursive descent with the token
payload replaced by a different accumulator, so one phase at a time can be
removed without changing the token stream the public entry returns:

  ref       the public entry itself;
  tape      the same descent building the same `List Token`, with the `Value`
            tree that `parseBytes` discards no longer constructed;
  tape-acc  `tape` with the token list assembled by a difference list instead
            of `List.append` at every node;
  count     `tape-acc` with no token constructors at all, only a token count.

All three rewrites emit the tokens in the same order, so `out_fnv` of `ref`,
`tape` and `tape-acc` must agree before their times are compared.  The scanner
calls the descent makes are replayed in isolation over the reference tape's own
spans: a string body scan for every string token, `numRunFrom`+`numLexB` for
every number token, `skipFrom` at every token boundary (a superset of the
descent's call sites, so an upper bound on the whitespace scan), and a rebuild
of the token list from its spans.

    leanllvm-json-public-profile [--reps N] [--artifact SHA256] [--scenario NAME]
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.Tape
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON.Profile

open LeanLLVM.JSON

/-! ### Corpora, identical to `PublicBench`'s -/

private def bytesOfChunks (chunks : List (List UInt8)) : Bytes :=
  ByteString.literal chunks.flatten

private def bytesOfString (s : String) : Bytes := s.toUTF8

private def arrayDoc (elem : List UInt8) (size : Nat) : Bytes :=
  let per := elem.length + 1
  let k := (size - 1) / per
  let pad := size - (k * per + 1)
  let body := (List.replicate (k - 1) (elem ++ [0x2C])).flatten ++ elem ++
    List.replicate pad 0x20
  bytesOfChunks [[0x5B], body, [0x5D]]

private def denseElem : List UInt8 :=
  "{\"id\":123,\"ok\":true,\"n\":null}".toUTF8.toList

private def escapedElem : List UInt8 :=
  "\"a\\u00E9\\n\\t\\\"\\\\b\"".toUTF8.toList

private def numericElem : List UInt8 :=
  "-12345678901234567890.5e-12".toUTF8.toList

private def nestedElem : List UInt8 :=
  List.replicate 64 0x5B ++ [0x30] ++ List.replicate 64 0x5D

def corpus : List (String × Bytes) :=
  [ ("small-number", bytesOfString "0"),
    ("small-array", bytesOfString "[1,2,3]"),
    ("small-object", bytesOfString "{\"a\":true}"),
    ("small-string", ByteString.literal [0x22, 0x68, 0xC3, 0xA9, 0x6C, 0x6C, 0x6F, 0x22]),
    ("small-1k-dense", arrayDoc denseElem 1024),
    ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-! ### The descent, specialised to each accumulator

The three definition groups below are `Parse.lean`'s recursive descent with the
`Value` tree removed and its token accumulator fixed: a `List Token`, a
difference list of tokens, and a token count.  They are one grammar and one set
of cursor proofs written three times, so a time difference between them is the
accumulator's work rather than a dictionary call. -/
inductive GResult (M : Type) where
  | ok (tokens : M)
  | error (e : ParseError)


namespace AccL

abbrev Tok := List Token

@[inline] def nilL : Tok := []

@[inline] def oneL : Token → Tok := fun t => [t]

@[inline] def appL : Tok → Tok → Tok := fun a b => a ++ b


structure ParsedL (src : Nat) where
  tokens : List Token
  next : Nat
  consumed : src < next

structure ArrayTailL (src : Nat) where
  tokens : List Token
  next : Nat
  moved : src ≤ next

structure ObjectTailL (src : Nat) where
  tokens : List Token
  next : Nat
  moved : src ≤ next

structure KeyG (src : Nat) where
  token : Token
  next : Nat
  consumed : src < next

def parseKeyNV (bs : Bytes) (i : Nat) : Step (KeyG i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : scanCharsEnd bs (i + 1) 0 with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok (_cs, stop) =>
          .done { token := .string ⟨i, stop.val⟩, next := stop.val,
                  consumed := by
                    obtain ⟨rest, hrest, hdrop⟩ := scanCharsEnd_sound hs
                    have hok : scanChars (bs.drop (i + 1)) = .ok (_cs, rest) := by
                      rw [scanChars_eq]; exact hrest
                    have hstr := (scanChars_iff _ _ _).mp hok
                    have hlt := strChars_suffix_lt hstr
                    rw [ByteString.length_drop] at hlt
                    have hlen : (bs.drop stop.val).length = bs.length - stop.val :=
                      ByteString.length_drop bs stop.val
                    rw [hdrop] at hlen
                    have hi : i < bs.length := length_gt_of_get? hb
                    have hle := stop.2
                    omega }
  | _ => .fail (.invalid (.unexpectedByte i (bs[i]?.getD 0)))

def parseStringL (bs : Bytes) (i : Nat) : Step (ParsedL i) :=
  match parseKeyNV bs i with
  | .fail e => .fail e
  | .done k =>
      .done { tokens := oneL k.token, next := k.next, consumed := k.consumed }

def parseNumberL (bs : Bytes) (i : Nat) :
    Step (ParsedL i) :=
  let lex := numRunFrom bs i
  if h : numLexB lex then
    .done { tokens := oneL (.number ⟨i, i + lex.length⟩), next := i + lex.length,
            consumed := by
              have hpos := numLexB_nonempty lex h
              have hlen := numRunFrom_length_le bs i
              omega }
  else .fail (.invalid (.badNumber i))

def parseLiteralL (bs : Bytes) (i : Nat) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedL i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      .done { tokens := oneL (match tag with
                               | .null => .null s
                               | .true => .bool true s
                               | .false => .bool false s),
              next := i + lit.length,
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueL (bs : Bytes) (i depth : Nat) :
    Step (ParsedL i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { tokens := appL (oneL (.punct .openBracket ⟨i, i + 1⟩))
                               (oneL (.punct .closeBracket ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseValueL bs first (depth - 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailL bs pv.next (depth - 1) with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { tokens := appL (oneL (.punct .openBracket ⟨i, i + 1⟩))
                                   (appL pv.tokens
                                     (appL t.tokens
                                       (oneL (.punct .closeBracket ⟨t.next, t.next + 1⟩))))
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
          .done { tokens := appL (oneL (.punct .openBrace ⟨i, i + 1⟩))
                               (oneL (.punct .closeBrace ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseKeyNV bs first with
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
              match parseValueL bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailL bs pv.next (depth - 1) with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { tokens := appL (oneL (.punct .openBrace ⟨i, i + 1⟩))
                                       (appL (oneL k.token)
                                         (appL (oneL (.punct .colon ⟨skipFrom bs k.next,
                                                                       skipFrom bs k.next + 1⟩))
                                           (appL pv.tokens
                                             (appL t.tokens
                                               (oneL (.punct .closeBrace ⟨t.next, t.next + 1⟩))))))
                            next := t.next + 1
                            consumed := by
                              have := t.moved
                              omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringL bs i
  | some 0x74 => parseLiteralL bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
  | some 0x66 =>
      parseLiteralL bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false (by decide)
  | some 0x6E =>
      parseLiteralL bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberL bs i
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailL (bs : Bytes) (i depth : Nat) :
    Step (ArrayTailL i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueL bs (skipFrom bs (skipFrom bs i + 1)) depth with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailL bs pv.next depth with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := appL (oneL (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                             (appL pv.tokens t.tokens)
                  next := t.next
                  moved := by have := t.moved; omega }
  | _ => .done { tokens := nilL, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailL (bs : Bytes) (i depth : Nat) :
    Step (ObjectTailL i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyNV bs (skipFrom bs (skipFrom bs i + 1)) with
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
          match parseValueL bs (skipFrom bs (skipFrom bs k.next + 1)) depth with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailL bs pv.next depth with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := appL (oneL (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                                 (appL (oneL k.token)
                                   (appL (oneL (.punct .colon ⟨skipFrom bs k.next,
                                                                 skipFrom bs k.next + 1⟩))
                                     (appL pv.tokens t.tokens)))
                      next := t.next
                      moved := by have := t.moved; omega }
  | _ => .done { tokens := nilL, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document walk with the same outcome priority as `parseBytes`; the
token-capacity check is applied by each wrapper, after the accumulator is
observed. -/
def parseWithL (l : Limits) (bs : Bytes) : GResult (List Token) :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueL bs (skipFrom bs 0) l.maxDepth with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else .ok p.tokens
    | .fail e => .error e

end AccL

namespace AccA

abbrev Tok := List Token → List Token

@[inline] def nilA : Tok := id

@[inline] def oneA : Token → Tok := fun t acc => t :: acc

@[inline] def appA : Tok → Tok → Tok := fun f g acc => f (g acc)


structure ParsedA (src : Nat) where
  tokens : List Token → List Token
  next : Nat
  consumed : src < next

structure ArrayTailA (src : Nat) where
  tokens : List Token → List Token
  next : Nat
  moved : src ≤ next

structure ObjectTailA (src : Nat) where
  tokens : List Token → List Token
  next : Nat
  moved : src ≤ next

structure KeyG (src : Nat) where
  token : Token
  next : Nat
  consumed : src < next

def parseKeyNV (bs : Bytes) (i : Nat) : Step (KeyG i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : scanCharsEnd bs (i + 1) 0 with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok (_cs, stop) =>
          .done { token := .string ⟨i, stop.val⟩, next := stop.val,
                  consumed := by
                    obtain ⟨rest, hrest, hdrop⟩ := scanCharsEnd_sound hs
                    have hok : scanChars (bs.drop (i + 1)) = .ok (_cs, rest) := by
                      rw [scanChars_eq]; exact hrest
                    have hstr := (scanChars_iff _ _ _).mp hok
                    have hlt := strChars_suffix_lt hstr
                    rw [ByteString.length_drop] at hlt
                    have hlen : (bs.drop stop.val).length = bs.length - stop.val :=
                      ByteString.length_drop bs stop.val
                    rw [hdrop] at hlen
                    have hi : i < bs.length := length_gt_of_get? hb
                    have hle := stop.2
                    omega }
  | _ => .fail (.invalid (.unexpectedByte i (bs[i]?.getD 0)))

def parseStringA (bs : Bytes) (i : Nat) : Step (ParsedA i) :=
  match parseKeyNV bs i with
  | .fail e => .fail e
  | .done k =>
      .done { tokens := oneA k.token, next := k.next, consumed := k.consumed }

def parseNumberA (bs : Bytes) (i : Nat) :
    Step (ParsedA i) :=
  let lex := numRunFrom bs i
  if h : numLexB lex then
    .done { tokens := oneA (.number ⟨i, i + lex.length⟩), next := i + lex.length,
            consumed := by
              have hpos := numLexB_nonempty lex h
              have hlen := numRunFrom_length_le bs i
              omega }
  else .fail (.invalid (.badNumber i))

def parseLiteralA (bs : Bytes) (i : Nat) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedA i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      .done { tokens := oneA (match tag with
                               | .null => .null s
                               | .true => .bool true s
                               | .false => .bool false s),
              next := i + lit.length,
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueA (bs : Bytes) (i depth : Nat) :
    Step (ParsedA i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { tokens := appA (oneA (.punct .openBracket ⟨i, i + 1⟩))
                               (oneA (.punct .closeBracket ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseValueA bs first (depth - 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailA bs pv.next (depth - 1) with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { tokens := appA (oneA (.punct .openBracket ⟨i, i + 1⟩))
                                   (appA pv.tokens
                                     (appA t.tokens
                                       (oneA (.punct .closeBracket ⟨t.next, t.next + 1⟩))))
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
          .done { tokens := appA (oneA (.punct .openBrace ⟨i, i + 1⟩))
                               (oneA (.punct .closeBrace ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseKeyNV bs first with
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
              match parseValueA bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailA bs pv.next (depth - 1) with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { tokens := appA (oneA (.punct .openBrace ⟨i, i + 1⟩))
                                       (appA (oneA k.token)
                                         (appA (oneA (.punct .colon ⟨skipFrom bs k.next,
                                                                       skipFrom bs k.next + 1⟩))
                                           (appA pv.tokens
                                             (appA t.tokens
                                               (oneA (.punct .closeBrace ⟨t.next, t.next + 1⟩))))))
                            next := t.next + 1
                            consumed := by
                              have := t.moved
                              omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringA bs i
  | some 0x74 => parseLiteralA bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
  | some 0x66 =>
      parseLiteralA bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false (by decide)
  | some 0x6E =>
      parseLiteralA bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberA bs i
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailA (bs : Bytes) (i depth : Nat) :
    Step (ArrayTailA i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueA bs (skipFrom bs (skipFrom bs i + 1)) depth with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailA bs pv.next depth with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := appA (oneA (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                             (appA pv.tokens t.tokens)
                  next := t.next
                  moved := by have := t.moved; omega }
  | _ => .done { tokens := nilA, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailA (bs : Bytes) (i depth : Nat) :
    Step (ObjectTailA i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyNV bs (skipFrom bs (skipFrom bs i + 1)) with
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
          match parseValueA bs (skipFrom bs (skipFrom bs k.next + 1)) depth with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailA bs pv.next depth with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := appA (oneA (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                                 (appA (oneA k.token)
                                   (appA (oneA (.punct .colon ⟨skipFrom bs k.next,
                                                                 skipFrom bs k.next + 1⟩))
                                     (appA pv.tokens t.tokens)))
                      next := t.next
                      moved := by have := t.moved; omega }
  | _ => .done { tokens := nilA, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document walk with the same outcome priority as `parseBytes`; the
token-capacity check is applied by each wrapper, after the accumulator is
observed. -/
def parseWithA (l : Limits) (bs : Bytes) : GResult (List Token → List Token) :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueA bs (skipFrom bs 0) l.maxDepth with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else .ok p.tokens
    | .fail e => .error e

end AccA

namespace AccC

abbrev Tok := Nat

@[inline] def nilC : Tok := 0

@[inline] def oneC : Token → Tok := fun _ => 1

@[inline] def appC : Tok → Tok → Tok := fun a b => a + b


structure ParsedC (src : Nat) where
  tokens : Nat
  next : Nat
  consumed : src < next

structure ArrayTailC (src : Nat) where
  tokens : Nat
  next : Nat
  moved : src ≤ next

structure ObjectTailC (src : Nat) where
  tokens : Nat
  next : Nat
  moved : src ≤ next

structure KeyG (src : Nat) where
  token : Token
  next : Nat
  consumed : src < next

def parseKeyNV (bs : Bytes) (i : Nat) : Step (KeyG i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : scanCharsEnd bs (i + 1) 0 with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok (_cs, stop) =>
          .done { token := .string ⟨i, stop.val⟩, next := stop.val,
                  consumed := by
                    obtain ⟨rest, hrest, hdrop⟩ := scanCharsEnd_sound hs
                    have hok : scanChars (bs.drop (i + 1)) = .ok (_cs, rest) := by
                      rw [scanChars_eq]; exact hrest
                    have hstr := (scanChars_iff _ _ _).mp hok
                    have hlt := strChars_suffix_lt hstr
                    rw [ByteString.length_drop] at hlt
                    have hlen : (bs.drop stop.val).length = bs.length - stop.val :=
                      ByteString.length_drop bs stop.val
                    rw [hdrop] at hlen
                    have hi : i < bs.length := length_gt_of_get? hb
                    have hle := stop.2
                    omega }
  | _ => .fail (.invalid (.unexpectedByte i (bs[i]?.getD 0)))

def parseStringC (bs : Bytes) (i : Nat) : Step (ParsedC i) :=
  match parseKeyNV bs i with
  | .fail e => .fail e
  | .done k =>
      .done { tokens := oneC k.token, next := k.next, consumed := k.consumed }

def parseNumberC (bs : Bytes) (i : Nat) :
    Step (ParsedC i) :=
  let lex := numRunFrom bs i
  if h : numLexB lex then
    .done { tokens := oneC (.number ⟨i, i + lex.length⟩), next := i + lex.length,
            consumed := by
              have hpos := numLexB_nonempty lex h
              have hlen := numRunFrom_length_le bs i
              omega }
  else .fail (.invalid (.badNumber i))

def parseLiteralC (bs : Bytes) (i : Nat) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedC i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      .done { tokens := oneC (match tag with
                               | .null => .null s
                               | .true => .bool true s
                               | .false => .bool false s),
              next := i + lit.length,
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueC (bs : Bytes) (i depth : Nat) :
    Step (ParsedC i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { tokens := appC (oneC (.punct .openBracket ⟨i, i + 1⟩))
                               (oneC (.punct .closeBracket ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseValueC bs first (depth - 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailC bs pv.next (depth - 1) with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { tokens := appC (oneC (.punct .openBracket ⟨i, i + 1⟩))
                                   (appC pv.tokens
                                     (appC t.tokens
                                       (oneC (.punct .closeBracket ⟨t.next, t.next + 1⟩))))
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
          .done { tokens := appC (oneC (.punct .openBrace ⟨i, i + 1⟩))
                               (oneC (.punct .closeBrace ⟨first, first + 1⟩))
                  next := first + 1
                  consumed := by omega }
        else
          match parseKeyNV bs first with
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
              match parseValueC bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailC bs pv.next (depth - 1) with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { tokens := appC (oneC (.punct .openBrace ⟨i, i + 1⟩))
                                       (appC (oneC k.token)
                                         (appC (oneC (.punct .colon ⟨skipFrom bs k.next,
                                                                       skipFrom bs k.next + 1⟩))
                                           (appC pv.tokens
                                             (appC t.tokens
                                               (oneC (.punct .closeBrace ⟨t.next, t.next + 1⟩))))))
                            next := t.next + 1
                            consumed := by
                              have := t.moved
                              omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringC bs i
  | some 0x74 => parseLiteralC bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) .true (by decide)
  | some 0x66 =>
      parseLiteralC bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) .false (by decide)
  | some 0x6E =>
      parseLiteralC bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberC bs i
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailC (bs : Bytes) (i depth : Nat) :
    Step (ArrayTailC i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueC bs (skipFrom bs (skipFrom bs i + 1)) depth with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailC bs pv.next depth with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := appC (oneC (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                             (appC pv.tokens t.tokens)
                  next := t.next
                  moved := by have := t.moved; omega }
  | _ => .done { tokens := nilC, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailC (bs : Bytes) (i depth : Nat) :
    Step (ObjectTailC i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyNV bs (skipFrom bs (skipFrom bs i + 1)) with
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
          match parseValueC bs (skipFrom bs (skipFrom bs k.next + 1)) depth with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailC bs pv.next depth with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := appC (oneC (.punct .comma ⟨skipFrom bs i, skipFrom bs i + 1⟩))
                                 (appC (oneC k.token)
                                   (appC (oneC (.punct .colon ⟨skipFrom bs k.next,
                                                                 skipFrom bs k.next + 1⟩))
                                     (appC pv.tokens t.tokens)))
                      next := t.next
                      moved := by have := t.moved; omega }
  | _ => .done { tokens := nilC, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document walk with the same outcome priority as `parseBytes`; the
token-capacity check is applied by each wrapper, after the accumulator is
observed. -/
def parseWithC (l : Limits) (bs : Bytes) : GResult (Nat) :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueC bs (skipFrom bs 0) l.maxDepth with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else .ok p.tokens
    | .fail e => .error e

end AccC

/-- The two token-producing specialisations, with the same capacity check
`parseBytes` applies. -/
def runTapeL (l : Limits) (bs : Bytes) : Option (List Token) :=
  match AccL.parseWithL l bs with
  | .ok ts => if ts.length ≤ l.maxTokens then some ts else none
  | .error _ => none

def runTapeA (l : Limits) (bs : Bytes) : Option (List Token) :=
  match AccA.parseWithA l bs with
  | .ok f => let ts := f []; if ts.length ≤ l.maxTokens then some ts else none
  | .error _ => none

/-- The count specialisation: no token constructor is allocated. -/
def runCountC (l : Limits) (bs : Bytes) : Option Nat :=
  match AccC.parseWithC l bs with
  | .ok n => if n ≤ l.maxTokens then some n else none
  | .error _ => none

/-! ### Digests and spans -/

private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * 1099511628211

private def fnvNat (h : UInt64) (n : Nat) : UInt64 :=
  fnvByte (fnvByte (fnvByte (fnvByte h (UInt8.ofNat (n % 256)))
    (UInt8.ofNat ((n / 256) % 256)))
    (UInt8.ofNat ((n / 65536) % 256)))
    (UInt8.ofNat ((n / 16777216) % 256))

private def fnvBytes (h : UInt64) (bs : Bytes) : UInt64 :=
  bs.data.foldl (fun h b => fnvByte h b) h

private def seed : UInt64 := 14695981039346656037

private def tokenDigest (h : UInt64) (t : Token) : UInt64 :=
  let s := t.span
  let h := fnvNat (fnvNat h s.start) s.stop
  match t with
  | .punct k _ => fnvByte h k.byte
  | .null _ => fnvByte h 0x6E
  | .bool b _ => fnvByte h (if b then 0x74 else 0x66)
  | .number _ => fnvByte h 0x23
  | .string _ => fnvByte h 0x22

def tokenDigestOf (doc : Bytes) (ts : List Token) : UInt64 :=
  ts.foldl tokenDigest (fnvByte (fnvBytes seed doc) 0x01)

def refDigest (doc : Bytes) (r : ParseResult) : UInt64 :=
  match r with
  | .ok t => tokenDigestOf doc t.tokens
  | .error e => fnvBytes (fnvByte (fnvBytes seed doc) 0x00) (repr e).pretty.toUTF8

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-- One token's kind and span, as an array element the rebuild replay can use. -/
abbrev Desc := UInt8 × Nat × Nat

def descOf (t : Token) : Desc :=
  let s := t.span
  let tag : UInt8 :=
    match t with
    | .punct k _ =>
        match k with
        | .openBracket => 0 | .closeBracket => 1 | .openBrace => 2
        | .closeBrace => 3 | .comma => 4 | .colon => 5
    | .null _ => 6
    | .bool true _ => 7
    | .bool false _ => 8
    | .number _ => 9
    | .string _ => 10
  (tag, s.start, s.stop)

def mkToken (tag : UInt8) (s e : Nat) : Token :=
  let sp : Span := ⟨s, e⟩
  match tag with
  | 0 => .punct .openBracket sp
  | 1 => .punct .closeBracket sp
  | 2 => .punct .openBrace sp
  | 3 => .punct .closeBrace sp
  | 4 => .punct .comma sp
  | 5 => .punct .colon sp
  | 6 => .null sp
  | 7 => .bool true sp
  | 8 => .bool false sp
  | 9 => .number sp
  | _ => .string sp

def rebuildTokens (a : Array Desc) : List Token :=
  a.foldr (fun (tag, s, e) rest => mkToken tag s e :: rest) []

/-! ### Timing -/

structure Stat where
  median : Nat
  p25 : Nat
  p75 : Nat
  lo : Nat
  hi : Nat
  times : List Nat
deriving Repr

private def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0
  else sorted[(p * (sorted.size - 1)) / 100]!

private def statOf (times : Array Nat) : Stat :=
  let sorted := times.qsort (· < ·)
  { median := percentile sorted 50
    p25 := percentile sorted 25
    p75 := percentile sorted 75
    lo := if sorted.isEmpty then 0 else sorted[0]!
    hi := if sorted.isEmpty then 0 else sorted[sorted.size - 1]!
    times := times.toList }

/-- The per-repetition bodies.  Each is one `IO` action mirroring `PublicBench`'s
`oneRep`: the clock reads bracket the parse, and the force value is bound before
the second read. -/
private def oneRef (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneTape (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match runTapeL Limits.default doc with
    | some ts => ts.length
    | none => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneTapeAcc (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match runTapeA Limits.default doc with
    | some ts => ts.length
    | none => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneCount (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := (runCountC Limits.default doc).getD 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

/-- The public entry with an earlier parsed tape held live across the call.  A
harness that evaluates a later digest parse before its timed loop (Lean floats
the pure `let` ahead of the loop) measures this condition, so the row isolates
the cost that condition adds to the entry's own time. -/
private def oneRefLive (p : Bytes × List Token) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default p.1
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  let held := p.2.length
  pure (t1 - t0, n + held % 2)

/-- Time `reps` calls of an `IO` action after one warmup.  The action is a
function argument of a non-inlined definition, so the loop cannot hoist a pure
parse body out of the repetition.  The action's second component is summed and
printed so a result the compiler could discard cannot appear as a fast row. -/
@[noinline] def collect {α : Type} (reps : Nat) (act : α → IO (Nat × Nat))
    (x : α) : IO (Stat × Nat) := do
  let (_, warm) ← act x
  let mut times : Array Nat := #[]
  let mut acc := warm
  for _ in List.range reps do
    let (dt, v) ← act x
    times := times.push dt
    acc := acc + v
  pure (statOf times, acc)

/-! ### Replay work -/

/-- One `scanCharsEnd` for every string token, exactly as the descent calls it.
The head of the decoded list is observed, so the scan's allocation stays in the
measured region. -/
def replayStrings (doc : Bytes) (starts : Array Nat) : Nat :=
  starts.foldl (fun acc s =>
    match scanCharsEnd doc (s + 1) 0 with
    | .ok (cs, _) => match cs with
        | [] => acc + 1
        | c :: _ => acc + c + 1
    | .error _ => acc) 0

/-- One `numRunFrom`+`numLexB` for every number token, exactly as `parseNumber`
calls them. -/
def replayNumbers (doc : Bytes) (starts : Array Nat) : Nat :=
  starts.foldl (fun acc s =>
    let lex := numRunFrom doc s
    if numLexB lex then acc + lex.length + 1 else acc) 0

/-- `skipFrom` at every token boundary: every index the descent can call it at is
a token start or stop, so this is an upper bound on the whitespace scan. -/
def replaySkip (doc : Bytes) (bounds : Array Nat) : Nat :=
  bounds.foldl (fun acc i => acc + skipFrom doc i) 0

private def oneStrings (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayStrings p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneNumbers (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayNumbers p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneSkip (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replaySkip p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneBuild (descs : Array Desc) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := (rebuildTokens descs).length
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

/-! ### Driver -/

structure Config where
  reps : Nat := 9
  artifact : String := "unrecorded"
  only : Option String := none

private def parseArgs (c : Config) : List String → Config
  | [] => c
  | "--reps" :: n :: rest => parseArgs { c with reps := n.toNat! } rest
  | "--artifact" :: a :: rest => parseArgs { c with artifact := a } rest
  | "--scenario" :: s :: rest => parseArgs { c with only := some s } rest
  | _ :: rest => parseArgs c rest
termination_by l => l.length

private def row (name variant : String) (artifact : String) (bytes tokens : Nat)
    (st : Stat) (outFnv : Option UInt64) (extra : String) : IO Unit :=
  let fnvPart := match outFnv with
    | some h => s!" out_fnv={hex h}"
    | none => ""
  IO.println s!"scenario={name} variant={variant} bytes={bytes} tokens={tokens} artifact_sha256={artifact} reps={st.times.length} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} spread_ns={st.hi - st.lo}{fnvPart}{extra}"

private def kindsOf (ts : List Token) : Nat × Nat × Array Nat × Array Nat × Array Nat :=
  Id.run do
    let mut strings : Array Nat := #[]
    let mut numbers : Array Nat := #[]
    let mut bounds : Array Nat := #[]
    for t in ts do
      let s := t.span
      match t with
      | .string _ => strings := strings.push s.start
      | .number _ => numbers := numbers.push s.start
      | _ => pure ()
      bounds := bounds.push s.start |>.push s.stop
    return (ts.length, strings.size + numbers.size, strings, numbers, bounds)

private def runScenario (c : Config) (name : String) (doc : Bytes) : IO Unit := do
  IO.println s!"scenario_doc={name} bytes={doc.length} doc_fnv={hex (fnvBytes seed doc)}"
  -- Every parse measurement runs before any parsed tape is bound, so no earlier
  -- result is live across the timed region.
  let (refStat, refAcc) ← collect c.reps oneRef doc
  let (tapeStat, _) ← collect c.reps oneTape doc
  let (accStat, _) ← collect c.reps oneTapeAcc doc
  let (countStat, _) ← collect c.reps oneCount doc

  -- The reference tape supplies the digests and the replay inputs.
  let refResult := parseBytes Limits.default doc
  let refOk := match refResult with | .ok _ => 1 | .error _ => 0
  let refToks := match refResult with | .ok t => t.tokens | .error _ => []
  let refOut := refDigest doc refResult
  let (nToks, nScanTokens, stringStarts, numberStarts, bounds) := kindsOf refToks
  let descs := refToks.toArray.map descOf

  let tapeToks := (runTapeL Limits.default doc).getD []
  let tapeOut := tokenDigestOf doc tapeToks
  let accToks := (runTapeA Limits.default doc).getD []
  let accOut := tokenDigestOf doc accToks
  let countN := (runCountC Limits.default doc).getD 0

  row name "ref" c.artifact doc.length refToks.length refStat (some refOut)
    s!" ok={refOk} acc={refAcc % 1000}"
  row name "tape" c.artifact doc.length tapeToks.length tapeStat (some tapeOut)
    s!" same_out={(tapeOut == refOut)}"
  row name "tape-acc" c.artifact doc.length accToks.length accStat (some accOut)
    s!" same_out={(accOut == refOut)}"
  row name "count" c.artifact doc.length countN countStat none
    s!" same_count={(countN == refToks.length)}"

  -- The replays read the reference tape's spans; the tape itself is dead once
  -- the descriptor array is built.
  let (stringStat, stringSum) ← collect c.reps oneStrings (doc, stringStarts)
  row name "replay-string" c.artifact doc.length nToks stringStat none
    s!" calls={stringStarts.size} checksum={stringSum}"

  let (numberStat, numberSum) ← collect c.reps oneNumbers (doc, numberStarts)
  row name "replay-number" c.artifact doc.length nToks numberStat none
    s!" calls={numberStarts.size} checksum={numberSum}"

  let (skipStat, skipSum) ← collect c.reps oneSkip (doc, bounds)
  row name "replay-skip" c.artifact doc.length nToks skipStat none
    s!" calls={bounds.size} checksum={skipSum}"

  let (buildStat, _) ← collect c.reps oneBuild descs
  let built := rebuildTokens descs
  let buildOut := tokenDigestOf doc built
  row name "replay-tokens" c.artifact doc.length nToks buildStat (some buildOut)
    s!" same_out={(buildOut == refOut)} n_scan_tokens={nScanTokens}"

  -- Last, because it is the one row that keeps an earlier tape live.
  let heldToks := (match parseBytes Limits.default doc with
    | .ok t => t.tokens
    | .error _ => [])
  let (liveStat, _) ← collect c.reps oneRefLive (doc, heldToks)
  row name "ref-live" c.artifact doc.length heldToks.length liveStat (some refOut)
    s!" same_out=true"

def main (args : List String) : IO Unit := do
  let c := parseArgs {} args
  IO.println s!"entry=parseBytes limits=default maxInput={Limits.default.maxInput} maxDepth={Limits.default.maxDepth} maxTokens={Limits.default.maxTokens} artifact_sha256={c.artifact} reps={c.reps}"
  for entry in corpus do
    let (name, doc) := entry
    match c.only with
    | some s => if s == name then runScenario c name doc
    | none => runScenario c name doc

end LeanLLVM.JSON.Profile

open LeanLLVM.JSON.Profile

def main (args : List String) : IO Unit := LeanLLVM.JSON.Profile.main args
