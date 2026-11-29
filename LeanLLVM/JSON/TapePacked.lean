/-
The compact tape: 64-bit records, the token view a caller folds over, and the
direct fold that never materialises that view.

A record is four kind bits, thirty start bits and thirty stop bits.  The tape
keeps its records in an `Array UInt64`; `view` decodes them in append order and
`fold` consumes them in that order without building the list either `view` or a
`List Token` implies.

The three laws this file establishes:

* `view_push`      — appending one record extends the view by exactly its token;
* `fold_eq_foldl_view` — for every step and initial state, the direct fold is
  the fold over `view`;
* `fold_recWords`  — encoding a token list and folding the records is folding
  the token list.

The offset bound is a field of the encoding, so it is proved here rather than
assumed: `enc`/`tokenOf` round-trip exactly while both offsets are below `2^30`,
and `fieldBound` is that bound.  An entry that admits a longer input than
`fieldBound` would truncate a span, so the packed entry refuses at `fieldBound`
instead (see `parsePacked`).
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape

namespace LeanLLVM.JSON

/-! ### The record -/

/-- The four-bit tag of a token: the kind, without its payload.  It is the
prototype's tag, so a record's low nibble names the same class the packed probe
digests. -/
def Token.tag : Token → Nat
  | .punct .openBracket _ => 0
  | .punct .closeBracket _ => 1
  | .punct .openBrace _ => 2
  | .punct .closeBrace _ => 3
  | .punct .comma _ => 4
  | .punct .colon _ => 5
  | .null _ => 6
  | .bool true _ => 7
  | .bool false _ => 8
  | .number _ => 9
  | .string _ => 10

/-- Every tag fits the record's four kind bits. -/
theorem Token.tag_lt_sixteen (t : Token) : t.tag < 16 := by
  cases t with
  | punct k s => cases k <;> simp [Token.tag]
  | null s => simp [Token.tag]
  | bool b s => cases b <;> simp [Token.tag]
  | number s => simp [Token.tag]
  | string s => simp [Token.tag]

/-- The largest offset a record can hold: thirty bits. -/
def fieldBound : Nat := 2 ^ 30 - 1

theorem fieldBound_lt_two_pow_thirty : fieldBound < 2 ^ 30 := by
  unfold fieldBound; omega

theorem offset_lt_of_le_fieldBound {x : Nat} (h : x ≤ fieldBound) : x < 2 ^ 30 :=
  Nat.lt_of_le_of_lt h fieldBound_lt_two_pow_thirty

/-- Encode a tag and two offsets as one 64-bit record.  The fields are disjoint,
so the additions never carry into one another while the offsets are in range. -/
@[inline] def enc (tag start stop : Nat) : UInt64 :=
  tag.toUInt64 + (start.toUInt64 <<< 4) + (stop.toUInt64 <<< 34)

/-- The record a token is stored as. -/
def recWord (t : Token) : UInt64 := enc t.tag t.span.start t.span.stop

/-- The record's kind field. -/
@[inline] def kindOf (w : UInt64) : Nat := (w &&& 0xF).toNat

/-- The record's start field. -/
@[inline] def startOf (w : UInt64) : Nat := ((w >>> 4) &&& 0x3FFFFFFF).toNat

/-- The record's stop field. -/
@[inline] def stopOf (w : UInt64) : Nat := ((w >>> 34) &&& 0x3FFFFFFF).toNat

/-- Decode a tag and two offsets into the token it denotes. -/
def tokenOfKind (k start stop : Nat) : Token :=
  let s : Span := ⟨start, stop⟩
  match k with
  | 0 => .punct .openBracket s
  | 1 => .punct .closeBracket s
  | 2 => .punct .openBrace s
  | 3 => .punct .closeBrace s
  | 4 => .punct .comma s
  | 5 => .punct .colon s
  | 6 => .null s
  | 7 => .bool true s
  | 8 => .bool false s
  | 9 => .number s
  | 10 => .string s
  | _ => .null s

/-- Decode a record into the token it denotes. -/
@[inline] def tokenOf (w : UInt64) : Token :=
  tokenOfKind (kindOf w) (startOf w) (stopOf w)

/-- The tag names the token's constructor, so decoding a tag and the span gives
the token back. -/
theorem tokenOfKind_tag (t : Token) :
    tokenOfKind t.tag t.span.start t.span.stop = t := by
  cases t with
  | punct k s => cases k <;> rfl
  | null s => rfl
  | bool b s => cases b <;> rfl
  | number s => rfl
  | string s => rfl

/-! ### The encoding round-trips inside the bound -/

theorem enc_toNat {tag start stop : Nat} (ht : tag < 16) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) :
    (enc tag start stop).toNat = tag + start * 2 ^ 4 + stop * 2 ^ 34 := by
  unfold enc
  have htag : tag.toUInt64.toNat = tag :=
    UInt64.toNat_ofNat_of_lt (by simp [UInt64.size]; omega)
  have hstart : start.toUInt64.toNat = start :=
    UInt64.toNat_ofNat_of_lt (by simp [UInt64.size]; omega)
  have hstop : stop.toUInt64.toNat = stop :=
    UInt64.toNat_ofNat_of_lt (by simp [UInt64.size]; omega)
  have hs4 : (start.toUInt64 <<< 4).toNat = start * 2 ^ 4 := by
    rw [UInt64.toNat_shiftLeft, hstart]
    rw [show (4 : UInt64).toNat = 4 from by decide]
    rw [show (4 % 64) % 2 ^ 64 = 4 from by decide]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    show start * 2 ^ 4 < 2 ^ 64
    omega
  have hs34 : (stop.toUInt64 <<< 34).toNat = stop * 2 ^ 34 := by
    rw [UInt64.toNat_shiftLeft, hstop]
    rw [show (34 : UInt64).toNat = 34 from by decide]
    rw [show (34 % 64) % 2 ^ 64 = 34 from by decide]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    show stop * 2 ^ 34 < 2 ^ 64
    omega
  have hinner : (tag + start * 2 ^ 4) % 2 ^ 64 = tag + start * 2 ^ 4 := by
    rw [Nat.mod_eq_of_lt]
    show tag + start * 2 ^ 4 < 2 ^ 64
    omega
  have houter : (tag + start * 2 ^ 4 + stop * 2 ^ 34) % 2 ^ 64 =
      tag + start * 2 ^ 4 + stop * 2 ^ 34 := by
    rw [Nat.mod_eq_of_lt]
    show tag + start * 2 ^ 4 + stop * 2 ^ 34 < 2 ^ 64
    omega
  rw [UInt64.toNat_add, UInt64.toNat_add, htag, hs4, hs34, hinner, houter]

theorem kindOf_enc {tag start stop : Nat} (ht : tag < 16) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : kindOf (enc tag start stop) = tag := by
  unfold kindOf
  rw [UInt64.toNat_and, enc_toNat ht hs he]
  rw [show (0xF : UInt64).toNat = 15 from by decide]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from by decide]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      tag + 2 ^ 4 * (start + stop * 2 ^ 30) := by
    rw [show (2 ^ 34 : Nat) = 2 ^ 4 * 2 ^ 30 from by decide, Nat.mul_add]
    ac_rfl
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem startOf_enc {tag start stop : Nat} (ht : tag < 16) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : startOf (enc tag start stop) = start := by
  unfold startOf
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, enc_toNat ht hs he]
  rw [show (4 : UInt64).toNat = 4 from by decide]
  rw [show (4 % 64) % 2 ^ 64 = 4 from by decide]
  rw [show (0x3FFFFFFF : UInt64).toNat = 2 ^ 30 - 1 from by decide]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      tag + 2 ^ 4 * (start + stop * 2 ^ 30) := by
    rw [show (2 ^ 34 : Nat) = 2 ^ 4 * 2 ^ 30 from by decide, Nat.mul_add]
    ac_rfl
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 4),
    Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : start + stop * 2 ^ 30 = start + 2 ^ 30 * stop := by ac_rfl
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem stopOf_enc {tag start stop : Nat} (ht : tag < 16) (hs : start < 2 ^ 30)
    (he : stop < 2 ^ 30) : stopOf (enc tag start stop) = stop := by
  unfold stopOf
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, enc_toNat ht hs he]
  rw [show (34 : UInt64).toNat = 34 from by decide]
  rw [show (34 % 64) % 2 ^ 64 = 34 from by decide]
  rw [show (0x3FFFFFFF : UInt64).toNat = 2 ^ 30 - 1 from by decide]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have h : tag + start * 2 ^ 4 + stop * 2 ^ 34 =
      (tag + start * 2 ^ 4) + 2 ^ 34 * stop := by ac_rfl
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 34),
    Nat.div_eq_of_lt (by omega : tag + start * 2 ^ 4 < 2 ^ 34), Nat.zero_add]
  rw [Nat.mod_eq_of_lt he]

/-- A token whose span is inside the record's bound decodes from its own record. -/
theorem tokenOf_recWord {t : Token} (hs : t.span.start < 2 ^ 30)
    (he : t.span.stop < 2 ^ 30) : tokenOf (recWord t) = t := by
  unfold tokenOf recWord
  rw [kindOf_enc (Token.tag_lt_sixteen t) hs he,
    startOf_enc (Token.tag_lt_sixteen t) hs he,
    stopOf_enc (Token.tag_lt_sixteen t) hs he,
    tokenOfKind_tag]

/-! ### The view -/

/-- The first `k` records' tokens, in append order.  This is the specification
of the buffer's contents; it is never constructed by the shipped fold. -/
def viewRange (b : Array UInt64) : Nat → List Token
  | 0 => []
  | k + 1 => viewRange b k ++ [tokenOf b[k]!]

/-- The whole buffer's tokens, in append order. -/
def view (b : Array UInt64) : List Token := viewRange b b.size

theorem viewRange_succ (b : Array UInt64) (k : Nat) :
    viewRange b (k + 1) = viewRange b k ++ [tokenOf b[k]!] := rfl

/-- Reading a record below the old size is unaffected by a push. -/
theorem getElem!_push_lt {b : Array UInt64} {w : UInt64} {k : Nat}
    (h : k < b.size) : (b.push w)[k]! = b[k]! := by
  have hne : k ≠ b.size := by omega
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_push, if_neg hne]

/-- The record just pushed is at the old size. -/
theorem getElem!_push_size {b : Array UInt64} {w : UInt64} :
    (b.push w)[b.size]! = w := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_push, if_pos rfl]
  rfl

theorem viewRange_push (b : Array UInt64) (w : UInt64) :
    ∀ k, k ≤ b.size → viewRange (b.push w) k = viewRange b k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [viewRange_succ, viewRange_succ,
        viewRange_push b w k (by omega),
        getElem!_push_lt (by omega : k < b.size)]

/-- Appending a record extends the view by exactly its token. -/
theorem view_push (b : Array UInt64) (w : UInt64) :
    view (b.push w) = view b ++ [tokenOf w] := by
  unfold view
  rw [Array.size_push, viewRange_succ,
    viewRange_push b w b.size (by omega), getElem!_push_size]

/-- Appending a token the record can hold extends the view by that token. -/
theorem view_pushToken (b : Array UInt64) {t : Token}
    (hs : t.span.start < 2 ^ 30) (he : t.span.stop < 2 ^ 30) :
    view (b.push (recWord t)) = view b ++ [t] := by
  rw [view_push, tokenOf_recWord hs he]

/-! ### The direct fold -/

/-- Fold a pure step over the first `k` records, in append order.  This is the
shipped consumer's shape: an index and a store, no intermediate list. -/
def foldRange {α : Type} (step : α → Token → α) (a : α) (b : Array UInt64) :
    Nat → α
  | 0 => a
  | k + 1 => step (foldRange step a b k) (tokenOf b[k]!)

/-- Fold over the whole buffer. -/
def fold {α : Type} (step : α → Token → α) (a : α) (b : Array UInt64) : α :=
  foldRange step a b b.size

/-- The direct fold is the fold over the view, for every step and initial
state.  The view appears only on the right; nothing here is computed. -/
theorem foldRange_eq_foldl {α : Type} (step : α → Token → α) (a : α)
    (b : Array UInt64) :
    ∀ k, foldRange step a b k = (viewRange b k).foldl step a
  | 0 => rfl
  | k + 1 => by
      rw [foldRange, viewRange_succ, List.foldl_append, foldRange_eq_foldl step a b k]
      rfl

theorem fold_eq_foldl_view {α : Type} (step : α → Token → α) (a : α)
    (b : Array UInt64) :
    fold step a b = (view b).foldl step a := by
  unfold fold view
  exact foldRange_eq_foldl step a b b.size

/-- Folding the records of a token list is folding the token list.  This is the
form a caller composing with the parser uses: the `List Token` on the right is
the parser's own result, and the left side is what the packed consumer runs. -/
theorem fold_recWords {α : Type} (step : α → Token → α) (a : α) :
    ∀ (ts : List Token) (b : Array UInt64),
      (∀ t ∈ ts, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) →
      fold step a (ts.foldl (fun b t => b.push (recWord t)) b) =
        ts.foldl step ((view b).foldl step a)
  | [], b, _ => by simp [fold_eq_foldl_view]
  | t :: ts, b, h => by
      have ht := h t (by simp)
      have hts : ∀ u ∈ ts, u.span.start < 2 ^ 30 ∧ u.span.stop < 2 ^ 30 :=
        fun u hu => h u (by simp [hu])
      rw [List.foldl_cons, fold_recWords step a ts _ hts, view_pushToken b ht.1 ht.2,
        List.foldl_append]
      simp [List.foldl_cons]

/-! ### The packed descent

The reference descent's control flow with the token list replaced by a record
buffer.  It is the definition the measured arm runs; `parsePacked` is the entry
that refuses above `fieldBound` before any span can be truncated. -/

/-- Append one record to the buffer. -/
@[inline] def pushTok (d : Array UInt64) (kind start stop : Nat) : Array UInt64 :=
  d.push (enc kind start stop)

structure ParsedC (src : Nat) where
  buf : Array UInt64
  next : Nat
  consumed : src < next

structure ArrayTailC (src : Nat) where
  buf : Array UInt64
  next : Nat
  moved : src ≤ next

structure ObjectTailC (src : Nat) where
  buf : Array UInt64
  next : Nat
  moved : src ≤ next

structure KeyC (src : Nat) where
  buf : Array UInt64
  next : Nat
  consumed : src < next

def parseKeyC (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (KeyC i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : scanCharsEnd bs (i + 1) 0 with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok (_cs, stop) =>
          .done { buf := pushTok buf 10 i stop.val, next := stop.val,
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

def parseStringC (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (ParsedC i) :=
  match parseKeyC bs i buf with
  | .fail e => .fail e
  | .done k =>
      .done { buf := k.buf, next := k.next, consumed := k.consumed }

/-- The number leaf, on `numScan` as the shipped entry is: the decision is the
frozen span operation's, and the candidate lexeme is not materialised. -/
def parseNumberC (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (ParsedC i) :=
  match h : numScan bs i with
  | some stop =>
      .done { buf := pushTok buf 9 i stop, next := stop,
              consumed := by
                have hlaw := numScan_eq bs i
                rw [h] at hlaw
                by_cases hlex : numLexB (numRunFrom bs i) = true
                · rw [if_pos hlex] at hlaw
                  have hstop : stop = i + (numRunFrom bs i).length :=
                    Option.some.inj hlaw
                  have hpos := numLexB_nonempty _ hlex
                  have hlen := numRunFrom_length_le bs i
                  omega
                · rw [if_neg hlex] at hlaw
                  exact absurd hlaw (by simp) }
  | none => .fail (.invalid (.badNumber i))

def parseLiteralC (bs : Bytes) (i : Nat) (buf : Array UInt64) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedC i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      let kind := match tag with | .null => 6 | .true => 7 | .false => 8
      .done { buf := pushTok buf kind s.start s.stop
              next := i + lit.length
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueC (bs : Bytes) (i depth : Nat) (buf : Array UInt64) : Step (ParsedC i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { buf := pushTok (pushTok buf 0 i (i + 1)) 1 first (first + 1),
                  next := first + 1, consumed := by omega }
        else
          match parseValueC bs first (depth - 1) (pushTok buf 0 i (i + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailC bs pv.next (depth - 1) pv.buf with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { buf := pushTok t.buf 1 t.next (t.next + 1)
                        next := t.next + 1
                        consumed := by have := t.moved; omega }
              else .fail (.invalid (.expectedCloseBracket t.next))
  | some 0x7B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x7D) then
          .done { buf := pushTok (pushTok buf 2 i (i + 1)) 3 first (first + 1),
                  next := first + 1, consumed := by omega }
        else
          match parseKeyC bs first (pushTok buf 2 i (i + 1)) with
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
              match parseValueC bs (skipFrom bs (skipFrom bs k.next + 1))
                      (depth - 1) (pushTok k.buf 5 (skipFrom bs k.next)
                        (skipFrom bs k.next + 1)) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailC bs pv.next (depth - 1) pv.buf with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { buf := pushTok t.buf 3 t.next (t.next + 1)
                            next := t.next + 1
                            consumed := by have := t.moved; omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringC bs i buf
  | some 0x74 =>
      parseLiteralC bs i buf (ByteString.literal [0x74, 0x72, 0x75, 0x65])
        .true (by decide)
  | some 0x66 =>
      parseLiteralC bs i buf (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
        .false (by decide)
  | some 0x6E =>
      parseLiteralC bs i buf (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
        .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberC bs i buf
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailC (bs : Bytes) (i depth : Nat) (buf : Array UInt64) :
    Step (ArrayTailC i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueC bs (skipFrom bs (skipFrom bs i + 1)) depth
              (pushTok buf 4 (skipFrom bs i) (skipFrom bs i + 1)) with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailC bs pv.next depth pv.buf with
        | .fail e => .fail e
        | .done t =>
          .done { buf := t.buf, next := t.next,
                  moved := by have := t.moved; omega }
  | _ => .done { buf := buf, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailC (bs : Bytes) (i depth : Nat) (buf : Array UInt64) :
    Step (ObjectTailC i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyC bs (skipFrom bs (skipFrom bs i + 1))
              (pushTok buf 4 (skipFrom bs i) (skipFrom bs i + 1)) with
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
          match parseValueC bs (skipFrom bs (skipFrom bs k.next + 1)) depth
                  (pushTok k.buf 5 (skipFrom bs k.next)
                    (skipFrom bs k.next + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailC bs pv.next depth pv.buf with
            | .fail e => .fail e
            | .done t =>
              .done { buf := t.buf, next := t.next,
                      moved := by have := t.moved; omega }
  | _ => .done { buf := buf, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document walk with the entry's outcome priority, returning the
packed buffer.  The capacity test reads `buf.size`, the carried count. -/
def parsePacked (l : Limits) (bs : Bytes) : Except ParseError (Bytes × Array UInt64) :=
  -- The record holds 30-bit offsets; an input longer than 2^30 - 1 could produce
  -- a span the record cannot hold.  Refuse at the entry rather than truncate.
  if bs.length > l.maxInput || bs.length > 1073741823 then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueC bs (skipFrom bs 0) l.maxDepth #[] with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.buf.size ≤ l.maxTokens then .ok (bs, p.buf)
        else .error .outOfCapacity
    | .fail e => .error e




/-- Encode a token list onto the end of a buffer. -/
def pushAll (b : Array UInt64) (ts : List Token) : Array UInt64 :=
  ts.foldl (fun b t => b.push (recWord t)) b

/-! ### The entry's own bound -/

theorem parsePacked_refuses_above_bound (l : Limits) (bs : Bytes)
    (h : ¬ bs.length ≤ 1073741823) : parsePacked l bs = .error .inputTooLong := by
  unfold parsePacked
  rw [if_pos (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega)]

/-! ### The key leaf refines the reference -/

/-! ### The composition a list-taking caller gets

`parseBytes`'s tape is the reference; encoding its token list and folding the
records gives the same result as folding the list.  The adapter that constructs
that encoding is measured separately from the direct consumer. -/

/-- The empty buffer's view is empty. -/
theorem view_empty : view (#[] : Array UInt64) = [] := rfl

/-- Folding a buffer encoded from a token list is folding the token list. -/
theorem fold_encoded {α : Type} (step : α → Token → α) (a : α) (ts : List Token)
    (h : ∀ t ∈ ts, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
    fold step a (pushAll (#[] : Array UInt64) ts) = ts.foldl step a := by
  unfold pushAll
  rw [fold_recWords step a ts #[] h, view_empty, List.foldl_nil]

/-- The same statement for a tape the reference parser produced: on success the
direct fold over an encoding of the parser's tokens is the fold over those
tokens.  The span bound is what the record can hold; `parsePacked` enforces the
same bound on its input. -/
theorem fold_tape_encoded {α : Type} (l : Limits) (bs : Bytes) (t : Tape)
    (step : α → Token → α) (a : α)
    (_hparse : parseBytes l bs = .ok t)
    (h : ∀ u ∈ t.tokens, u.span.start < 2 ^ 30 ∧ u.span.stop < 2 ^ 30) :
    fold step a (pushAll (#[] : Array UInt64) t.tokens) = t.tokens.foldl step a :=
  fold_encoded step a t.tokens h

/-! ### The stated refinement interface

The relation between the packed descent and the reference descent is stated
here as predicates over their results.  The three representation laws above are
proved; the descent relation is the interface the parser-refinement composition
needs, and is not discharged in this file. -/

/-- The packed value parser refines the reference one, with the view carried in
the result. -/
def SpecV (bs : Bytes) (i depth : Nat) (b : Array UInt64) : Prop :=
  match parseValueC bs i depth b with
  | .done p => ∃ pv : Parsed i, parseValue bs i depth = .done pv ∧
      p.next = pv.next ∧ p.buf = pushAll b pv.tokens
  | .fail e => parseValue bs i depth = .fail e

/-- The packed element tail refines the reference one. -/
def SpecE (bs : Bytes) (i depth : Nat) (b : Array UInt64) : Prop :=
  match parseElemsTailC bs i depth b with
  | .done t => ∃ tv : ArrayTail i, parseElemsTail bs i depth = .done tv ∧
      t.next = tv.next ∧ t.buf = pushAll b tv.tokens
  | .fail e => parseElemsTail bs i depth = .fail e

/-- The packed member tail refines the reference one. -/
def SpecM (bs : Bytes) (i depth : Nat) (b : Array UInt64) : Prop :=
  match parseMembersTailC bs i depth b with
  | .done t => ∃ tv : ObjectTail i, parseMembersTail bs i depth = .done tv ∧
      t.next = tv.next ∧ t.buf = pushAll b tv.tokens
  | .fail e => parseMembersTail bs i depth = .fail e

end LeanLLVM.JSON

#print axioms LeanLLVM.JSON.view_push
#print axioms LeanLLVM.JSON.view_pushToken
#print axioms LeanLLVM.JSON.fold_eq_foldl_view
#print axioms LeanLLVM.JSON.fold_recWords
#print axioms LeanLLVM.JSON.fold_encoded
#print axioms LeanLLVM.JSON.parsePacked_refuses_above_bound
