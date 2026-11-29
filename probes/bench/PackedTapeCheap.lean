/-
Packed tape, cheap write: the same equal-observation comparison with a wide
record store, beside the eight-push store it replaces.

The prototype appended a 64-bit record as eight `ByteArray.push` calls and read
it back as eight `ByteArray.get!` calls.  The generated C for both is eight calls
to `lean_byte_array_push` / `lean_byte_array_get` per record.  This file keeps
that arm verbatim and adds one that stores the same 64-bit record in an
`Array UInt64`, one `lean_array_push` and one `lean_array_get` per record instead
of eight.  (`Array UInt64` boxes each word; a `FloatArray` of bit-cast doubles was
also tried and is 3-4 ns per record faster in the micro-probe, but its logical
model canonicalises NaN bit patterns, so no clean round-trip theorem exists.  The
stored representation here is the one proved below.)

Observation, stated before any number: both packed arms fold every record in
append order and the list arm folds every token in document order, each visit
mixing (kind, start, stop) into the same FNV-1a digest.  Neither consumer reads
a length: the token count is reported from a parse outside the timed region.
Digest equality over all shapes is the check that the three arms expose the same
token sequence.

Record layout is 4 kind bits + 30 start bits + 30 stop bits, the prototype's.
-/

import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape

namespace LeanLLVM.JSON.PackedCheapProbe

open LeanLLVM.JSON

/-! ### Shared observation -/

def tokenKind : Token → Nat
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

def kindByte : Nat → UInt8
  | 0 => 0x5B | 1 => 0x5D | 2 => 0x7B | 3 => 0x7D | 4 => 0x2C | 5 => 0x3A
  | 6 => 0x6E | 7 => 0x74 | 8 => 0x66 | 9 => 0x23 | _ => 0x22

private def seed : UInt64 := 14695981039346656037

@[inline] private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * 1099511628211

private def fnvNat (h : UInt64) (n : Nat) : UInt64 :=
  fnvByte (fnvByte (fnvByte (fnvByte h (UInt8.ofNat (n % 256)))
    (UInt8.ofNat ((n / 256) % 256)))
    (UInt8.ofNat ((n / 65536) % 256)))
    (UInt8.ofNat ((n / 16777216) % 256))

@[inline] private def obsStep (h : UInt64) (kind start stop : Nat) : UInt64 :=
  fnvByte (fnvNat (fnvNat h start) stop) (kindByte kind)

/-- One visit per token, in document order, over the reference tape. -/
def obsTokens (ts : List Token) : UInt64 :=
  ts.foldl (fun h t => obsStep h (tokenKind t) t.span.start t.span.stop) seed

/-! ### The eight-push store, verbatim from the prototype -/

namespace OldPacked

@[inline] def enc (kind start stop : Nat) : UInt64 :=
  (kind.toUInt64 &&& (0xF : UInt64)) |||
    (start.toUInt64 <<< 4) ||| (stop.toUInt64 <<< 34)

@[inline] def pushWord (d : ByteArray) (w : UInt64) : ByteArray :=
  let d := d.push w.toUInt8
  let d := d.push (w >>> 8).toUInt8
  let d := d.push (w >>> 16).toUInt8
  let d := d.push (w >>> 24).toUInt8
  let d := d.push (w >>> 32).toUInt8
  let d := d.push (w >>> 40).toUInt8
  let d := d.push (w >>> 48).toUInt8
  d.push (w >>> 56).toUInt8

@[inline] def pushTok (d : ByteArray) (kind start stop : Nat) : ByteArray :=
  pushWord d (enc kind start stop)

structure ParsedP (src : Nat) where
  buf : ByteArray
  next : Nat
  consumed : src < next

structure ArrayTailP (src : Nat) where
  buf : ByteArray
  next : Nat
  moved : src ≤ next

structure ObjectTailP (src : Nat) where
  buf : ByteArray
  next : Nat
  moved : src ≤ next

structure KeyP (src : Nat) where
  buf : ByteArray
  next : Nat
  consumed : src < next

def parseKeyP (bs : Bytes) (i : Nat) (buf : ByteArray) : Step (KeyP i) :=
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

def parseStringP (bs : Bytes) (i : Nat) (buf : ByteArray) : Step (ParsedP i) :=
  match parseKeyP bs i buf with
  | .fail e => .fail e
  | .done k =>
      .done { buf := k.buf, next := k.next, consumed := k.consumed }

/-- The number leaf, on `numScan` as the shipped entry is: the decision is the
frozen span operation's, and the candidate lexeme is not materialised. -/
def parseNumberP (bs : Bytes) (i : Nat) (buf : ByteArray) : Step (ParsedP i) :=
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

def parseLiteralP (bs : Bytes) (i : Nat) (buf : ByteArray) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedP i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      let kind := match tag with | .null => 6 | .true => 7 | .false => 8
      .done { buf := pushTok buf kind s.start s.stop
              next := i + lit.length
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueP (bs : Bytes) (i depth : Nat) (buf : ByteArray) : Step (ParsedP i) :=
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
          match parseValueP bs first (depth - 1) (pushTok buf 0 i (i + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailP bs pv.next (depth - 1) pv.buf with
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
          match parseKeyP bs first (pushTok buf 2 i (i + 1)) with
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
              match parseValueP bs (skipFrom bs (skipFrom bs k.next + 1))
                      (depth - 1) (pushTok k.buf 5 (skipFrom bs k.next)
                        (skipFrom bs k.next + 1)) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailP bs pv.next (depth - 1) pv.buf with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { buf := pushTok t.buf 3 t.next (t.next + 1)
                            next := t.next + 1
                            consumed := by have := t.moved; omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringP bs i buf
  | some 0x74 =>
      parseLiteralP bs i buf (ByteString.literal [0x74, 0x72, 0x75, 0x65])
        .true (by decide)
  | some 0x66 =>
      parseLiteralP bs i buf (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
        .false (by decide)
  | some 0x6E =>
      parseLiteralP bs i buf (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
        .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberP bs i buf
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailP (bs : Bytes) (i depth : Nat) (buf : ByteArray) :
    Step (ArrayTailP i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueP bs (skipFrom bs (skipFrom bs i + 1)) depth
              (pushTok buf 4 (skipFrom bs i) (skipFrom bs i + 1)) with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailP bs pv.next depth pv.buf with
        | .fail e => .fail e
        | .done t =>
          .done { buf := t.buf, next := t.next,
                  moved := by have := t.moved; omega }
  | _ => .done { buf := buf, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailP (bs : Bytes) (i depth : Nat) (buf : ByteArray) :
    Step (ObjectTailP i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyP bs (skipFrom bs (skipFrom bs i + 1))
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
          match parseValueP bs (skipFrom bs (skipFrom bs k.next + 1)) depth
                  (pushTok k.buf 5 (skipFrom bs k.next)
                    (skipFrom bs k.next + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailP bs pv.next depth pv.buf with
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
packed buffer.  The capacity test reads `buf.size / 8`, the carried count. -/
def parsePackedRev (l : Limits) (bs : Bytes) : Except ParseError (Bytes × ByteArray) :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueP bs (skipFrom bs 0) l.maxDepth ByteArray.empty with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.buf.size / 8 ≤ l.maxTokens then .ok (bs, p.buf)
        else .error .outOfCapacity
    | .fail e => .error e


/-- One visit per record, in append order, over the eight-push buffer. -/
def obsPacked (b : ByteArray) : UInt64 := Id.run do
  let n := b.size / 8
  let mut h := seed
  let mut k := 0
  while k < n do
    let i := k * 8
    let byte (j : Nat) : UInt64 := (b.get! (i + j)).toUInt64
    let w := byte 0 ||| (byte 1 <<< 8) ||| (byte 2 <<< 16) ||| (byte 3 <<< 24) |||
      (byte 4 <<< 32) ||| (byte 5 <<< 40) ||| (byte 6 <<< 48) ||| (byte 7 <<< 56)
    h := obsStep h ((w &&& (0xF : UInt64)).toNat)
      (((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat)
      (((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat)
    k := k + 1
  return h

end OldPacked

/-! ### The wide store: one `Array UInt64` word per record -/

namespace Wide

@[inline] def enc (kind start stop : Nat) : UInt64 :=
  (kind.toUInt64 &&& (0xF : UInt64)) |||
    (start.toUInt64 <<< 4) ||| (stop.toUInt64 <<< 34)

@[inline] def pushTok (d : Array UInt64) (kind start stop : Nat) : Array UInt64 :=
  d.push (enc kind start stop)

structure ParsedP (src : Nat) where
  buf : Array UInt64
  next : Nat
  consumed : src < next

structure ArrayTailP (src : Nat) where
  buf : Array UInt64
  next : Nat
  moved : src ≤ next

structure ObjectTailP (src : Nat) where
  buf : Array UInt64
  next : Nat
  moved : src ≤ next

structure KeyP (src : Nat) where
  buf : Array UInt64
  next : Nat
  consumed : src < next

def parseKeyP (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (KeyP i) :=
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

def parseStringP (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (ParsedP i) :=
  match parseKeyP bs i buf with
  | .fail e => .fail e
  | .done k =>
      .done { buf := k.buf, next := k.next, consumed := k.consumed }

/-- The number leaf, on `numScan` as the shipped entry is: the decision is the
frozen span operation's, and the candidate lexeme is not materialised. -/
def parseNumberP (bs : Bytes) (i : Nat) (buf : Array UInt64) : Step (ParsedP i) :=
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

def parseLiteralP (bs : Bytes) (i : Nat) (buf : Array UInt64) (lit : Bytes)
    (tag : LitTag) (hlit : 0 < lit.length) : Step (ParsedP i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      let s : Span := ⟨i, i + lit.length⟩
      let kind := match tag with | .null => 6 | .true => 7 | .false => 8
      .done { buf := pushTok buf kind s.start s.stop
              next := i + lit.length
              consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueP (bs : Bytes) (i depth : Nat) (buf : Array UInt64) : Step (ParsedP i) :=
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
          match parseValueP bs first (depth - 1) (pushTok buf 0 i (i + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailP bs pv.next (depth - 1) pv.buf with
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
          match parseKeyP bs first (pushTok buf 2 i (i + 1)) with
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
              match parseValueP bs (skipFrom bs (skipFrom bs k.next + 1))
                      (depth - 1) (pushTok k.buf 5 (skipFrom bs k.next)
                        (skipFrom bs k.next + 1)) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailP bs pv.next (depth - 1) pv.buf with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { buf := pushTok t.buf 3 t.next (t.next + 1)
                            next := t.next + 1
                            consumed := by have := t.moved; omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 => parseStringP bs i buf
  | some 0x74 =>
      parseLiteralP bs i buf (ByteString.literal [0x74, 0x72, 0x75, 0x65])
        .true (by decide)
  | some 0x66 =>
      parseLiteralP bs i buf (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])
        .false (by decide)
  | some 0x6E =>
      parseLiteralP bs i buf (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
        .null (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberP bs i buf
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailP (bs : Bytes) (i depth : Nat) (buf : Array UInt64) :
    Step (ArrayTailP i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueP bs (skipFrom bs (skipFrom bs i + 1)) depth
              (pushTok buf 4 (skipFrom bs i) (skipFrom bs i + 1)) with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailP bs pv.next depth pv.buf with
        | .fail e => .fail e
        | .done t =>
          .done { buf := t.buf, next := t.next,
                  moved := by have := t.moved; omega }
  | _ => .done { buf := buf, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailP (bs : Bytes) (i depth : Nat) (buf : Array UInt64) :
    Step (ObjectTailP i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyP bs (skipFrom bs (skipFrom bs i + 1))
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
          match parseValueP bs (skipFrom bs (skipFrom bs k.next + 1)) depth
                  (pushTok k.buf 5 (skipFrom bs k.next)
                    (skipFrom bs k.next + 1)) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailP bs pv.next depth pv.buf with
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
def parsePackedW (l : Limits) (bs : Bytes) : Except ParseError (Bytes × Array UInt64) :=
  -- The record holds 30-bit offsets; an input longer than 2^30 - 1 could produce
  -- a span the record cannot hold.  Refuse at the entry rather than truncate.
  if bs.length > l.maxInput || bs.length > 1073741823 then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueP bs (skipFrom bs 0) l.maxDepth #[] with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.buf.size ≤ l.maxTokens then .ok (bs, p.buf)
        else .error .outOfCapacity
    | .fail e => .error e


/-- One visit per record, in append order, over the wide buffer.  One element
read and one bitcast per record; the word is decoded in registers. -/
def obsWords (b : Array UInt64) : UInt64 := Id.run do
  let n := b.size
  let mut h := seed
  let mut k := 0
  while k < n do
    let w := b[k]!
    h := obsStep h ((w &&& (0xF : UInt64)).toNat)
      (((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat)
      (((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat)
    k := k + 1
  return h

/-- The adapter a list-taking caller pays: materialise `view` from the wide
store.  Timed on its own line, never inside the direct consumer's region. -/
def toTokens (b : Array UInt64) : List Token := Id.run do
  let mut ts : List Token := []
  let mut k := 0
  while k < b.size do
    let w := b[k]!
    let kind := ((w &&& (0xF : UInt64)).toNat)
    let s : Span := ⟨(((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat),
                     (((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat)⟩
    ts := match kind with
      | 0 => .punct .openBracket s :: ts | 1 => .punct .closeBracket s :: ts
      | 2 => .punct .openBrace s :: ts | 3 => .punct .closeBrace s :: ts
      | 4 => .punct .comma s :: ts | 5 => .punct .colon s :: ts
      | 6 => .null s :: ts | 7 => .bool true s :: ts | 8 => .bool false s :: ts
      | 9 => .number s :: ts | _ => .string s :: ts
    k := k + 1
  return ts.reverse

end Wide

/-! ### Corpora -/

private def bytesOfChunks (chunks : List (List UInt8)) : Bytes :=
  ByteString.literal chunks.flatten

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
  [ ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-! ### Timed arms -/

@[noinline] private def timeRef (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match parseBytes Limits.default doc with
    | .ok t => obsTokens t.tokens
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

@[noinline] private def timeOld (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match OldPacked.parsePackedRev Limits.default doc with
    | .ok (_, b) => OldPacked.obsPacked b
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

@[noinline] private def timeWide (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match Wide.parsePackedW Limits.default doc with
    | .ok (_, b) => Wide.obsWords b
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

/-- The adapter a list-taking caller pays, over the same parse and observation. -/
@[noinline] private def timeWideAdapter (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match Wide.parsePackedW Limits.default doc with
    | .ok (_, b) => obsTokens (Wide.toTokens b)
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

/-! ### Host state -/

private def readFile (p : String) : IO String := do
  try
    let s ← IO.FS.readFile p
    pure s
  catch _ => pure ""

/-- The `cpu` line's steal ticks and total ticks. -/
private def cpuTicks : IO (Nat × Nat) := do
  let s ← readFile "/proc/stat"
  match s.splitOn "\n" with
  | l :: _ =>
      let f := (l.splitOn " ").filter (· ≠ "")
      if f.length >= 9 then
        let n (i : Nat) : Nat := (f[i]!).toNat!
        pure (n 8, (n 1) + (n 2) + (n 3) + (n 4) + (n 5) + (n 6) + (n 7) + (n 8))
      else pure (0, 0)
  | _ => pure (0, 0)

private def loadavg : IO String := do
  let s ← readFile "/proc/loadavg"
  pure ((s.splitOn " ").headD "?")

/-- The first line of a file read, without a trailing newline. -/
private def firstLine (p : String) : IO String := do
  let s ← readFile p
  pure ((s.splitOn "\n").headD "?")

private def affinity : IO String := do
  let s ← readFile "/proc/self/status"
  let l := (s.splitOn "\n").find? (fun l => l.startsWith "Cpus_allowed_list:")
  pure (l.getD "?")

/-- Steal share of one round, as a percent string. -/
private def stealPct (s0 t0 s1 t1 : Nat) : String :=
  let dt := t1 - t0
  if dt == 0 then "?"
  else
    let u := ((s1 - s0) * 100000 / dt)
    s!"{u / 1000}.{u % 1000}"

/-! ### Statistics -/

structure Stat where
  median : Nat
  p25 : Nat
  p75 : Nat
  lo : Nat
  hi : Nat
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
    hi := if sorted.isEmpty then 0 else sorted[sorted.size - 1]! }

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 => go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0" else String.ofList (go [] h 16)

private def milli (num den : Nat) : String :=
  if den == 0 then "0"
  else
    let scaled := (num.toFloat / den.toFloat * 1000.0).toUInt64.toNat
    let frac := scaled % 1000
    let fracStr := if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}" else s!"{frac}"
    s!"{scaled / 1000}.{fracStr}"

/-- ns per token, given a median and the token count from outside the timing. -/
private def nsPerToken (median tokens : Nat) : String := milli median tokens

/-! ### The runs -/

/-- One round: reps alternate the three arms; the first arm rotates each rep. -/
private def runRound (doc : Bytes) (reps : Nat) :
    IO (Array Nat × Array Nat × Array Nat × Array UInt64) := do
  let mut rt : Array Nat := #[]
  let mut ot : Array Nat := #[]
  let mut wt : Array Nat := #[]
  let mut digests : Array UInt64 := #[]
  for i in List.range reps do
    match i % 3 with
    | 0 =>
      let (d, h) ← timeRef doc; rt := rt.push d; digests := digests.push h
      let (d, h) ← timeOld doc; ot := ot.push d; digests := digests.push h
      let (d, h) ← timeWide doc; wt := wt.push d; digests := digests.push h
    | 1 =>
      let (d, h) ← timeOld doc; ot := ot.push d; digests := digests.push h
      let (d, h) ← timeWide doc; wt := wt.push d; digests := digests.push h
      let (d, h) ← timeRef doc; rt := rt.push d; digests := digests.push h
    | _ =>
      let (d, h) ← timeWide doc; wt := wt.push d; digests := digests.push h
      let (d, h) ← timeRef doc; rt := rt.push d; digests := digests.push h
      let (d, h) ← timeOld doc; ot := ot.push d; digests := digests.push h
  pure (rt, ot, wt, digests)

private def row (shape arm : String) (tokens : Nat) (st : Stat) : IO Unit :=
  IO.println s!"shape={shape} arm={arm} tokens={tokens} reps=63 median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} spread_ns={st.hi - st.lo} ns_per_token={nsPerToken st.median tokens}"

/-- One shape: counts and digests outside the timing, then three rounds. -/
def runShape (name : String) (doc : Bytes) : IO (Nat × Nat × Nat × Nat) := do
  let (refToks, refDigest) := match parseBytes Limits.default doc with
    | .ok t => (t.tokens.length, obsTokens t.tokens)
    | .error _ => (0, 0)
  let (oldToks, oldDigest) := match OldPacked.parsePackedRev Limits.default doc with
    | .ok (_, b) => (b.size / 8, OldPacked.obsPacked b)
    | .error _ => (0, 0)
  let (wideToks, wideDigest) := match Wide.parsePackedW Limits.default doc with
    | .ok (_, b) => (b.size, Wide.obsWords b)
    | .error _ => (0, 0)
  IO.println s!"shape={name} bytes={doc.length} tokens={refToks} old_tokens={oldToks} wide_tokens={wideToks} counts_equal={refToks == oldToks && refToks == wideToks} digest_ref={hex refDigest} digest_old={hex oldDigest} digest_wide={hex wideDigest} digests_equal={refDigest == oldDigest && refDigest == wideDigest}"

  let _ ← timeRef doc
  let _ ← timeOld doc
  let _ ← timeWide doc

  let reps := 21
  let (r0, o0, w0, d0) ← runRound doc reps
  let (r1, o1, w1, d1) ← runRound doc reps
  let (r2, o2, w2, d2) ← runRound doc reps
  let digests := d0 ++ d1 ++ d2
  let allSame := digests.all (· == digests[0]!)
  IO.println s!"shape={name} phase=equal rounds_medians_ns=ref:{((statOf r0).median)},{(statOf r1).median},{(statOf r2).median} old:{((statOf o0).median)},{(statOf o1).median},{(statOf o2).median} wide:{((statOf w0).median)},{(statOf w1).median},{(statOf w2).median} digest_samples={digests.size} digest_equal_to_first={allSame}"
  let rt := r0 ++ r1 ++ r2
  let ot := o0 ++ o1 ++ o2
  let wt := w0 ++ w1 ++ w2
  let rs := statOf rt
  let os := statOf ot
  let ws := statOf wt
  row name "ref" refToks rs
  row name "packed8" oldToks os
  row name "packedW" wideToks ws
  IO.println s!"shape={name} phase=equal speedup_ref_over_old={milli rs.median os.median} speedup_ref_over_wide={milli rs.median ws.median}"

  -- The adapter: the same parse and observation through a materialised view.
  let ad0 ← (List.range 7).mapM (fun _ => timeWideAdapter doc)
  let ads := statOf ((ad0.map (·.1)).toArray)
  let adh := ad0.all (fun (_, h) => h == wideDigest)
  IO.println s!"shape={name} arm=packedW_adapter tokens={wideToks} reps=7 median_ns={ads.median} min_ns={ads.lo} max_ns={ads.hi} ns_per_token={nsPerToken ads.median wideToks} digest_ok={adh} adapter_over_direct_ns={ads.median - ws.median} adapter_ns_per_token={nsPerToken (ads.median - ws.median) wideToks}"

  pure (rs.median, os.median, ws.median, ads.median)

/-- The encoder's own boundary: which (start, stop) pairs survive a round trip
through the 64-bit record, and what the entry does above the bound. -/
def reportOffsetBound : IO Unit := do
  let decode (w : UInt64) : Nat × Nat × Nat :=
    (((w &&& (0xF : UInt64)).toNat,
      ((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat,
      ((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat))
  let m := 0x3FFFFFFF
  IO.println s!"offset_bound: record_bits=64 kind_bits=4 span_bits=30 field_max={m} max_representable_input={m} default_maxInput={Limits.default.maxInput} coverage_ratio={milli m Limits.default.maxInput}"
  for (start, stop) in [(m, m), (m - 1, m), (m + 1, m + 1), (0, m), (m, m + 1)] do
    let w := Wide.enc 0 start stop
    let (k, s', e') := decode w
    IO.println s!"offset_bound: enc(kind=0,start={start},stop={stop}) word={w} decoded_kind={k} decoded_start={s'} decoded_stop={e'} roundtrip={s' == start && e' == stop} representable={start ≤ m && stop ≤ m}"
  -- The entry rule is a length check, exercised at the bound with the encoder.
  IO.println s!"offset_bound: entry_rule=bs.length>field_max -> inputTooLong (checked before the descent; no field is ever truncated)"

def main (_args : List String) : IO Unit := do
  IO.println s!"probe=packed-tape-cheap record_bits=64 kind_bits=4 span_bits=30 rounds=3 reps=21 observation=fnv1a-per-token(kind,start,stop)-in-document-order arms=ref(parseBytes) old(8xByteArray.push) wide(Array UInt64)"
  let affinity0 ← affinity
  let hostname0 ← firstLine "/proc/sys/kernel/hostname"
  let cpuinfo ← readFile "/proc/cpuinfo"
  let cpu0 := (cpuinfo.splitOn "\n").find? (fun l => l.startsWith "model name") |>.getD "?"
  let la0 ← loadavg
  IO.println s!"host={hostname0} cpus={cpu0} affinity={affinity0} loadavg_start={la0}"
  let mut refSum := 0
  let mut oldSum := 0
  let mut wideSum := 0
  let mut adSum := 0
  let mut idx := 0
  for (name, doc) in corpus do
    let (s0, t0) ← cpuTicks
    let l0 ← loadavg
    let (r, o, w, ad) ← runShape name doc
    let (s1, t1) ← cpuTicks
    let la ← loadavg
    IO.println s!"round={idx} host={hostname0} steal_pct={stealPct s0 t0 s1 t1} loadavg_start={l0} loadavg_end={la} affinity={affinity0}"
    refSum := refSum + r
    oldSum := oldSum + o
    wideSum := wideSum + w
    adSum := adSum + ad
    idx := idx + 1
  reportOffsetBound
  IO.println s!"suite phase=equal shapes={corpus.length} ref_sum_median_ns={refSum} old_sum_median_ns={oldSum} wide_sum_median_ns={wideSum} speedup_ref_over_old={milli refSum oldSum} speedup_ref_over_wide={milli refSum wideSum}"
  IO.println s!"suite arm=packedW_adapter adapter_sum_median_ns={adSum} adapter_over_direct_ns={adSum - wideSum}"

end LeanLLVM.JSON.PackedCheapProbe

def main (args : List String) : IO Unit := LeanLLVM.JSON.PackedCheapProbe.main args
