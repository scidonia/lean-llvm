/-
A packed variant of the shipped entry's descent, measured beside it.

The shipped entry is `parseBytes`, compiled through `parseBytesRev`: one
value-free, reverse-order descent that conses a token per leaf and reverses the
accumulator once at the tape boundary (`Parse.lean:760-769`).  This file keeps
that descent — the same grammar, the same `skipFrom`/`scanCharsEnd`/`numScan`/
`HasPrefixB` calls in the same order, the same carried count, and no `Value` and
no decoded key name — and replaces only the accumulator: one 64-bit record per
token appended to a growable `ByteArray`, in forward order, with no cons cells
and no boundary reverse.

Record layout (little-endian, one `UInt64` per token):

    bits  0..3   kind   (0..10, the same tags `PublicProfile`'s `descOf` uses)
    bits  4..33  span start (30 bits)
    bits 34..63  span stop  (30 bits)

The 30-bit fields hold for the 1 MiB corpus; a general tape needs a wider record
or two words.  That bound is the prototype's, not the shipped type's.

The two arms:

  * `ref`    — `parseBytes Limits.default` (i.e. `parseBytesRev`), the profile
               instrument's `ref` row: the timed region brackets the call and a
               `tokens.length` force.
  * `packed` — the same descent appending records, and a `size / 8` force.

The digests are `PublicProfile`'s `out_fnv`: FNV-1a over the document, the 0x01
marker, then each token's start, stop and kind byte.  Equal digests are the
check that the two arms read the same token sequence, and `ref`'s digest can be
compared with a recorded row's.
-/
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape

namespace LeanLLVM.JSON.PackedRevProbe

open LeanLLVM.JSON

/-! ### Record encoding -/

/-- The packed kind: `PublicProfile.descOf`'s tag for each token, so a record's
four bits name the same class the profile instrument's digest does. -/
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

/-- The digest byte for a packed kind: the structural characters' own bytes, and
the literals' first bytes, exactly as `PublicProfile.tokenDigest` mixes them. -/
def kindByte : Nat → UInt8
  | 0 => 0x5B | 1 => 0x5D | 2 => 0x7B | 3 => 0x7D | 4 => 0x2C | 5 => 0x3A
  | 6 => 0x6E | 7 => 0x74 | 8 => 0x66 | 9 => 0x23 | _ => 0x22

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

/-! ### The descent, value-free and key-name-free, with a packed accumulator

`Parse.lean`'s `...Rev` descent with `(acc, accCount)` replaced by `buf` and each
cons replaced by an append in forward order.  The proofs are the shipped ones;
the only change is that `tokens := tok :: acc` becomes `buf := pushTok buf ...`
and the `count` field disappears (the count is `buf.size / 8`). -/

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

/-! ### Boxing probe

`Array UInt64` would be the obvious contiguous carrier, but its elements are
boxed in Lean 4.35.0 (`lean.h`'s `lean_box_uint64` allocates a constructor).
This function exists so the generated C can be read; the packed arm uses
`ByteArray`. -/
@[noinline] def buildU64Array (n : Nat) : Nat :=
  let a : Array UInt64 := (List.range n).foldl (fun a i => a.push i.toUInt64) #[]
  a.size

/-! ### Digests (`PublicProfile`'s `out_fnv`) -/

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
  fnvByte (fnvNat (fnvNat h s.start) s.stop) (kindByte (tokenKind t))

def digestTokens (doc : Bytes) (ts : List Token) : UInt64 :=
  ts.foldl tokenDigest (fnvByte (fnvBytes seed doc) 0x01)

@[inline] private def byteAt (b : ByteArray) (i : Nat) : UInt64 :=
  (b.get! i).toUInt64

private def wordAt (b : ByteArray) (k : Nat) : UInt64 :=
  let i := k * 8
  byteAt b i ||| (byteAt b (i + 1) <<< 8) ||| (byteAt b (i + 2) <<< 16) |||
    (byteAt b (i + 3) <<< 24) ||| (byteAt b (i + 4) <<< 32) |||
    (byteAt b (i + 5) <<< 40) ||| (byteAt b (i + 6) <<< 48) |||
    (byteAt b (i + 7) <<< 56)

def digestPacked (doc : Bytes) (b : ByteArray) : UInt64 :=
  let n := b.size / 8
  (List.range n).foldl (fun h k =>
    let w := wordAt b k
    fnvByte (fnvNat (fnvNat h
      (((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat))
      (((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat))
      (kindByte ((w &&& (0xF : UInt64)).toNat)))
    (fnvByte (fnvBytes seed doc) 0x01)

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-! ### Corpora, `PublicProfile`'s four 1 MiB shapes -/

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

/-! ### Timing -/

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

@[noinline] private def timeRef (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

@[noinline] private def timePacked (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match parsePackedRev Limits.default doc with
    | .ok (_, b) => b.size / 8
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def runRound (doc : Bytes) (reps : Nat) (packedFirst : Bool) :
    IO (Array Nat × Array Nat × Nat) := do
  let mut rt : Array Nat := #[]
  let mut pt : Array Nat := #[]
  let mut acc := 0
  for i in List.range reps do
    let pf := if packedFirst then i % 2 == 0 else i % 2 == 1
    if pf then
      let (dt, n) ← timePacked doc
      pt := pt.push dt; acc := acc + n
      let (dt, n) ← timeRef doc
      rt := rt.push dt; acc := acc + n
    else
      let (dt, n) ← timeRef doc
      rt := rt.push dt; acc := acc + n
      let (dt, n) ← timePacked doc
      pt := pt.push dt; acc := acc + n
  pure (rt, pt, acc)

private def nsPerToken (median tokens : Nat) : String :=
  if tokens == 0 then "0"
  else
    let f := median.toFloat / tokens.toFloat
    let scaled := (f * 1000.0).toUInt64.toNat
    let frac := scaled % 1000
    let fracStr := if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}" else s!"{frac}"
    s!"{scaled / 1000}.{fracStr}"

private def row (shape arm : String) (tokens : Nat) (st : Stat) : IO Unit :=
  IO.println s!"shape={shape} arm={arm} tokens={tokens} reps=63 median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} spread_ns={st.hi - st.lo} ns_per_token={nsPerToken st.median tokens}"

def runShape (name : String) (doc : Bytes) : IO Unit := do
  let refResult := parseBytes Limits.default doc
  let refToks := match refResult with
    | .ok t => t.tokens
    | .error _ => []
  let packResult := parsePackedRev Limits.default doc
  let packBuf := match packResult with
    | .ok (_, b) => b
    | .error _ => ByteArray.empty
  let refDigest := digestTokens doc refToks
  let packDigest := digestPacked doc packBuf
  let countEq := refToks.length == packBuf.size / 8
  IO.println s!"shape={name} bytes={doc.length} tokens={refToks.length} packed_tokens={packBuf.size / 8} counts_equal={countEq} out_fnv_ref={hex refDigest} out_fnv_packed={hex packDigest} digests_equal={refDigest == packDigest}"

  let _ ← timeRef doc
  let _ ← timePacked doc

  let reps := 21
  let (r0, p0, _) ← runRound doc reps true
  let (r1, p1, _) ← runRound doc reps false
  let (r2, p2, _) ← runRound doc reps true
  let rt := r0 ++ r1 ++ r2
  let pt := p0 ++ p1 ++ p2
  let rs := statOf rt
  let ps := statOf pt
  IO.println s!"shape={name} round_medians_ns=ref:{((statOf r0).median)},{(statOf r1).median},{(statOf r2).median} packed:{((statOf p0).median)},{(statOf p1).median},{(statOf p2).median}"
  let tokens := refToks.length
  row name "ref" tokens rs
  row name "packed" tokens ps
  let ratio := if ps.median == 0 then 0.0 else rs.median.toFloat / ps.median.toFloat
  IO.println s!"shape={name} speedup_ref_over_packed={ratio}"

def main (_args : List String) : IO Unit := do
  IO.println s!"probe=packed-tape-rev record_bits=64 kind_bits=4 span_bits=30 rounds=3 reps=21 entry=parseBytes(parseBytesRev)"
  IO.println s!"array_u64_probe_size={buildU64Array 4}"
  for (name, doc) in corpus do
    runShape name doc

end LeanLLVM.JSON.PackedRevProbe

def main (args : List String) : IO Unit := LeanLLVM.JSON.PackedRevProbe.main args
