/-
The packed-tape comparison under one downstream observation.

`PackedTapeRev.lean` timed the reference arm with `t.tokens.length` and the
packed arm with `buf.size / 8`: one arm walked the whole list, the other read an
O(1) field.  This file removes that asymmetry.  Both arms, inside the timed
region, consume the tape the way a reader consumes it — one visit per token, in
document order, mixing that token's (kind, start, stop) into an FNV-1a digest
with the same step function.  Neither arm may read a length; the token count
falls out of the fold and is reported from a parse outside the timing.

Observation, stated before any number:

    obs : Tape -> UInt64
    obs t = foldl (fun h tok => fnvByte (fnvNat (fnvNat h tok.start) tok.stop)
                                   (kindByte tok.kind)) seed t

applied to the logical tape in document order: for `ref`, the list
`parseBytes Limits.default doc` returns; for `packed`, the records of
`parsePackedRev`'s buffer, decoded in append order.  Equal digests over all
four shapes are the check that both arms expose the same token sequence.

The timed region for each arm is `descent + obs`; the digest is returned and
mixed into a printed accumulator so the computation cannot be dropped.  The
count-observation phase at the end reproduces the earlier probe's timed region
(`tokens.length` versus `size / 8`) on this host, for comparison only.

The descent below is `PackedTapeRev.lean`'s, unchanged and copied verbatim
(lines 37-331, 396-425 of the revision this ran against): the point of the
comparison is that only the observation differs between the two files.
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

/-! ### The shared observation -/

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

/-- One visit per record, in append order, over the packed buffer. -/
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

/-! ### Timed arms, equal observation -/

@[noinline] private def timeRef (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match parseBytes Limits.default doc with
    | .ok t => obsTokens t.tokens
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

@[noinline] private def timePacked (doc : Bytes) : IO (Nat × UInt64) := do
  let t0 ← IO.monoNanosNow
  let h := match parsePackedRev Limits.default doc with
    | .ok (_, b) => obsPacked b
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, h)

/-- The earlier probe's timed region, kept only to reproduce its numbers here:
one arm walks the list, the other reads a size. -/
@[noinline] private def timeRefCount (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match parseBytes Limits.default doc with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

@[noinline] private def timePackedCount (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match parsePackedRev Limits.default doc with
    | .ok (_, b) => b.size / 8
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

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

private def nsPerToken (median tokens : Nat) : String :=
  if tokens == 0 then "0"
  else
    let f := median.toFloat / tokens.toFloat
    let scaled := (f * 1000.0).toUInt64.toNat
    let frac := scaled % 1000
    let fracStr := if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}" else s!"{frac}"
    s!"{scaled / 1000}.{fracStr}"

private def ratioStr (a b : Nat) : String :=
  if b == 0 then "0"
  else
    let f := a.toFloat / b.toFloat
    let scaled := (f * 1000.0).toUInt64.toNat
    let frac := scaled % 1000
    let fracStr := if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}" else s!"{frac}"
    s!"{scaled / 1000}.{fracStr}"

/-! ### The runs -/

/-- Equal-observation phase: 3 rounds x 21 reps, arms alternating within a rep,
the first arm flipping every rep.  Returns per-round medians and all samples. -/
private def runEqual (doc : Bytes) (reps : Nat) :
    IO (Array Nat × Array Nat × Array UInt64) := do
  let mut rt : Array Nat := #[]
  let mut pt : Array Nat := #[]
  let mut digests : Array UInt64 := #[]
  for i in List.range reps do
    let pf := i % 2 == 0
    if pf then
      let (dt, h) ← timePacked doc
      pt := pt.push dt; digests := digests.push h
      let (dt, h) ← timeRef doc
      rt := rt.push dt; digests := digests.push h
    else
      let (dt, h) ← timeRef doc
      rt := rt.push dt; digests := digests.push h
      let (dt, h) ← timePacked doc
      pt := pt.push dt; digests := digests.push h
  pure (rt, pt, digests)

private def runCount (doc : Bytes) (reps : Nat) : IO (Array Nat × Array Nat) := do
  let mut rt : Array Nat := #[]
  let mut pt : Array Nat := #[]
  for i in List.range reps do
    let pf := i % 2 == 0
    if pf then
      let (dt, _) ← timePackedCount doc
      pt := pt.push dt
      let (dt, _) ← timeRefCount doc
      rt := rt.push dt
    else
      let (dt, _) ← timeRefCount doc
      rt := rt.push dt
      let (dt, _) ← timePackedCount doc
      pt := pt.push dt
  pure (rt, pt)

private def row (shape arm : String) (tokens : Nat) (st : Stat) : IO Unit :=
  IO.println s!"shape={shape} arm={arm} tokens={tokens} reps=63 median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} spread_ns={st.hi - st.lo} ns_per_token={nsPerToken st.median tokens}"

/-- One shape, both observations.  Returns the two phases' medians so the suite
sums can be formed: (ref_equal, packed_equal, ref_count, packed_count). -/
def runShape (name : String) (doc : Bytes) : IO (Nat × Nat × Nat × Nat) := do
  -- Count and digest from parses outside the timed region.
  let (refToks, refDigest) := match parseBytes Limits.default doc with
    | .ok t => (t.tokens.length, obsTokens t.tokens)
    | .error _ => (0, 0)
  let (packToks, packDigest) := match parsePackedRev Limits.default doc with
    | .ok (_, b) => (b.size / 8, obsPacked b)
    | .error _ => (0, 0)
  IO.println s!"shape={name} bytes={doc.length} tokens={refToks} packed_tokens={packToks} counts_equal={refToks == packToks} digest_ref={hex refDigest} digest_packed={hex packDigest} digests_equal={refDigest == packDigest}"

  -- Warm-up, not timed.
  let _ ← timeRef doc
  let _ ← timePacked doc

  let reps := 21
  let (r0, p0, d0) ← runEqual doc reps
  let (r1, p1, d1) ← runEqual doc reps
  let (r2, p2, d2) ← runEqual doc reps
  let digests := d0 ++ d1 ++ d2
  let allSame := digests.all (· == digests[0]!)
  IO.println s!"shape={name} phase=equal rounds_medians_ns=ref:{((statOf r0).median)},{(statOf r1).median},{(statOf r2).median} packed:{((statOf p0).median)},{(statOf p1).median},{(statOf p2).median} digest_samples={digests.size} digest_equal_to_first={allSame}"
  let rt := r0 ++ r1 ++ r2
  let pt := p0 ++ p1 ++ p2
  let rs := statOf rt
  let ps := statOf pt
  row name "ref" refToks rs
  row name "packed" packToks ps
  IO.println s!"shape={name} phase=equal speedup_ref_over_packed={ratioStr rs.median ps.median}"

  let (cr0, cp0) ← runCount doc reps
  let (cr1, cp1) ← runCount doc reps
  let (cr2, cp2) ← runCount doc reps
  let crt := cr0 ++ cr1 ++ cr2
  let cpt := cp0 ++ cp1 ++ cp2
  let crs := statOf crt
  let cps := statOf cpt
  IO.println s!"shape={name} phase=count rounds_medians_ns=ref:{((statOf cr0).median)},{(statOf cr1).median},{(statOf cr2).median} packed:{((statOf cp0).median)},{(statOf cp1).median},{(statOf cp2).median}"
  row name "ref" refToks crs
  row name "packed" packToks cps
  IO.println s!"shape={name} phase=count speedup_ref_over_packed={ratioStr crs.median cps.median}"

  pure (rs.median, ps.median, crs.median, cps.median)

/-- The encoder's own boundary: which (start, stop) pairs survive a round trip
through `enc`.  Printed so the offset bound is demonstrated by the encoding, not
asserted about it. -/
def reportOffsetBound : IO Unit := do
  let decode (w : UInt64) : Nat × Nat × Nat :=
    (((w &&& (0xF : UInt64)).toNat,
      ((w >>> 4) &&& (0x3FFFFFFF : UInt64)).toNat,
      ((w >>> 34) &&& (0x3FFFFFFF : UInt64)).toNat))
  let m := 0x3FFFFFFF
  IO.println s!"offset_bound: span_bits=30 field_max={m} bytes_max_representable={m} bits_total=64 kind_bits=4"
  for (start, stop) in [(m, m), (m - 1, m), (m + 1, m + 1), (0, m)] do
    let w := enc 0 start stop
    let (k, s', e') := decode w
    IO.println s!"offset_bound: enc(kind=0,start={start},stop={stop}) word={w} decoded_kind={k} decoded_start={s'} decoded_stop={e'} roundtrip={s' == start && e' == stop}"

def main (_args : List String) : IO Unit := do
  IO.println s!"probe=packed-tape-fair record_bits=64 kind_bits=4 span_bits=30 rounds=3 reps=21 observation=fnv1a-per-token(kind,start,stop)-in-document-order entry=parseBytes(parseBytesRev)"
  let mut refSum := 0
  let mut packSum := 0
  let mut countRefSum := 0
  let mut countPackSum := 0
  for (name, doc) in corpus do
    let (r, p, cr, cp) ← runShape name doc
    refSum := refSum + r
    packSum := packSum + p
    countRefSum := countRefSum + cr
    countPackSum := countPackSum + cp
  reportOffsetBound
  IO.println s!"suite phase=equal shapes={corpus.length} ref_sum_median_ns={refSum} packed_sum_median_ns={packSum} speedup_ref_over_packed={ratioStr refSum packSum}"
  IO.println s!"suite phase=count shapes={corpus.length} ref_sum_median_ns={countRefSum} packed_sum_median_ns={countPackSum} speedup_ref_over_packed={ratioStr countRefSum countPackSum} note=length-vs-size-timed-region"


end LeanLLVM.JSON.PackedRevProbe

def main (args : List String) : IO Unit := LeanLLVM.JSON.PackedRevProbe.main args
