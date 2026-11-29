/-
Attribution for the shipped entry, measured beside it rather than inside it.

Two things are measured here, and neither is in the release build's path:

  * `notok` — the same descent the shipped entry runs (`parseValueRev`'s grammar,
    cursor proofs and call sequence), with every token replaced by a count.
    It calls `skipFrom`, `scanCharsEnd`, `numScan` and `HasPrefixB` at exactly
    the entry's call sites, so `ref - notok` is the token tape's own cost:
    the `Token`/`Span` records, their cons cells, and the one boundary
    `List.reverse`, together with the collection those allocations trigger.

  * replays — one scanner re-run per token of the reference tape's own spans
    (`numScan`, the reference `numRunFrom`+`numLexB`, `scanCharsEnd`), a
    boundary `List.reverse` of the reference token list, and a fixed-token cons
    list of the same length.  These are per-call and per-token prices, not
    shares: a replay loop's cost is not the descent's.

`--mode=one` performs a single `parseBytes Limits.default` call and prints its
digest, for an instruction-counting profiler run; `--mode=clocks` is the timing
mode.  `notok`'s count must equal the entry's token count before the two times
are subtracted.

    leanllvm-json-entry-attrib [--mode one|clocks] [--reps N]
        [--scenario NAME] [--artifact SHA256]
-/
import LeanLLVM.JSON.Tape
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON.EntryAttrib

open LeanLLVM.JSON

/-! ### Corpora, identical to `PublicProfile`'s -/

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
  [ ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-! ### The descent with the tape removed

One definition group: `Parse.lean`'s `...Rev` descent with each leaf's token
dropped and its count kept.  The guards, the `skipFrom`/`scanCharsEnd`/
`numScan`/`HasPrefixB` calls, and the order in which they run are the entry's.
Only the accumulating payload differs. -/

structure ParsedNT (src : Nat) where
  count : Nat
  next : Nat
  consumed : src < next

structure ArrayTailNT (src : Nat) where
  count : Nat
  next : Nat
  moved : src ≤ next

structure ObjectTailNT (src : Nat) where
  count : Nat
  next : Nat
  moved : src ≤ next

structure KeyNT (src : Nat) where
  next : Nat
  consumed : src < next

def parseKeyNT (bs : Bytes) (i : Nat) : Step (KeyNT i) :=
  match hb : bs[i]? with
  | some 0x22 =>
      match hs : scanCharsEnd bs (i + 1) 0 with
      | .error e => .fail (.invalid (rejectOf i e))
      | .ok (_cs, stop) =>
          .done { next := stop.val,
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

/-- The reference number leaf: the maximal constituent run, validated by the
grammar.  This tree's entry scans numbers the same way, so the count walk does
too. -/
def numLeaf (bs : Bytes) (i : Nat) : Option Nat :=
  if numLexB (numRunFrom bs i) then some (i + (numRunFrom bs i).length) else none

def parseNumberNT (bs : Bytes) (i : Nat) : Step (ParsedNT i) :=
  match h : numLeaf bs i with
  | some stop =>
      .done { count := 1, next := stop,
              consumed := by
                unfold numLeaf at h
                split at h
                · rename_i hlex
                  have hstop : stop = i + (numRunFrom bs i).length :=
                    (Option.some.inj h).symm
                  have hpos := numLexB_nonempty _ hlex
                  have hlen := numRunFrom_length_le bs i
                  omega
                · cases h }
  | none => .fail (.invalid (.badNumber i))

def parseLiteralNT (bs : Bytes) (i : Nat) (lit : Bytes)
    (hlit : 0 < lit.length) : Step (ParsedNT i) :=
  match hl : HasPrefixB bs i lit with
  | true =>
      .done { count := 1, next := i + lit.length, consumed := by omega }
  | false => .fail (.invalid (.badLiteral i lit))

mutual

def parseValueNT (bs : Bytes) (i depth : Nat) : Step (ParsedNT i) :=
  match hb : bs[i]? with
  | none => .fail (.invalid (.unexpectedEnd i))
  | some 0x5B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x5D) then
          .done { count := 2, next := first + 1, consumed := by omega }
        else
          match parseValueNT bs first (depth - 1) with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by have := pv.consumed; omega
            match parseElemsTailNT bs pv.next (depth - 1) (pv.count + 1) with
            | .fail e => .fail e
            | .done t =>
              if decide (bs[t.next]? = some 0x5D) then
                .done { count := t.count + 1, next := t.next + 1,
                        consumed := by have := t.moved; omega }
              else .fail (.invalid (.expectedCloseBracket t.next))
  | some 0x7B =>
      if depth = 0 then .fail .depthExceeded
      else
        have hi : i < bs.length := length_gt_of_get? hb
        let first := skipFrom bs (i + 1)
        have hfirst : i < first := by have := skipFrom_ge bs (i + 1); omega
        if decide (bs[first]? = some 0x7D) then
          .done { count := 2, next := first + 1, consumed := by omega }
        else
          match parseKeyNT bs first with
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
              match parseValueNT bs (skipFrom bs (skipFrom bs k.next + 1)) (depth - 1) with
              | .fail e => .fail e
              | .done pv =>
                have hpos : i < pv.next := by
                  have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
                  have h2 := pv.consumed
                  omega
                match parseMembersTailNT bs pv.next (depth - 1)
                        (pv.count + 3) with
                | .fail e => .fail e
                | .done t =>
                  if decide (bs[t.next]? = some 0x7D) then
                    .done { count := t.count + 1, next := t.next + 1,
                            consumed := by have := t.moved; omega }
                  else .fail (.invalid (.expectedCloseBrace t.next))
  | some 0x22 =>
      match parseKeyNT bs i with
      | .fail e => .fail e
      | .done k => .done { count := 1, next := k.next, consumed := k.consumed }
  | some 0x74 =>
      parseLiteralNT bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65]) (by decide)
  | some 0x66 =>
      parseLiteralNT bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) (by decide)
  | some 0x6E =>
      parseLiteralNT bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) (by decide)
  | some b =>
      if decide (b = 0x2D) || IsDigitB b then parseNumberNT bs i
      else .fail (.invalid (.unexpectedByte i b))
termination_by bs.length - i
decreasing_by all_goals omega

def parseElemsTailNT (bs : Bytes) (i depth acc : Nat) : Step (ArrayTailNT i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseValueNT bs (skipFrom bs (skipFrom bs i + 1)) depth with
      | .fail e => .fail e
      | .done pv =>
        have hnext : i < pv.next := by have := pv.consumed; omega
        match parseElemsTailNT bs pv.next depth (acc + 1 + pv.count) with
        | .fail e => .fail e
        | .done t =>
          .done { count := t.count, next := t.next,
                  moved := by have := t.moved; omega }
  | _ => .done { count := acc, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

def parseMembersTailNT (bs : Bytes) (i depth acc : Nat) : Step (ObjectTailNT i) :=
  match hc : bs[skipFrom bs i]? with
  | some 0x2C =>
      have hcomma : skipFrom bs i < bs.length := length_gt_of_get? hc
      have hi : i < bs.length := by have := skipFrom_ge bs i; omega
      have hpos : i < skipFrom bs (skipFrom bs i + 1) := by
        have h1 := skipFrom_ge bs i
        have h2 := skipFrom_ge bs (skipFrom bs i + 1)
        omega
      match parseKeyNT bs (skipFrom bs (skipFrom bs i + 1)) with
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
          match parseValueNT bs (skipFrom bs (skipFrom bs k.next + 1)) depth with
          | .fail e => .fail e
          | .done pv =>
            have hnext : i < pv.next := by
              have h1 := skipFrom_ge bs (skipFrom bs k.next + 1)
              have h2 := pv.consumed
              omega
            match parseMembersTailNT bs pv.next depth (acc + 3 + pv.count) with
            | .fail e => .fail e
            | .done t =>
              .done { count := t.count, next := t.next,
                      moved := by have := t.moved; omega }
  | _ => .done { count := acc, next := skipFrom bs i,
                 moved := by have := skipFrom_ge bs i; omega }
termination_by bs.length - i
decreasing_by all_goals omega

end

/-- The whole-document walk with the entry's outcome priority, returning the
token count instead of the tokens. -/
def parseCount (l : Limits) (bs : Bytes) : Except ParseError Nat :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValueNT bs (skipFrom bs 0) l.maxDepth with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.count ≤ l.maxTokens then .ok p.count
        else .error .outOfCapacity
    | .fail e => .error e

/-! ### Digests -/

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

/-- The byte a structural kind denotes; the digest names the six constructors
rather than depending on a projection. -/
private def punctByte : Punct → UInt8
  | .openBracket => 0x5B
  | .closeBracket => 0x5D
  | .openBrace => 0x7B
  | .closeBrace => 0x7D
  | .comma => 0x2C
  | .colon => 0x3A

private def tokenDigest (h : UInt64) (t : Token) : UInt64 :=
  let s := t.span
  let h := fnvNat (fnvNat h s.start) s.stop
  match t with
  | .punct k _ => fnvByte h (punctByte k)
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

/-! ### Replays -/

/-- One `numScan` per number token, at the entry's own call sites. -/
def replayNumScan (doc : Bytes) (starts : Array Nat) : Nat :=
  starts.foldl (fun acc s =>
    match numLeaf doc s with
    | some stop => acc + stop + 1
    | none => acc) 0

/-- One reference `numRunFrom`+`numLexB` per number token: the number leaf the
`count` variant of `PublicProfile` still uses. -/
def replayNumOld (doc : Bytes) (starts : Array Nat) : Nat :=
  starts.foldl (fun acc s =>
    let lex := numRunFrom doc s
    if numLexB lex then acc + lex.length + 1 else acc) 0

/-- One `scanCharsEnd` per string token, at the entry's own call sites. -/
def replayStrings (doc : Bytes) (starts : Array Nat) : Nat :=
  starts.foldl (fun acc s =>
    match scanCharsEnd doc (s + 1) 0 with
    | .ok (cs, _) => match cs with
        | [] => acc + 1
        | c :: _ => acc + c + 1
    | .error _ => acc) 0

/-- `skipFrom` at every token start and stop: an upper bound on the descent's
own call count, which the descent calls at a subset of these. -/
def replaySkip (doc : Bytes) (bounds : Array Nat) : Nat :=
  bounds.foldl (fun acc i => acc + skipFrom doc i) 0

/-- The boundary `List.reverse` of the reference tape, which the entry performs
once after the descent. -/
def replayReverse (ts : List Token) : Nat :=
  let r := ts.reverse
  r.length + (match r with | [] => 0 | t :: _ => t.span.stop % 2)

/-- The length walk a caller that counts the tape performs; the entry returns the
tape, so this is the instrument's own row, not the entry's. -/
def replayLength (ts : List Token) : Nat :=
  ts.length

/-- `n` cons cells carrying one fixed token: the tape's cons work without any
per-token record. -/
def buildConses (n : Nat) (t : Token) : Nat :=
  let rec go : Nat → List Token → List Token
    | 0, acc => acc
    | k + 1, acc => go k (t :: acc)
  (go n []).length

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

private def oneRef (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneCount (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := match parseCount Limits.default doc with
    | .ok n => n
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneNumScan (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayNumScan p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneNumOld (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayNumOld p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneStrings (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayStrings p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneSkip (p : Bytes × Array Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replaySkip p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneReverse (ts : List Token) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := replayReverse ts
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneCons (p : Nat × Token) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := buildConses p.1 p.2
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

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

/-! ### Driver -/

structure Config where
  mode : String := "clocks"
  reps : Nat := 21
  artifact : String := "unrecorded"
  only : Option String := none

private def parseArgs (c : Config) : List String → Config
  | [] => c
  | "--mode" :: m :: rest => parseArgs { c with mode := m } rest
  | "--reps" :: n :: rest => parseArgs { c with reps := n.toNat! } rest
  | "--artifact" :: a :: rest => parseArgs { c with artifact := a } rest
  | "--scenario" :: s :: rest => parseArgs { c with only := some s } rest
  | _ :: rest => parseArgs c rest
termination_by l => l.length

private def row (name variant : String) (artifact : String) (bytes tokens : Nat)
    (st : Stat) (extra : String) : IO Unit :=
  IO.println s!"scenario={name} variant={variant} bytes={bytes} tokens={tokens} artifact_sha256={artifact} reps={st.times.length} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} spread_ns={st.hi - st.lo}{extra}"

private def kindsOf (ts : List Token) : Nat × Array Nat × Array Nat × Array Nat :=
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
    return (ts.length, strings, numbers, bounds)

private def runOne (name : String) (doc : Bytes) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  IO.println s!"scenario={name} variant=one-parse bytes={doc.length} tokens={n} ns={t1 - t0}"

private def runScenario (c : Config) (name : String) (doc : Bytes) : IO Unit := do
  IO.println s!"scenario_doc={name} bytes={doc.length} doc_fnv={hex (fnvBytes seed doc)}"
  let (refStat, _) ← collect c.reps oneRef doc
  let (countStat, _) ← collect c.reps oneCount doc

  let refResult := parseBytes Limits.default doc
  let refToks := match refResult with
    | .ok t => t.tokens
    | .error _ => []
  let refOut := refDigest doc refResult
  let (nToks, stringStarts, numberStarts, bounds) := kindsOf refToks
  let countN := match parseCount Limits.default doc with
    | .ok n => n
    | .error _ => 0

  row name "ref" c.artifact doc.length nToks refStat
    s!" out_fnv={hex refOut} ok={match refResult with | .ok _ => 1 | .error _ => 0}"
  row name "notok" c.artifact doc.length countN countStat
    s!" same_count={(countN == nToks)}"

  let (nsStat, nsSum) ← collect c.reps oneNumScan (doc, numberStarts)
  row name "replay-numscan" c.artifact doc.length nToks nsStat
    s!" calls={numberStarts.size} checksum={nsSum}"

  let (noStat, noSum) ← collect c.reps oneNumOld (doc, numberStarts)
  row name "replay-numold" c.artifact doc.length nToks noStat
    s!" calls={numberStarts.size} checksum={noSum}"

  let (stringStat, stringSum) ← collect c.reps oneStrings (doc, stringStarts)
  row name "replay-string" c.artifact doc.length nToks stringStat
    s!" calls={stringStarts.size} checksum={stringSum}"

  let (skipStat, skipSum) ← collect c.reps oneSkip (doc, bounds)
  row name "replay-skip" c.artifact doc.length nToks skipStat
    s!" calls={bounds.size} checksum={skipSum}"

  let (revStat, _) ← collect c.reps oneReverse refToks
  row name "replay-reverse" c.artifact doc.length nToks revStat ""

  let (lenStat, _) ← collect c.reps (fun ts => do
    let t0 ← IO.monoNanosNow
    let n := replayLength ts
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, n)) refToks
  row name "replay-length" c.artifact doc.length nToks lenStat ""

  let fixedTok : Token := .punct .openBracket ⟨0, 1⟩
  let (consStat, _) ← collect c.reps oneCons (nToks, fixedTok)
  row name "replay-cons" c.artifact doc.length nToks consStat ""

def main (args : List String) : IO Unit := do
  let c := parseArgs {} args
  IO.println s!"entry=parseBytes limits=default mode={c.mode} artifact_sha256={c.artifact} reps={c.reps}"
  for entry in corpus do
    let (name, doc) := entry
    match c.only with
    | some s => if s == name then
        if c.mode == "one" then runOne name doc else runScenario c name doc
    | none =>
        if c.mode == "one" then runOne name doc else runScenario c name doc

end LeanLLVM.JSON.EntryAttrib

def main (args : List String) : IO Unit := LeanLLVM.JSON.EntryAttrib.main args
