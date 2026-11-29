# The packed tape's Lean contract

**Base `51be2fd`.** This page states a decision the conductor can take without
reading code: the record layout, the view and its laws, the adapter's price, and
what happens to the 241 theorems that already quantify over `Tape`. The skeleton
that backs every claim is `LeanLLVM/JSON/TapeLayout.lean`; it elaborates and
builds at this base (job counts in §6).

No file that is already a contract was edited. `Tape`, `Parse.lean`,
`docs/lean-llvm-public-contract.md` and `docs/json-entry-trust-boundary.md` are
unchanged.

---

## 1 · Decision

**Adopt a span-only 32+32 record: 8 bytes, little-endian, `start` in bytes 0–3
and `stop` in bytes 4–7, with no kind field.** The kind is the input's leading
byte at `start`, which names exactly one of the eleven token classes. The bound
is `2^32 - 1` bytes (`4 GiB - 1`).

Rejected: **2-bit class + 31+31** (same 8 bytes, bound `2^31 - 1`) because the
two class bits buy nothing the leading byte does not already name, and they
halve the reachable input. Rejected: the prototype's **4-bit kind + 30+30**
(bound `2^30 - 1`) because a caller-supplied `maxInput` above `2^30` makes the
codec drop the span's high bits silently — a wrong span that still points at
plausible bytes, so the corruption is a wrong token, not an error.

| layout | kind bits | start / stop | bound | 8 B/token | verdict |
|---|---:|---|---:|---|---|
| 4+30+30 (prototype) | 4 | 30 / 30 | `2^30 − 1` | yes | **reject**: silent truncation above `2^30` |
| 2-bit class + 31+31 | 2 | 31 / 31 | `2^31 − 1` | yes | **reject**: class is redundant, reach halved |
| span-only 32+32 | 0 | 32 / 32 | `2^32 − 1` | yes | **choose** |

The leading byte decides the class, so the class bits are a second encoding of a
fact already in the input:

```
'[' ']' '{' '}' ',' ':'   six structural kinds
'"'                       string
't' / 'f' / 'n'           true / false / null
'-' or '0'..'9'           number
```

`LegacyTruncates : Prop := ∃ start, start < 2^32 ∧ ¬ start < 2^30` is proved
(`legacyTruncates`), and `legacyBound < spanLimit` is proved. The point is not
that a span above `2^30` is common (a 1 MiB release never has one); it is that
the bound must be *the input bound*, not a second number the producer has to
remember to re-check against a caller-controlled `Limits.maxInput`.

**Consequence for the producer's admission test:** `input.length ≤ 2^32 - 1`
is the only span-safety condition. `Limits.maxInput` stays the caller's
configured limit; a producer refuses at `min maxInput (2^32 - 1)` and never at a
kind-bit-derived bound.

---

## 2 · The view and its four laws

A record is a span, and a span's meaning needs the input, so the view's real
domain is the source-backed pair `(input, records)` — the same pairing `Tape`
already carries (`Tape.input`, `Tape.tokens`). The ticket's `view : ByteArray →
List Token` is this pair in shorthand; a genuinely one-argument view is exactly
the 4+30+30 prototype, which stores the kind because it cannot read it.

```lean
def view (input buf : ByteArray) : List Token := viewRange input buf (buf.size / 8)
```

`spanAt buf k` reads record `k`; `tokenAt input s` reads `input[s.start]` for the
kind and returns the token at `s`. `viewRange` is the append-order prefix.

### The four laws

**1. Append.** Stated for a token (the ticket's form) and for a span:

```lean
theorem view_push (input buf : ByteArray) (s : Span) (law : BufferLaw buf s) :
    view input (pushSpan buf s) = view input buf ++ [tokenAt input s]

theorem view_pushTok (input buf : ByteArray) (t : Token) (law : BufferLaw buf t.span)
    (hkind : tokenAt input t.span = t) :
    view input (pushTok buf t) = view input buf ++ [t]
```

The two side conditions are not extra obligations invented here. `BufferLaw buf
s` is the producer's record codec (`§2.1`): alignment, earlier records
unchanged, the new record reads back as `s`. `hkind` is "the input names `t` at
`t.span`", which is what makes a kind-free record meaningful — and it is the
`WellFormed` predicate the producer already owes to `tape_valid`.

**2. Fold agreement, every pure step and initial state** (unconditional):

```lean
theorem fold_eq_foldl_view {α} (step : α → Token → α) (a : α) (input buf : ByteArray) :
    fold step a input buf = (view input buf).foldl step a
```

`fold` walks records by index and never builds the list; the right-hand side is
the specification. This is the law that lets the packed consumer answer the same
question as a `Tape` consumer at 8 bytes/token instead of ~134 ns/token.

**3. Index.** The list form and the lookup form (both proved):

```lean
theorem view_eq_map (input buf : ByteArray) :
    view input buf = (List.range (buf.size / 8)).map (fun j => tokenAt input (spanAt buf j))

theorem view_getElem? (input buf : ByteArray) (k : Nat) :
    (view input buf)[k]? =
      if k < buf.size / 8 then some (tokenAt input (spanAt buf k)) else none
```

**4. Length** (proved): `(view input buf).length = buf.size / 8`.

### 2.1 The producer's obligation, named

```lean
structure BufferLaw (buf : ByteArray) (s : Span) : Prop where
  aligned   : buf.size % 8 = 0
  read_lt   : ∀ k, k < buf.size / 8 → spanAt (pushSpan buf s) k = spanAt buf k
  read_last : spanAt (pushSpan buf s) (buf.size / 8) = s

def BufferLawHolds : Prop := ∀ buf s, Aligned buf → BufferLaw buf s
```

This is the whole interface between the codec and the contract. `BufferLawHolds`
is **stated and not proved** — the one open obligation, with a name, no `sorry`.
It is dischargeable from what is already in the tree: the byte plumbing
(`Array.getElem!_push_lt`, then `pushBytes`), and the base-256 decomposition
`n % 256 + 256*(n/256 % 256) + … = n` for `n < 2^32`, which `omega` closes
directly (checked at this toolchain). `pushSpan_size` is already proved, so a
discharge of `BufferLawHolds` makes `view_push` unconditional with no statement
change.

---

## 3 · The adapter

```lean
def toList (input buf : ByteArray) : List Token      -- linear: one cons per record
theorem toList_eq_view : toList input buf = view input buf
theorem toList_length  : (toList input buf).length = buf.size / 8
```

`toList` is not `view` by definition (that one appends, i.e. quadratic); it is a
tail-recursive cons walk, and `toList_eq_view` is the proof a caller reads it as
the view.

### Measured price

Measured on `tape-contract-01a21253` (`europe-west1-b`, `n4-highmem-8`) with
`probes/bench/ToListCost.lean`, nine repetitions, buffers delivered through an
`IO` action so the pure call is not floated out of the loop (the defect
`docs/json-public-profile.md` records for `PublicBench.runRow`):

| subject | tokens | input | median | min | **ns/token** |
|---|---:|---:|---:|---:|---:|
| synthetic `null,`-alternating dense tape | 400 000 | 1 000 000 B | 18.58 ms | 18.18 ms | **46** (min 45) |

Cross-check against the repository's own measurement of the same operation on
the real four shapes — `docs/json-public-profile.md`'s "token rebuild" column,
which rebuilds the `List Token` from pre-made descriptors:

| shape | rebuild | tokens | ns/token |
|---|---:|---:|---:|
| dense-1m | 31.16 ms | 489 329 | 63.7 |
| escaped-1m | 6.13 ms | 110 377 | 55.5 |
| numeric-1m | 1.47 ms | 74 899 | 19.6 |
| nested-1m | 31.19 ms | 1 048 451 | 29.7 |
| **suite** | **69.9 ms** | **1 723 056** | **40.6** |

**The number to quote a caller: 20–64 ns/token, 1.5–31 ms per 1 MiB, suite
≈41 ns/token.** That is 1–22× the native tape's own 0.72–1.43 ms/MiB. A caller
that needs the `List Token` pays it; the fast path must not ask.

---

## 4 · What survives

### 4.1 Count, at `51be2fd`

Counted by a script over `LeanLLVM/` in which a theorem counts when its
statement (from `theorem` through `:=`/`by`) mentions `Tape` or `.tokens`:

| quantity | count |
|---|---:|
| theorem statements mentioning `Tape` | **241** |
| … mentioning `.tokens` | **169** |
| … mentioning both | **156** |
| files with a `Tape` statement | **38** |
| `.tokens` occurrences in code and proofs | **753** |
| explicit `: Tape` bindings | **73** |
| anonymous `Tape` construction sites (`⟨bs, p.tokens⟩` etc.) | **8** |

The load-bearing ones are few and named: `tape_valid`, `tape_tokenBytes`
(`TapeCorrect`), `decodeTape_correct`, `accepted_is_rfc_text`,
`rfc_text_accepted_on_policy`, `parseRef_sound`, `parseRef_complete`
(`Correct`), their `parseBytes`/`parseBytesRev`/`parseBytesNative` restatements
(4 each = 12, in `Public`/`ParseRevPublic`/`PublicNative`), `parseRef_*_op`
(`SkipOp`), and the stage-2 family's `WalkAlign`/`TraceRow` lemmas that thread a
`Tape` through their premises.

### 4.2 Option A (recommended): `Tape` unchanged

`Tape` keeps exactly `input : ByteArray` and `tokens : List Token`. The packed
buffer denotes a `Tape` by the view:

```lean
def Tape.ofPacked (input buf : ByteArray) : Tape := ⟨input, view input buf⟩
@[simp] theorem Tape.ofPacked_tokens : (Tape.ofPacked input buf).tokens = view input buf
```

Consequences:

* **All 241 theorems stay true verbatim** of `Tape.ofPacked input buf`, because
  it is an ordinary `Tape` whose `tokens` is the view. No field, no re-proof, no
  caller change: `parseBytes`, `parseBytesRev`, `decodeTape`,
  `parseBytes_sound/_complete` are untouched.
* Theorems about the *entry* (`parseBytesRev_sound`, …) do **not** by themselves
  say a native producer's output is the reference entry's output. That is **one
  new theorem**, not 241: a refinement

  ```lean
  def PackedRefines (input buf : ByteArray) (t : Tape) : Prop :=
    t.input = input ∧ t.tokens = view input buf
  ```

  discharged by the native entry as `nativeParse l bs = .ok (Tape.ofPacked …)`
  with `PackedRefines` matching `parseBytesRev`'s tape. This is the same shape
  as the existing `parseBytesRev_eq` and belongs to the producer ticket.
* **Public-contract consequence: none to the frozen page.** `ParseResult`,
  `Tape`, `decodeTape` and the two named theorems are unchanged. The release
  claim gains a native-entry row (the producer's refinement theorem and its
  measured artifact), exactly like the existing `@[implemented_by]
  parseBytesRev` row; it does not re-open the contract.

### 4.3 Option B (rejected): `Tape` gains `packed : ByteArray`

`tokens` would become derived from `packed`. Cost:

* 8 anonymous construction sites (`⟨bs, p.tokens⟩` ×7, `⟨…, tokens⟩` ×1) plus
  every `Tape` the three entry definitions build must supply the new field;
* `parseBytes` would have to produce `packed` — i.e. the parser must run the
  packed producer, which is the thing being proved, before the theorem exists;
* `deriving DecidableEq, Repr` changes with the field, and 753 `.tokens` reads
  and the `Tape` records in proofs are reviewed for a field that no public
  statement needs;
* the 4-bit/30-bit bound would re-enter through the field's encoding.

No theorem's *statement* would break (they quantify over the fields they name),
but the parser would be asked to construct the very artefact whose equality is
the outstanding proof. **Do not add the field.** The packed buffer is an
internal representation; `Tape` is the public observation.

---

## 5 · Cost against the directive's target

The directive's measured route: native tape ≈3.0 ms for the four 1 MiB shapes
(0.72 / 0.39 / 0.46 / 1.43 ms/MiB), target ≈9 ms for the suite (≈2.25 ms/MiB).

The contract adds **zero runtime cost on the fold path**: `fold` is the record
walk (§2 law 2), `view`/`toList` are the diagnostic projections, and the skeleton
is definitions plus proofs, not a wrapper. The number that must not leak into the
consumer is §3's 20–64 ns/token: at dense's 489 329 tokens/MiB that is
≈31 ms/MiB, 30× the tape. So:

* **consumer contract:** fold over the buffer (`fold`), or over `Tape.ofPacked
  input buf`'s `tokens` only if it is already a `Tape`;
* **never** call `toList` on the fast path; quote §3 when a caller asks.

---

## 6 · The skeleton

| file | contents | status |
|---|---|---|
| `LeanLLVM/JSON/TapeLayout.lean` | layout, bound, class-of-byte, codec, `BufferLaw`, `view`, four laws, `fold`, `toList`, `Tape.ofPacked`, `PackedRefines` | **elaborates**; `lake build LeanLLVM.JSON.TapeLayout` = **8 jobs** |
| `probes/bench/ToListCost.lean` | the adapter measurement of §3 | builds and runs; `lake build tolist-cost` = **18 jobs**, 46 ns/token |

**Proved (no `sorry`):** `spanLimit_lt_two_pow_32`, `legacyBound_lt_spanLimit`,
`legacyTruncates`, `pushBytes_size`, `leBytes4_length`, `encodeSpan_length`,
`pushSpan_size`, `viewRange_length`, `view_length`, `viewRange_eq_map`,
`view_eq_map`, `view_getElem?`, `viewRange_push_eq`, `view_push`, `view_pushTok`,
`foldRange_eq_foldl`, `fold_eq_foldl_view`, `toListAux_eq_viewRange`,
`toList_eq_view`, `toList_length`, `Tape.ofPacked_input`,
`Tape.ofPacked_tokens`, `packedRefines_iff`.

**Named, not proved:**

* `BufferLawHolds` — the little-endian read-back round-trip (§2.1). The one
  codec obligation; everything the four laws need is derived from it.
* `PackedRefines` — the native entry's refinement to the reference tape. The
  producer's theorem, not a layout lemma.

`WellFormed` (every record's leading byte starts a token) is a predicate, not an
obligation: it is what the producer proves about its own output, and it is the
`hkind` side of `view_pushTok`.

Build evidence at `51be2fd` on the worker: the base's `Spec`/`Scan`/`Bytes`
sources are byte-identical to the image's build, so only `Tape.lean` (+10 lines
at this base) and the new module rebuilt — 8 jobs. The exe target adds the
probe and links `Tape`'s C object — 18 jobs.

Axiom footprint, read back with `#print axioms` at this base:
`view_push`, `view_pushTok`, `fold_eq_foldl_view`, `pushSpan_size` depend on
`[propext, Quot.sound]`; `view_getElem?`, `view_eq_map`, `view_length`,
`toList_eq_view`, `toList_length` on `[propext]`; `Tape.ofPacked_tokens` and
`legacyTruncates` on none. There is no `sorryAx`, so the pin's refusal of it
holds.

---

## 7 · Overlap with the unlanded patch

The local worktree carries an untracked `LeanLLVM/JSON/TapePacked.lean` — the
4+30+30 prototype: `Array UInt64` records, `view`/`view_push`/`fold`/
`fold_eq_foldl_view` over 30-bit fields, and `parsePacked` refusing above
`2^30 - 1`. This skeleton is the same law family with the span-only record:
`view_push`, `fold_eq_foldl_view` and the index lemma have the same statements
modulo the buffer type and the bound. If both land, the prototype's record
section should be replaced by `TapeLayout`'s, and `parsePacked`'s hard-coded
`1073741823` check becomes `min l.maxInput (2^32 - 1)`.

The 11-file byte-fix patch overlaps `Tape.lean` only by adding `Punct.byte`;
`TapeLayout` does not use it, so the two are independent. Base the skeleton on
`51be2fd`, as here; no contract file is touched either way.

---

## 8 · What the conductor decides

1. **Layout:** accept span-only 32+32 at bound `2^32 - 1`; retire the kind field.
2. **`Tape`:** keep it unchanged; admit the packed producer through
   `Tape.ofPacked` plus one refinement theorem (`PackedRefines`), not through a
   new field.
3. **Obligation:** fund the `BufferLawHolds` proof (small: byte plumbing plus
   `omega`), or accept it as the producer's named obligation and test the codec
   against it.
4. **Consumer:** fold over the buffer. `toList` is a diagnostic at 20–64
   ns/token and must not sit on the 9 ms path.
