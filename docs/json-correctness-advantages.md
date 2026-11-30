# Where we are more correct than the comparators, and where we are only stricter

**30 November 2026 · base `f994f8e`.** A page that keeps every example, so the claim is not made
casually in chat and lost. Each row states the normative status, because RFC 8259 *permits* several
of the things a tree builder does, and "more correct" must not swallow "different".

## The three tiers

1. **Fidelity — information is not lost.** This is the only tier where "more correct" is
   defensible without argument: the other actor's answer is a strictly weaker record of the input.
2. **Strictness — we refuse what they accept.** A product policy. Arguable, never called
   correctness.
3. **Certified correspondence — trust, not correctness.** Our properties are theorems; theirs are
   tests. A bug we do not have would still be our bug.

## Tier 1: fidelity

The value model is our own declaration, from `LeanLLVM/JSON/Spec.lean`:

    Numbers keep their exact source lexeme.  Object members are ordered and may repeat a key.

    | number (lexeme : Bytes) : Value
    | object (members : List (List Nat × Value)) : Value

| input | ours (certified parser) | yyjson 0.13.0, `NOFLAG` | spec status |
|---|---|---|---|
| `[1e400]` | accepted; lexeme `1e400` preserved | refused: out of binary64 range | RFC 8259 §6 **permits** a range limit; ours loses nothing |
| `[123456789012345678901234567890]` | accepted; digits preserved | no `u64`/`i64`/`double` holds it exactly: refused, or rounded under `BIGNUM_AS_RAW` | §6 permits; ours is exact |
| `[1e2]`, `[1.0]` | text preserved | normalised through the `double` round-trip on re-serialisation | §6 permits; ours round-trips byte-identically |
| `{"a":1,"a":2}` | both members, in order | one value per key (last wins in practice) | §4 leaves duplicate names **undefined**; preserving is the lossless reading |

The measurement of this table is in flight (`FidelityCompare`); when it reports, the cells become
observed rather than expected, and any contradiction replaces the claim.

## Tier 2: strictness (arguable, not correctness)

| input | ours | yyjson | standing |
|---|---|---|---|
| raw or escaped noncharacter `U+FDD0`, `U+FFFF` | **refused** (`Policy.noncharacter`) | accepted | noncharacters are valid Unicode and RFC 8259 does not forbid them; this is a product policy, and refusing is defensible for text corpora but is **not** conformance |

## Tier 3: certified correspondence

| property | ours | comparators |
|---|---|---|
| UTF-8 validity verdict | `utf8_stage_refines`, proved | tested |
| escape validation equals the expander's verdict | `validatePositions_ok_iff`, proved | n/a (they do not separate the two) |
| body verdict at the corrected premise | proved at `RawSegmentsClean`, with the counterexample that made the earlier premise false | n/a |
| structural fold equals its specification | `summaryOfTapeFast_eq`, proved | n/a |

These are advantages in *trust*, not in output: nothing here makes a document parse that the
comparators refuse.

## Deliberately recorded as *not* advantages

Checked, not assumed, so they cannot creep back into a claim:

- **nesting depth**: our `Limits.default.maxDepth` is **128**, the same as yyjson's default — no
  advantage; the kernel's hard cap is 520, reachable only by asking for it;
- **lone surrogates**: all three refuse;
- **BOM**: all three refuse;
- **UTF-8 validity**: all three refuse invalid sequences;
- **object member order**: yyjson's DOM is ordered too; the difference is duplicates, not order;
- **speed**: a performance number is not a correctness claim, and it lives in
  `docs/json-cross-library-result.md` where the corpus and the comparator arms are stated.

## How to use this page

An example belongs here only if the row names the input, the observed behaviour of both actors on
*this* build, and the normative status. A claim without those three is not preserved here; it is
replaced by the measurement that settles it.
