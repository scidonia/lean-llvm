# The frozen public contract

**28 November 2026 · baseline `fec67ca`**

This page replaces the schematic signature in `docs/lean-llvm-generic-json-north-star.md`
with the repository's own names, and freezes it. Every proof ticket is judged
against this page, and a ticket whose obligation holds only after substituting a
particular document is reported as a missing general invariant, not as progress.

## The entry

```lean
parseBytes (l : Limits) (bs : Bytes) : ParseResult
```

`Limits` carries the configured input, depth and token limits (`Limits.default` is
the released configuration). `ParseResult` is the existing result type, with its
existing error policy: a refusal carries the reason and any exposed offset, a limit
outcome carries no syntax verdict, and the two are never conflated.

Release configuration: `Limits.default`, quantified as a fixed configuration. A
later release may quantify over configurations the implementation supports; that is
a new reach, not a re-interpretation of this one.

## What the caller may assume, and may not

Assumed: the caller ABI for buffers — ownership, alignment, lifetime, and that the
input is immutable for the duration of the call. These are stated once, beside the
proof.

**Never assumed:** that the input is valid JSON, that any run accepts, what the
final bytes are, or that the parser is correct. An ABI assumption that implies any
of those is the defect this freeze exists to prevent.

## The two theorems the contract names

Existing, reusable, and to be restated at the entry rather than re-proved:

| obligation | repository name | what it says |
|---|---|---|
| soundness | `parseRef_sound` | a successful `parseBytes` yields a tape over **the same bytes** that decodes to the grammar value |
| completeness | `parseRef_complete` | **every** `ValidDocument bs v` within the limits succeeds, and its result denotes `v` |

The public statement is their composition at `parseBytes`, quantified over `∀ bs`
(with `∀ l = Limits.default`), and its **premises are exactly: the ABI assumptions
and `ValidDocument`/limit facts about the input**. No premise may mention the
parser's own success.

## The tape is the result; the value is its projection

`ParseResult.ok` carries a `Tape`, not a `Value`, and this page adds no second
result: the value is what `decodeTape` reads from the returned tape's spans and the
caller's bytes. The parse therefore does not have to construct one, and the shipped
implementation does not:

```lean
parseBytesRev (l : Limits) (bs : Bytes) : ParseResult
```

is the same descent without the value bookkeeping and with its token accumulator
threaded in reverse order, reversed once at the tape boundary — same outcome
priority, same tokens, same indices, same refusals. `Parse.lean` marks `parseBytes` with
`@[implemented_by parseBytesRev]`, so the compiled entry is the value-free one;
the kernel definition the proofs speak of is unchanged.

Three theorems make this a refinement rather than a substitution:

| obligation | repository name | what it says |
|---|---|---|
| agreement | `parseBytesRev_eq` | for every `l` and `bs`, `parseBytesRev l bs = parseBytes l bs` |
| soundness at the tape entry | `parseBytesRev_sound` | the same two conjuncts as `parseRef_sound`, at `parseBytesRev` |
| completeness at the tape entry | `parseBytesRev_complete` | the same statement as `parseRef_complete`, at `parseBytesRev` |

Neither obligation is weakened: a successful tape still decodes to a value
`ValidDocument` assigns to the very bytes handed in, and completeness still
produces a tape whose decode is the `v` the premises name. The `implemented_by`
link is part of the compiler-trust row (L2), exactly as any other compiled
definition is; the equality it relies on is proved, not assumed.

## The numeric decision

The scalar grammar preserves number lexemes. The event-value route canonicalises
them to binary64 and has an exit for an accepted lexeme whose canonicalisation
yields no value.

**Decision: the first generic API keeps the scalar semantics.** The binary64 view
stays an explicitly specified projection. To advertise it as total, its conversion
coverage must be proved or a lossless alternative specified for numbers outside its
range — and equality of two *failed* optional decodes establishes no value at all.

## The ledger

| # | assumption | producer | consumer |
|---|---|---|---|
| L1 | the caller ABI for buffers (ownership, alignment, lifetime) | the caller, stated once | every public theorem |
| L2 | the pinned compiler/backend and FFI trust row | release engineering | the linked-unit claim, not the Lean statement |
| L3 | the artifact correspondence (proved IR ↔ shipped object) | release engineering, measured | the release claim, never a Lean theorem |

The Lean statement itself rests on **L1 only**. L2 and L3 belong to the release
claim and are never premises of `parseRef_sound`/`parseRef_complete`.

## The operation interface (milestone B)

One replaceable operation, with a result and laws that mention no document:

```lean
structure SkipOp where
  run  : Bytes → Nat → Nat
  law  : ∀ bs i, run bs i = skipFrom bs i
```

The parser is proven once, parameterised by `SkipOp`; specialising it to `skipFrom`
gives the scalar baseline, and to the mask kernel gives the native one. The
substitution lemma is the deliverable; grammar cases are not reopened for the next
kernel.

## The benchmark target

Same output, same inputs, same hardware, same limits, for the **public entry** —
not the event route:

- the scalar baseline (the reference `parseValue` wrapper, which builds the tree)
  against the shipped `parseBytes`, in one artifact and in separate processes, so
  the two rows are the same work before and after the value-free substitution;
- dense, escaped, numeric and nested 1 MiB documents plus small inputs, with
  medians, spread and a predeclared numerical target;
- every row naming the linked artifact's digest and the fast-path coverage
  actually taken.

The instrument is `probes/bench/PublicProfile.lean`, driven by
`probes/bench/public-profile.sh`; its arms print a `doc_fnv`/`out_fnv` pair per
row, which is the check that every arm parsed the same bytes to the same tokens.
The native substitution has a paired instrument of its own,
`probes/bench/PublicNativePaired.lean` and `public-native-paired.sh`, which times
the released entry, the reference descent at the scalar skip, and the reference
descent at the mask operation in one rotated round. The operation interface is
proved at the reference descent, so the last two arms are the like-for-like
comparison of the skip, while the released entry's row is a different descent at
this tree; the instrument prints both differences and the section that reads
them is `docs/json-public-profile.md`'s "The native entry, measured against the
scalar one".

The existing route's phase shares (value construction 92.7% dense) identify a lead
for *that* route; they are not a measurement of this entry, and the page says so
rather than borrowing them.

## Standing order

A ticket that needs a particular document to hold is a **missing general
invariant**: report it, keep the ticket open, and use the document as a test or a
counterexample. Concrete documents earn their keep by falsifying a general lemma,
not by substituting for one.
