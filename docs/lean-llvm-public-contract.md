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

- the scalar baseline through `parseBytes`, measured by this page's freeze;
- dense, escaped, numeric and nested 1 MiB documents plus small inputs, with
  medians, spread and a predeclared numerical target;
- every row naming the linked artifact's digest and the fast-path coverage
  actually taken.

The existing route's phase shares (value construction 92.7% dense) identify a lead
for *that* route; they are not a measurement of this entry, and the page says so
rather than borrowing them.

## Standing order

A ticket that needs a particular document to hold is a **missing general
invariant**: report it, keep the ticket open, and use the document as a test or a
counterexample. Concrete documents earn their keep by falsifying a general lemma,
not by substituting for one.
