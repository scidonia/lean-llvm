# Input admission for the public JSON entry

**Base `9354f85`.** `ValidDocument` is a premise of the completeness theorem.
Nothing in the deployed path establishes it for caller bytes. This page states
the gap precisely, prices the three ways to close it, and recommends one.

## 1. The premise, and what is already decided

`ValidDocument bs v` is `RfcText bs v ∧ Policy v` (`LeanLLVM/JSON/Spec.lean:486`):
a derivation of the RFC 8259 grammar (`RfcText`, `Spec.lean:471`) plus the
character restriction (`Policy`, `Spec.lean:482`). It is a `Prop` over an
inductive relation; no decidability instance for `TextAt` or `RfcText` is
declared, and the only executable route to the predicate in the tree is the
parser.

The two public theorems differ in exactly this premise:

- `parseBytes_sound` (`LeanLLVM/JSON/Public.lean:28`) has **no** premise. An
  accepted tape is over the caller's bytes and decodes to a `ValidDocument`;
  an `.invalid` refusal is a proof that no value satisfies it.
- `parseBytes_complete` (`Public.lean:39`) takes `ValidDocument bs v` and the
  three limit facts, and returns a tape decoding to that `v`.

So the entry already answers "is there a valid reading of these bytes, inside the
limits?" — `.ok` yields a witness by soundness, `.invalid` yields a refutation by
soundness, and a `ValidDocument` inside the limits is accepted by completeness.
`parseRef_not_invalid_on_valid` (`Correct.lean:4176`) records the separation from
the other side. What no theorem says is that a **particular** `v` the caller has
in mind is the reading, unless the caller supplies `ValidDocument`. That is the
admission gap: it is a caller-side witness for the completeness direction, not a
missing check in the parser.

Two boundary facts matter for the options below.

- Limit outcomes (`.inputTooLong`, `.depthExceeded`, `.outOfCapacity`) carry no
  validity verdict (`contract.md` §1), so a caller cannot turn one into an
  admission decision.
- `v.depth` and `v.tokenCount` are properties of the value, not the bytes. The
  accepted side of an exact "accepts iff valid" statement needs two facts the
  tree does not expose: that acceptance bounds the decoded value's depth by the
  configured depth, and that the decoded value's token count is the tape's token
  count. The parser's own proof computes the second (`Correct.lean:2838`), and
  the first is the parser's depth budget, which the completeness predicates
  thread as a premise but do not state as a result. Neither is a public theorem.

## 2. What the native route checks today

The optional native route has a decision procedure, `admission`
(`LeanLLVM/JsonKernelDomain.lean:482`). It refuses: the empty document, input
over `kernelMaxInput` (1 MiB), nesting deeper than `kernelMaxDepth` (128), and a
document whose quote bodies the reference scanner refuses under `Policy`.

`admission_ok` (`LeanLLVM/JsonKernelCertificate.lean:1527`) and
`admission_documentDomain` (`:1567`) prove those clauses; `documentDecision`
(`LeanLLVM/JsonCallRoute.lean:405`) turns them into `admitted` / `refused` /
`fallback`, and `admitted_documentDomain` (`:494`) transports the certificate to
the route. The non-admitted document is answered by `parseBytes` exactly once
(`JsonCallRoute.lean:383-393`).

This is **not** a `ValidDocument` validator. `admission` proves only necessary
conditions of the pipeline's domain; a document it admits may still be invalid
JSON, and the pipeline's record, not `admission`, is what answers it. The native entry does
not escape the premise either: `parseBytesNative_complete` has the same
`ValidDocument` hypothesis (`PublicNative.lean:54`). Its role is to keep
documents outside the pipeline's ABI (no depth limit, no policy slot) away from
it, with the scalar parser as the totality mechanism.

## 3. The options, priced

### (a) The caller's obligation, stated as such

**What it takes.** No code. One paragraph in the entry documentation and one
sentence in the frozen contract: a caller that wants `parseBytes_complete`'s
guarantee supplies `ValidDocument`; a caller that cannot supplies nothing and
retains `parseBytes_sound`'s unconditional result — an accepted tape with its
witness, a syntax refusal with its refutation, or a limit outcome that proves
nothing either way. The premise is already listed as
exactly this in `docs/lean-llvm-public-contract.md` ("What the caller may
assume") and `docs/json-public-baseline.md`.

**What it breaks.** Nothing, and no theorem changes. The cost is a claim the
project cannot make: "the entry tells a caller whether bytes it has never parsed
are valid JSON **and** returns the value it expected" is only true after the
call, because the witness is the result.

**Documents changed.** `docs/lean-llvm-public-contract.md` (the caller-assumption
paragraph and the premises sentence), `docs/json-public-baseline.md` (the
premise paragraph), `docs/contract.md` §1 (a caller-obligation sentence beside
the limits paragraph).

**Price.** Documentation only; one contract revision.

### (b) A validator with an "accepts iff valid" theorem

**(b1) Thin: name the parser as the validator.** The validator is the boolean
`(parseBytes l bs).isOk`; the theorem is that it holds exactly when a valid
reading exists inside the limits. State

```lean
(∃ t, parseBytes l bs = .ok t) ↔
  bs.length ≤ l.maxInput ∧
    ∃ v, ValidDocument bs v ∧ v.depth ≤ l.maxDepth ∧ v.tokenCount ≤ l.maxTokens
```

The right-to-left direction is `parseBytes_complete`; the left-to-right direction
is `parseBytes_sound` plus the two accepted-side facts of §1. The token-count
fact is already a conjunct of the completeness predicate (`ValueComplete`,
`Correct.lean:2838`); the depth fact is an invariant over the same mutual
recursion — a successful value's depth is within the budget it was parsed at —
which the completeness predicates thread as a premise but do not conclude.
This is a real lemma family, not a one-liner, but it is a proof over the
existing recursion — no second grammar, no second
decoder, no change to `parseBytes`.

**What it breaks.** Nothing. It makes the implicit decision explicit and gives
the axiom footprint of the admission statement. It does **not** make admission
cheaper: the decision is still a parse.

**Documents changed.** `LeanLLVM/JSON/Public.lean` (or a small companion module)
gains the theorem and its `#print axioms` pin; `docs/contract.md` §3 gains a row;
`docs/json-public-baseline.md` lists it.

**Price.** One induction over the parser's existing recursion plus a projection,
a pin, and the same documentation change as (a). Moderate proof work, no
implementation work.

**(b2) Thick: an independent validator.** A second strict-grammar pass over the
bytes, proved against `TextAt`/`Policy`, with UTF-8 and number lexeme rules of
its own. This duplicates the parser's grammar, its UTF-8 stage and its policy
stage, and requires a refinement theorem tying the pass to `RfcText` — the same
proof obligation as `parseBytes_complete`, paid twice. It cannot be cheaper than
the parse it precedes, so it buys nothing on the hot path that `admission`
(a cheap necessary check with fallback) does not already buy.

**What it breaks.** Adds a second implementation to keep in agreement; a
disagreement between validator and parser is a new failure class that needs its
own theorem. It also contradicts the repository's declared route for widening
the native domain: remove a clause from `admission` and drop its certificate
(`JsonKernelDomain.lean:34-38`), not add a parallel grammar.

**Documents changed.** All of (b1), plus `docs/capabilities.md`,
`docs/json-surface.md`, and a new proof module for the validator.

**Price.** Parser-scale: a grammar implementation, a UTF-8/policy implementation,
and a refinement proof of the same size as the completeness proof. High;
rejected unless a use case needs validation *without* producing a tape.

### (c) Check inside the entry

Two readings, and they differ in cost.

**Reuse the parse.** If the entry calls `parseBytes` and hands its tape to the
native path, the check *is* the parse: no new guarantee, and the entry is
unchanged except in name. This is what the route's fallback already does.

**A pre-pass before the entry's work.** A validity check that runs before the
parse or before the native call. It cannot change observable outcomes without a
theorem: `parseBytesNative_eq` (`PublicNative.lean:33`) already makes the native
entry's result equal to the scalar entry's on every input, so an extra check that
falls back is observationally invisible and a check that refuses without a proof
would change the error contract. Its only effect is cost: one extra full
validation of every document, or of every out-of-domain document.

On the baseline instrument (`docs/json-public-baseline.md`), one scalar parse of
a 1 MiB document costs, at the median: 342.5 ms dense, 54.2 ms escaped, 45.2 ms
numeric, 708.3 ms nested. An in-entry pre-pass is at least that. The paired
transcript's all-whitespace row (`spaces-1m`) records a 67% lower median for the
selected skip (`probes/bench/public-native-paired-transcript.txt`); a pre-pass
would pay a full parse on every shape, dwarfing that gain and adding nothing on
the 1 MiB dense, escaped and numeric rows, where the skip never fires
(`kernel_blocks=0` in the same record). It also adds a failure mode the equality
theorem does not cover: a checker that disagrees with the parser.

**Documents changed.** `docs/contract.md` §1 and §5 (a check that changes the
entry's work or error surface is an API change), `docs/lean-llvm-public-contract.md`
(the entry and the benchmark target), `docs/json-public-baseline.md` (its
baseline is no longer the entry), `docs/json-public-profile.md` (re-measurement),
`docs/capabilities.md`.

**Price.** One extra parse per call (45–708 ms per 1 MiB row on the baseline
instrument), plus a proof or an accepted change to the error semantics; no new
guarantee beyond (b1). Strictly dominated by (a)+(b1) for correctness and by
`admission` for the native domain.

## 4. Recommendation

**Adopt (a), and take (b1) if the project wants the admission decision stated as
a theorem.** The reason is structural: the entry is already a decision procedure
for "there exists a valid reading inside the limits", and its `.invalid` branch
already carries the proof a caller would want from a validator. The missing
piece is the caller's own reading, which no check inside the entry can invent —
the entry returns a value, it cannot know which value the caller meant. Stating
that as the caller's obligation is the honest boundary and costs no code.
(b1) turns the boundary into a theorem and is moderate proof work over the
existing recursion; it is worth budgeting when the contract's admission sentence
is next revised. (b2) duplicates the parser for a verdict it already computes.
(c) pays for a second parse and adds no guarantee; it would also work against
the closing condition, which needs the replacement's contribution to be
measurable.

**This is a decision only the project can take**, because the public contract is
frozen (`docs/lean-llvm-public-contract.md` says so in its first paragraph, and
`docs/contract.md` opens with "changing it is a decision, not an edit"): changing
the caller-assumption paragraph or §1's error wording is a contract revision,
not an edit. The recommendation changes no theorem and no implementation; the
price of waiting is that the caller's obligation stays implicit, and
`parseBytes_complete` can be read as a guarantee about bytes the caller has not
classified. If the project prefers an executable
admission for arbitrary bytes on the native path, the declared mechanism is to
widen `admission` one clause at a time, each with its certificate and its
fallback, not to add a second grammar.

## 5. Price table

| Option | Code | Proof | Docs | Buys | Risk |
|---|---|---|---|---|---|
| (a) caller obligation | none | none | public contract, baseline, §1 | honest boundary; soundness still unconditional | completeness unusable without a caller-side witness |
| (b1) thin validator | none | accepted-side limit lemma + assembly | §3, baseline, Public | admission stated as an iff, with a pinned footprint | proof cost only; still a parse |
| (b2) independent validator | second parser | grammar + UTF-8 + policy refinement | all of (b1) + capabilities, surface | validation without a tape | divergence between two grammars; parser-scale cost |
| (c) in-entry check | pre-pass | equality already exists; new check needs one | §1, §5, public contract, baseline, profile | none beyond (b1) | +45–708 ms per 1 MiB row; new failure mode; swamps the skip's gain on whitespace-heavy rows and is pure cost elsewhere |
