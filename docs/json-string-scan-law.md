# The string-body scan: the law a replacement must satisfy, and what the existing window model does not

**29 November 2026 · `LeanLLVM/JSON/StringBodyStop.lean`, `LeanLLVM/JSON/ParseRevStringStop.lean`.**

The profile assigns `scanCharsEnd` 38.8% of the escaped workload and 6.7% of the suite —
the largest share any single operation has after the byte-level defects. This states what
a replacement must mean, proves the law against the reference scanner, and records that
the window model already in the tree **cannot** inhabit it.

## The law

```lean
def scanCharsEndStop (bs : Bytes) (i off : Nat) : Except ScanError Nat :=
  match scanCharsEnd bs i off with
  | .error e => .error e
  | .ok p => .ok p.2.val

def StringBodyStopLaw (f : Bytes → Nat → Except ScanError Nat) : Prop :=
  ∀ (bs : Bytes) (i : Nat), f bs i = scanCharsEndStop bs i 0
```

A candidate returns **exactly** the reference stop, or **exactly** the reference
`ScanError` — same constructor, same body-relative offset — and no code-point list. The
`Except ScanError Nat` shape is what makes the refusal direction part of the law rather
than a caveat.

Proved against the reference scanner: the law itself, `error_corresponds` and
`ok_corresponds` (a caller consumes either without unfolding), and `bound` (`j ≤ stop`,
so the stop is a buffer position and no suffix is copied). Axioms: `[propext]` for the
scan-side statements and `[propext, Quot.sound]` where the bound is used.

## What the existing window model cannot do

`ScanBody`'s `BodyStop` is `ended | control | badUtf8`, and `bodyStep` tracks only
`Utf8Need` and `oddRun`. **Four of the six error constructors are unreachable**, and
refusal offsets are absolute carrier indices rather than body-relative. Counterexamples,
each `rfl`-checked:

| input | reference | window model |
|---|---|---|
| `\x` | `.error (.badEscape 0)` | `.ok 4` |
| `\uFFFF` | `.error (.noncharacter 0)` | `.ok 8` |
| raw `0x01` | `.error (.controlCharacter 0)` | `.error (.control, 1)` |
| raw `0x80` | `.error (.badUTF8 0)` | `.error (.badUtf8, 1)` |

So `StringBodyStopLaw scanStringBlocks` is **false**, and the accepting direction
(`scanStringBlocks_ok_of_scanCharsEnd`) is only half a law. A windowed or SIMD body
scanner needs a **policy layer above `bodyStep`** — hex digits, surrogate pairing,
noncharacters, and offset normalisation — plus the `.refuse` boundary case at block
edges. That is a specification obligation the kernel cannot discover by benchmarking; it
is cheaper to state it here than to find it in C.

## Lifting

The leaf is done: `parseKeyRevWith_eq` proves the descent's key step with any lawful
scanner equals the reference step, and `parseKeyRevWith` builds the consumed-span proof
from `hlaw.bound` rather than re-scanning.

`ParseBytesRevLift` is **stated, not proved**:

```lean
def ParseBytesRevLift : Prop :=
  ∀ (f) (h : StringBodyStopLaw f) (l : Limits) (bs : Bytes),
    parseBytesRevWith f h l bs = parseBytesRev l bs
```

The remaining obligation is the descent's mutual induction against `parseValueRev` and
its two tails — one case per grammar arm, with `parseKeyRevWith_eq` rewriting the single
changed call. There is no mathematical content left in the descent step, which is why the
law was worth stating first: a candidate that satisfies it inherits the lift.

## What this law is not

It is **stop-and-refusal only, with no code points**, so it does not discharge the
stage-2 walk's `hcode` (`bodyCodePoints K.bs span = some cs`), which asks for the
code-point list; the walk's supply travels through `stringAt_bodyCodePoints` and
`stage2NoEventWalkRecordsSupply_of_parse`. The law's consumer is the reverse descent's
string leaf (`parseKeyRevWith`, `ParseRevStringStop.lean`). An earlier reading had it
connected to `hcode`; it is orthogonal to the walk.

## Consequences for a native candidate

1. **The law is the acceptance criterion**, not a summary of it. A C scanner that returns
   a stop but a different refusal class fails it, and would fail the contract.
2. **A SIMD classifier alone is not a lawful scanner**: it must classify the policy
   layer too, including escapes crossing a block boundary and offsets relative to the
   body.
3. **The first-timing threshold (≥5% of the corrected entry) remains separate** from
   this law: satisfying the law is necessary, and the speed claim still has to be
   measured against the corrected scalar baseline.
