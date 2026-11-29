# The number scanner: the operation, its law, and the shape a proof can take

**Measured at `2ef9296`-plus-this-change; the row it is meant to move is `numeric`.**

## The operation

`LeanLLVM/JSON/NumScan.lean` defines `numScan bs i`: `numRunStop` walks the maximal
constituent run without materialising it, `numLexN` replays the reference's own
candidate-run validator over the span `[i, stop)`, and the result is the endpoint or
`none`. No lexeme is built, no `Value` is involved, and no numeric conversion exists —
the tape needs a span, and arbitrary-length lexemes must survive.

```lean
theorem numScan_eq (bs : Bytes) (i : Nat) :
    numScan bs i =
      if numLexB (numRunFrom bs i) then some (i + (numRunFrom bs i).length) else none
```

The law **inherits the grammar from the reference validator** rather than restating
number syntax, so end-of-input, leading zeros, incomplete exponents, signs and illegal
suffixes arrive with the existing semantics instead of a second specification that can
drift. `numScan_bound` keeps the endpoint inside the input, and the two parse-level
theorems say a successful scan is exactly `parseNumber`'s `.done` with the same token
and endpoint, and a failed one exactly its `.fail (.invalid (.badNumber i))`.

## The lift

`parseNumberRev` matches `numScan`, and `parseNumber_rev` is re-proved **from the
operation's two parse-level theorems**. That is deliberate: the 31-case grammar
induction (`parse_rev_agree`) is not reopened, and `parseBytesRev_eq` is unchanged.

Error precedence is a theorem, not an observation: on failure the reason is
`.badNumber i` on both sides.

## The obstruction a second formulation hit

An independent attempt specified the same operation over a *selected* variant and tried
to transport with

```lean
rw [parseNumberRevFast.eq_def, parseNumberRev.eq_def, numScanSelected_law]
```

which fails with *motive is not type correct*: the law rewrites
`numScanSelected.run bs i` underneath `parseNumberRevFast`'s own dependent
`match h : numScanSelected.run bs i with …`, where the branch bodies use `h`. Rewriting
a scan — or a law about a scan — under a `match h :` binder is refused. The same
refusal stops `split <;> simp_all` on a dependent `Option` match.

The shape that works is to **`split` first**, then use the law on the branch hypothesis
the split generates:

```lean
rw [parseNumberRevFast.eq_def, parseNumberRev.eq_def]
split
· rename_i j hrun              -- hrun : numScanSelected.run bs i = some j
  have hsome : numScanRef bs i = some j := (numScanSelected_law bs i).symm.trans hrun
· rename_i hrun                -- hrun : numScanSelected.run bs i = none
  have hnone : numScanRef bs i = none := (numScanSelected_law bs i).symm.trans hrun
```

The adopted lift sidesteps the binder entirely by re-proving `parseNumber_rev` from
the parse-level theorems, which are already about `parseNumber`. Both shapes are
legitimate; the second is cheaper, and the first is the repair when a dependent match
is unavoidable.

## What has not been established

The numeric row has **not** been timed against the shipped entry on one host yet. Until
it is, the operation is proved and the performance claim is open — and the budget for
that row must be predeclared before the run, as the guidance requires.
