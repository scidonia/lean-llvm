# The competitive gate, recorded before any timing

**29 November 2026 · `origin/main` `e068d78`.** From the runner handoff; recorded here first
because the handoff requires the priority set and threshold to be fixed before collection.

## The endpoint

Both arms start from the same immutable Lean `ByteArray`, validate one whole document, and
return one **structural summary**: in document order, a tag for object/array open and close,
object key, string value, number, true, false and null; separators ignored; every tag folded
into one ordered 64-bit checksum, returned with the event count. One Lean call per document
into each adapter. This is a consumer an indexer can use and that runs over either
representation; it is **not** a decoded-value endpoint.

Separate rows, never merged into the headline: **parse-only** (ending when the validated
representation is ready), **rejection** on fixed malformed cases, and **small-document
latency**.

## The priority set

- **primary**: the six `heldout/` documents of `experiments/python-loads/corpus`, each
  weighted equally;
- **stress**: the four 1 MiB shapes — `dense-1m`, `escaped-1m`, `numeric-1m`, `nested-1m`;
- small documents and rejections reported separately.

Pinned before timing: corpus manifest `768dd008…69ae`, `Limits.default`, the fixed generator
seeds, and both arms' builds.

## The gate

- statistic: the median of paired A/B time ratios per document, then the geometric mean over
  the six held-out documents; **a ratio below 1 favours the candidate**;
- **fund the long proof only if the held-out geomean is ≤ 1.10 and every priority workload is
  ≤ 1.25**;
- report round-to-round spread; if the result straddles a threshold, or two independent runs
  disagree on the verdict, return **inconclusive**;
- different host classes are reported separately, and no ratio is built from one arm on one
  machine and the other on another;
- a fast refusal is not a parse-time win; a row is never dropped to improve the aggregate.

Any change to diagnostics, ABI or layout after a pass requires the gate to be re-run against
the changed body.

## What this gate is not

A pass supports **competitive performance for this Lean-facing structural consumer**. It does
not support "fastest", and it does not close the certification gate — whole-result equality,
including the rejection reason and offset, remains owed.
