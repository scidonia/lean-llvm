# The public entry's baseline

**29 November 2026 · source `2e9bb0c` · implementation scalar**

Milestone A of the generic JSON programme: `parseBytes` is exposed at the public
entry, its soundness and completeness are restated there from the theorems that
already prove them, and a same-output baseline is recorded through that entry.
No native kernel is involved and this page makes no speed claim; it fixes the
scalar reference a faster substitution must match.

## The entry

`LeanLLVM/JSON/Parse.lean` defines

```lean
parseBytes (l : Limits) (bs : Bytes) : ParseResult
```

with the released configuration `Limits.default` (1 MiB input, 128 levels, 1 Mi
tokens). `LeanLLVM/JSON/Public.lean` restates the two existing theorems at that
entry and reads them at the release configuration; it proves nothing new.

```lean
theorem parseBytes_sound (l : Limits) (bs : Bytes) :
    (∀ t : Tape, parseBytes l bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytes l bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v)

theorem parseBytes_complete (l : Limits) (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ l.maxInput)
    (hdepth : v.depth ≤ l.maxDepth)
    (htokens : v.tokenCount ≤ l.maxTokens) :
    ∃ t : Tape, parseBytes l bs = .ok t ∧ t.input = bs ∧ decodeTape t = some v
```

and the release configuration:

```lean
theorem parseBytes_default_sound (bs : Bytes) :
    (∀ t : Tape, parseBytes Limits.default bs = .ok t →
      t.input = bs ∧ ∃ v : Value, ValidDocument bs v ∧ decodeTape t = some v) ∧
    (∀ r : Reject, parseBytes Limits.default bs = .error (.invalid r) →
      ¬ ∃ v : Value, ValidDocument bs v)

theorem parseBytes_default_complete (bs : Bytes) (v : Value)
    (hvalid : ValidDocument bs v)
    (hinput : bs.length ≤ Limits.default.maxInput)
    (hdepth : v.depth ≤ Limits.default.maxDepth)
    (htokens : v.tokenCount ≤ Limits.default.maxTokens) :
    ∃ t : Tape, parseBytes Limits.default bs = .ok t ∧ t.input = bs ∧
      decodeTape t = some v
```

The quantifiers are `∀ bs` (and `∀ v` for completeness). The premise list is
exactly: `ValidDocument bs v`, `bs.length ≤ maxInput`, `v.depth ≤ maxDepth`,
`v.tokenCount ≤ maxTokens`. No premise mentions a parse, a successful run, the
parser, or a particular document. The caller ABI (ledger row L1) is not a
hypothesis of these Lean statements; it is stated beside the proof and belongs to
the release claim, as do L2 and L3.

`probes/bench/PublicCheck.lean` prints the four signatures and the axiom
footprint:

```
parseBytes_default_sound : ∀ (bs : Bytes), …
parseBytes_default_complete : ∀ (bs : Bytes) (v : Value), …
'parseBytes_default_sound' depends on axioms: [propext, Quot.sound]
'parseBytes_default_complete' depends on axioms: [propext, Quot.sound]
```

## Build

From the repository root, in the dev shell:

```
nix develop -c env CC=leanc lake build leanllvm-json-public-bench
# exit 0
```

and the JSON subtree's root module, which now imports `Public`:

```
nix develop -c env CC=leanc lake build LeanLLVM.JSON
# exit 0
```

The image sets `CC=gcc`; Lake's link then places `libLeanExport.a` after the
closed `-lLean` group and the link fails on the Lean runtime symbols. Naming the
toolchain's `leanc` as the C compiler fixes the order. This is a property of the
build image, not of the sources.

Artifact measured below:

```
sha256  30519c68193f4176878a3c8f4922c0fbc966e602e3774e9be2803f2679ec9eab
bytes   3504296
target  .lake/build/bin/leanllvm-json-public-bench
```

Machine: 8 vCPU x86_64, NixOS, glibc 2.44, Lean 4.35.0 and Lake 5.0.0 from the
flake's `leanPackages`; `-O3`, no `native_decide`, no extra heartbeats.

## Benchmark

`probes/bench/PublicBench.lean` generates its own corpora and times one call,
`parseBytes Limits.default bs`, once per repetition after one warmup. The token
spine is forced inside the timed region:

```
t0 ← monoNanosNow; let r := parseBytes Limits.default bs;
let n := (tokens r).length; t1 ← monoNanosNow
```

so a thunked or discarded parse cannot appear as a fast row; the accumulated
token counts are printed as `total_tokens`. `doc_fnv` is FNV-1a over the parsed
bytes; `out_fnv` is FNV-1a over the result's token spans and kinds. Two artifacts
must agree on both before their times are comparable.

Corpora, all generated from the same source (no I/O in the timed region):
dense objects, escaped strings, long numeric lexemes and 64-deep arrays, each an
array padded with spaces to exactly 1 MiB, plus four small literals and a 1 KiB
dense document. The 1 MiB rows are exactly `maxInput`; the nested row's parse is
1,048,451 tokens, inside `maxTokens` but close to it.

```
nix develop -c bash probes/bench/public-bench.sh \
  .lake/build/bin/leanllvm-json-public-bench --reps 9
# exit 0
```

Every row below carries the same `artifact_sha256`. Times in nanoseconds.

| scenario | bytes | tokens | median | p25 | p75 | min | max | spread | ns/byte | doc_fnv | out_fnv |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| small-number | 1 | 1 | 200 | 180 | 250 | 160 | 801 | 641 | 200.00 | af63ad4c86019caf | b0f94c80eaf3f888 |
| small-array | 7 | 7 | 691 | 651 | 741 | 581 | 1112 | 531 | 98.71 | 28bbee4398699f19 | 038ced0c57fb068e |
| small-object | 10 | 5 | 581 | 561 | 641 | 501 | 1011 | 510 | 58.10 | 8d99fa166bb60e56 | 99534315df90d021 |
| small-string | 8 | 1 | 280 | 271 | 320 | 251 | 340 | 89 | 35.00 | 7a6b1030c6a65f66 | 76acafa32dc8027d |
| small-1k-dense | 1024 | 477 | 40471 | 40311 | 40701 | 40110 | 49234 | 9124 | 39.52 | 4989b9b7a0a6ba21 | 0ad9b76ca893a37b |
| dense-1m | 1048576 | 489329 | 342493372 | 337384659 | 347256985 | 250198759 | 355659095 | 105460336 | 326.63 | bcd5ab5502d0dfe1 | beb444efce00e5c7 |
| escaped-1m | 1048576 | 110377 | 54192542 | 40560032 | 58292778 | 30422699 | 96590980 | 66168281 | 51.68 | 053cccdd65b066a1 | b96e2ca8343f025b |
| numeric-1m | 1048576 | 74899 | 45189253 | 41087055 | 47246106 | 38038800 | 51129926 | 13091126 | 43.10 | 2d32298fcae7fa5a | f07ada5db228d12d |
| nested-1m | 1048576 | 1048451 | 708309585 | 700047425 | 718959149 | 502420067 | 725768738 | 223348671 | 675.50 | dfeecf68eaa5ec45 | 4b73c1d7626fd228 |

Full repetition lists are in the driver's output; the spread column is
`max - min`. The first timed repetition of the two heaviest rows is the low
outlier (250 ms of 342 ms dense, 502 ms of 708 ms nested): a warmup parse does
not warm the allocator for the full token spine, so medians — not minima — are
the comparable figure. The escaped row's wider spread reflects GC/allocator
behaviour over its long string tokens, not a different parse.

All rows returned `ok=1`. These are baseline measurements of the scalar entry;
they are not a comparison against the event route, and the event route's phase
shares are not evidence about this entry.
