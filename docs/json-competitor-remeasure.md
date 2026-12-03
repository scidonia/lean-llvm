# The competitor numbers on the current tree, and what actually moved them

**30 November 2026 · base `f01a4a0` · fresh worker `remeasure-01a21253` · corpus `890bda80…`.**
The headline table in `docs/json-cross-library-result.md` was measured before the producer gained the
fast-number scan, the empty-walk/padded-base bundle and the per-block emitter. This re-measures it on
the tree as committed, with each cause separated.

## Result (median of two six-round sessions; run1/run2 within 1.5%)

|population|ours/simdjson|ours/yyjson digest|recorded|
|---|---:|---:|---|
|**held-out six**|**0.910**|**0.895**|0.937 / 0.925|
|**four shapes**|**0.718**|**0.828**|0.879 / 1.015|

**The shapes loss to yyjson is now a win** (1.015 → 0.828). Held-out widens on both comparators.
Per document: `numeric-1m` flips to **0.673** against yyjson (was 1.084) and **0.578** against
simdjson; `dense-1m` flips against simdjson (1.043 → **0.907**) and narrows its yyjson loss
(1.479 → **1.279**); `escaped-1m` against simdjson 1.020 → **0.985**. Two document-level ties tip the
wrong way on yyjson: `escaped-32k` 1.031 → **1.060** and `geo-64k` 1.002 → **1.029**.

**Still losing**: `dense-1m` to yyjson at 1.279 (stated plainly), `unicode-32k` to simdjson at 1.105,
and the two documents above.

## Attribution, each measured

| candidate | finding |
|---|---|
| **corpus** | zero — same manifest hash and the same ten document hashes |
| **fold placement** | **not the cause**: every measured exe places `summaryOfTapeFast` at `0x415f0`/`0x407f0`, **mod 64 `0x30`** — the fast slot — at 2.16-2.24 µs |
| **emitter** | ≤1.5% and sign-inconsistent, measured **same-binary** (one exe, runtime switch): auto/pos8 = 0.998 held, 1.016 shapes, 1.005 all ten |
| **producer bundle** | **the movement**: against the recorded producer configuration, 0.985 held and **0.883 shapes**; `numeric-1m` 0.659, `dense-1m` 0.927, `geo` 0.965, `nested` 0.977 |

The fast-number scan alone is `numeric-1m` −34.7%, `nested` −6.6%, `geo` −5.0%, `config` −4.8%, at a
cost of 2.7% on `log` and ~1% elsewhere. The dense gain against simdjson is the empty-walk/padded-base
bundle, not the emitter.

## The instrument lesson, stated by the data

Absolute times are **not transportable**: both comparators are uniformly **1.19-1.22x** slower in the
recorded run, and **the same delivery exe ran ~16% faster in session B than session A** with steal 0
and a fixed clock. Session-level host drift of 15-20% swamps any absolute cross-build comparison.

- **same-binary ratios** (the delivery pair, the emitter switch) carry no link or host uncertainty;
- **cross-exe ratios** (ours vs a comparator) still carry a few percent of link/host uncertainty;
- only same-session ratios carry at all, and this page's numbers are same-session.

## Lean delivery is unchanged

Two sessions of the like-for-like pair: held-out **0.9576 / 0.9677** and shapes **0.9515 / 0.9382**,
bracketing the recorded 0.9646 / 0.9424; every per-document delta ≤1.5 points, session B reproducing
the recorded figures almost exactly. `escaped-1m` (1.038-1.050) and `escaped-32k` (0.996-1.010)
remain the two at-or-above-1 documents, exactly as recorded.

## Superseded

`docs/json-cross-library-result.md`'s table is **superseded** by this one for any claim about the
current tree. Its attribution sections remain valid for the tree they measured.

## The next re-measurement: corpus `remeasure-2026-12` frozen, measurement pending

**3 December 2026 · base `212ecb4` · corpus `remeasure-2026-12`.**

The section above is **history**: it measured the tree at `f01a4a0` over the committed flat corpus
(`890bda80…`). Its ratios stay those of that tree and that corpus; none of them is extended to the
population below, and this page adds no new ratio or speed claim.

The population for the next re-measurement is frozen. It is named `remeasure-2026-12` and generated
by `probes/bench/heldout/gen.py`. It reproduces neither historical set — not the six `heldout/`
documents and four one-MiB shapes of the first competitive gate, and not the flat corpus the numbers
above were taken over. It has its own document names, record vocabulary, sizes and seed.

| document | bytes | records |
|---|---:|---|
| `catalog-48k.json` | 49152 | product rows: identifiers, a price, a currency, stock, categories, a dimensions object |
| `settings-12k.json` | 12288 | service configuration: nested objects, booleans, route arrays, region fallbacks |
| `escapes-24k.json` | 24576 | strings with quote, backslash, control and `\uXXXX` escapes |
| `coords-48k.json` | 49152 | geographic points: three fixed-decimal numbers per object |
| `sessions-48k.json` | 49152 | session events: timestamp, identifiers, status, a duration |
| `locales-24k.json` | 24576 | raw UTF-8 multi-byte and astral strings, plus one escaped surrogate pair per record |

**6 documents, 208,896 bytes.** Each document is a JSON array of whole records at its nominal size,
padded with ASCII spaces inside the array. Every one is below the 1 MiB input bound, and the generator
checks each written file re-parses under `Limits.default` (128 levels, 1,048,576 tokens).

### Seed, invocation and determinism

The seed is `SEED_BASE = 0x4E3952454D454153` (ASCII `N9REMEAS`); document `i` in table order draws
from `(SEED_BASE + i * 0x9E3779B97F4A7C15) mod 2^64` through a splitmix64 stream implemented in the
generator. No wall clock, process randomness, environment, locale, file-system order or host fact
enters a document: decimals are spliced as fixed text from integer arithmetic (the generator never
formats a float), and the one escaped astral character is spliced from a placeholder to fixed
`\uXXXX` text. Five documents are ASCII; `locales-24k.json` is exact UTF-8.

```bash
nix develop -c bash probes/bench/heldout/run.sh                # generate twice, compare, verify, install
nix develop -c bash probes/bench/heldout/run.sh --out DIR      # a chosen DIR
nix develop -c bash probes/bench/heldout/run.sh --out DIR --replace
python3 probes/bench/heldout/gen.py --out DIR                  # one generation
python3 probes/bench/heldout/gen.py --verify DIR               # check an existing directory
```

`run.sh` installs at `$HELDOUT_OUT`, default `$HOME/.cache/lean-llvm/heldout/remeasure-2026-12`.
The generated bytes are not tracked: the tree tracks the generator with its frozen manifest table,
and `run.sh` refuses an output directory inside the checkout. An existing directory is verified and
left alone unless `--replace` is given; a generation that differs from the frozen table exits
non-zero instead of becoming a new baseline. The generator needs only Python 3 and its standard
library; `run.sh` needs bash and the coreutils the other bench scripts use.

### The manifest

The manifest is exactly this table, LF-terminated, tab-separated, with header `name`, `bytes`,
`sha256`:

```tsv
name	bytes	sha256
catalog-48k.json	49152	0dbd84323fcb76f57818e399e7d44afe8f84574bde2439bd73bf07aecd2f1a14
settings-12k.json	12288	501ffa778d737bc5fc17f5d9431782c05ec177d3539d74621cb118c0d589e36d
escapes-24k.json	24576	b101a803e68b9d43eeb54754e2c21b9582f466f57672dedc7bd9a2c3c657feb1
coords-48k.json	49152	15aea9f44418144ae7f3d6092b4fe89d17ccc6d972e68fe65851347c21de50aa
sessions-48k.json	49152	460a58a00cf80148399a7f86477b65f44234e404841507452211061bb0a79fc5
locales-24k.json	24576	56dcd0b1e05c0ce793eeeadc698fc0b0e7471c3232bdb82b00cdfa4af2bd7ca6
```

**Manifest sha256:** `7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`

The digest and every row are embedded in `gen.py` as `FROZEN` and `FROZEN_MANIFEST_SHA256`, so the
corpus is frozen by the tree and not by an untracked file.

### The regeneration check

`run.sh` generates twice into fresh scratch directories, compares every document and the manifest
byte for byte, checks the first generation against `FROZEN`, then copies it to the target and
verifies the installed copy. The verification lines from one run on this tree (the two `VERIFIED`
lines are the scratch generation and the installed copy; `gen.py`'s own manifest printout is
omitted):

```
SAME catalog-48k.json bytes=49152 sha256=0dbd84323fcb76f57818e399e7d44afe8f84574bde2439bd73bf07aecd2f1a14
SAME coords-48k.json bytes=49152 sha256=15aea9f44418144ae7f3d6092b4fe89d17ccc6d972e68fe65851347c21de50aa
SAME escapes-24k.json bytes=24576 sha256=b101a803e68b9d43eeb54754e2c21b9582f466f57672dedc7bd9a2c3c657feb1
SAME locales-24k.json bytes=24576 sha256=56dcd0b1e05c0ce793eeeadc698fc0b0e7471c3232bdb82b00cdfa4af2bd7ca6
SAME manifest.tsv bytes=547 sha256=7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd
SAME sessions-48k.json bytes=49152 sha256=460a58a00cf80148399a7f86477b65f44234e404841507452211061bb0a79fc5
SAME settings-12k.json bytes=12288 sha256=501ffa778d737bc5fc17f5d9431782c05ec177d3539d74621cb118c0d589e36d
VERIFIED corpus=remeasure-2026-12 docs=6 bytes=208896 manifest_sha256=7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd
VERIFIED corpus=remeasure-2026-12 docs=6 bytes=208896 manifest_sha256=7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd
MATERIALIZED /home/gavin/.cache/lean-llvm/heldout/remeasure-2026-12
```

Regeneration was byte-identical between the two scratch runs, between separate `gen.py` invocations,
and between a run before the frozen table was embedded and one after. A third generation under a
different `PYTHONHASHSEED` and a different locale compared identical with `diff -r`, and a run under
a stripped environment with a different interpreter produced the same bytes. One changed byte, an
extra document or a changed manifest fails `--verify` and names the file.

## What remains

The measurement half is not done and cannot start from this tree: the repaired native binary is not
built yet, so there is no row to record and no ratio to compute for `remeasure-2026-12`. When a build
exists, verify the corpus with `gen.py --verify DIR` before timing, run both arms on one host class
under the protocol in `docs/json-competitive-gate.md`, and record the rows here. Until then this
section keeps sizes and hashes only, and the historical values above are not re-used.
