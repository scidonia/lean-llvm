# The corpus, at last in the tree

**30 November 2026 · base `030fa47` · manifest sha256 `890bda80…`.**
Every ratio in this record was measured on a corpus that existed only on workers, which made the
numbers readable but not re-runnable. This page records the corpus now committed beside its
generator, and the contract every actor is measured against.

## What is in the tree

`probes/bench/flat/corpus/`: `gen.py` (pure stdlib, seeded splitmix64), `manifest.tsv`
(`name, bytes, sha256, tags, digest`), the ten documents, and `refusals/` with
`refusals.tsv` (`name, expected, class`).

| document | tags | digest |
|---|---:|---|
| api-64k | 10,038 | `08fe4ed9bbb1064b` |
| config-16k | 2,947 | `cfa600577225eb38` |
| escaped-32k | 1,778 | `f9bafe6111cf33b9` |
| geo-64k | 13,774 | `035b04ecef35d073` |
| log-64k | 6,962 | `f558b3db53b9453f` |
| unicode-32k | 3,714 | `be283a4c98d045c5` |
| dense-1m | 260,842 | `3ab8c970bf5cd9ef` |
| escaped-1m | 55,986 | `944d75e0aa13f349` |
| nested-1m | 1,040,387 | `97f174703cc30d32` |
| numeric-1m | 117,006 | `2d8475a9f50a1fc9` |

`nested-1m` reproduces the previously used corpus's count and digest exactly, which places this
corpus in the same measurement family rather than in a new one.

## The contract: the fold's own tag table

The measured arm is the shipped fold, so its bytes define the digest:

`tagObjOpen=0x7B` `{`, `tagObjClose=0x7D` `}`, `tagArrOpen=0x5B` `[`, `tagArrClose=0x5D` `]`,
`tagKey=0x6B` `k`, `tagString=0x22` `"`, `tagNumber=0x23` `#`, `tagTrue=0x74` `t`,
`tagFalse=0x66` `f`, `tagNull=0x6E` `n`; pre-order, keys counted; FNV-1a 64 seed
`0xcbf29ce484222325`, prime `1099511628211`.

An earlier draft of the cross-library contract invented a 1..11 tag table. It was wrong on both
names and values, and three lanes were corrected before any measurement: **a specification is a
measurement too, and it has to come from the arm whose number is quoted.**

## Determinism

Verified on three hosts (Python 3.13 and 3.14): two runs byte-identical, same manifest hash, and
the manifest's tag counts and digests computed by an independent Python traversal that shares no
code path with generation or with any C arm.

## Refusals, which a valid corpus cannot test

Overlong `C0 AF` and `E0 80 80`; CESU-8 two- and three-byte surrogates; truncated two- and
four-byte leads at EOF; `F5` and `FF`; raw `U+FDD0`/`U+FFFF` and escaped `\uFDD0`/`\uFFFF`; lone
`\uD800`/`\uDC00`; a valid surrogate pair `\uD83D\uDE00` **expected accept** as the control; and
a BOM row whose expectation is `record`, not a verdict we have not measured.

## What this changes, and what it does not

The endpoint ratios in `docs/json-endpoint-parity.md` were measured on the older corpus and are
**not** re-based here. The cross-library run on this corpus re-measures all three actors together,
so its numbers are internally consistent; a comparison against 0.920 must state that the corpus
differs (one document reproduces exactly, the others are regenerated to the same shapes).
