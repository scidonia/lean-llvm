# The comparator on the same task: simdjson, parse + digest

**30 November 2026 · base `030fa47` · corpus manifest `890bda80…` · host EPYC 9B45, 8 vCPU.**
A comparison in which one side computes a checksum and the other does not is a comparison of
different work. This arm gives simdjson the same task: parse, then fold the repo's ASCII tag
sequence into FNV-1a 64, keys counted, pre-order.

## Gate: 10/10 against the corpus oracle

`api-64k` 10,038 / `08fe4ed9bbb1064b`; `config-16k` 2,947 / `cfa600577225eb38`; `escaped-32k`
1,778 / `f9bafe6111cf33b9`; `geo-64k` 13,774 / `035b04ecef35d073`; `log-64k` 6,962 /
`f558b3db53b9453f`; `unicode-32k` 3,714 / `be283a4c98d045c5`; `dense-1m` 260,842 /
`3ab8c970bf5cd9ef`; `escaped-1m` 55,986 / `944d75e0aa13f349`; `nested-1m` 1,040,387 /
`97f174703cc30d32`; `numeric-1m` 117,006 / `2d8475a9f50a1fc9`.

All ten agree with `probes/bench/flat/corpus/manifest.tsv`, which is computed by an independent
Python traversal. The adapter's digest-walk already existed at `030fa47` — the rebuilt objects hash
identically to the prior gate build (`ll_simdjson_summary.o f5feda34…`, `libll_simdjson_lean.a
88e89139…`) — so this arm is the same bytes that produced the earlier numbers.

## Kernel

    simdjson icelake  Intel/AMD AVX512  required_instruction_sets=0x1e374

Recorded because simdjson dispatches at runtime and the earlier sessions found the baseline moving
~40% between hosts.

## Rows (absolute, ns, medians of 21; parse-only -> parse+digest)

| document | parse-only | parse+digest | delta |
|---|---:|---:|---:|
| api-64k | 33,720 | 62,041 | +84% |
| config-16k | 9,144 | 16,964 | +86% |
| escaped-32k | 13,850 | 17,335 | +25% |
| geo-64k | 72,836 | 103,242 | +42% |
| log-64k | 25,017 | 37,375 | +49% |
| unicode-32k | 12,779 | 19,268 | +51% |
| dense-1m | 807,614 | 1,462,245 | +81% |
| escaped-1m | 843,457 | 950,935 | +13% |
| nested-1m | 1,389,117 | 4,478,148 | +222% |
| numeric-1m | 1,976,830 | 2,264,070 | +15% |

The walk and the fold are one fused loop, so the delta is DOM traversal (element fetch, string
handling), not checksum arithmetic — the only separable work is one multiply.

## Refusals: where the actors differ, and it is a policy

| class | simdjson | ours |
|---|---|---|
| 8 bad-UTF-8, 2 lone surrogates | refuse | refuse |
| valid surrogate pair `\uD83D\uDE00` | accept (`0xdc9f161a210ddacf`) | accept |
| **4 noncharacters, raw and escaped** | **accept** | **refuse** (`Policy.noncharacter`) |
| BOM | refuse (adapter policy) | refuse (recorded) |

**Our arm is stricter.** simdjson accepts `U+FDD0`/`U+FFFF`; the shipped fold refuses them. That is
a product policy, not a defect, and it means part of the gap in our arm's favour is work the
comparator does not do. None of the ten measured documents contains a noncharacter.

## Where an honest reader could disagree about equivalence

1. the adapter **memcpys each document into a retained padded buffer inside the timed call**; arm A
   folds the caller's bytes;
2. the adapter **retains its parser and buffer** across calls; arm A builds a fresh packed tape;
3. the DOM walk **fetches every string and key** (lengths only) where our fold emits a tag;
4. noncharacter acceptance differs, as above;
5. numbers outside binary64 (e.g. `1e400`) are refused by simdjson's DOM conversion and accepted by
   our token parser; not in the corpus.

## Status

Absolute comparator times only: this session had no arm-A binary, and the prior A numbers are on
the older corpus. The combined run pairs the three actors in one session on this corpus.
