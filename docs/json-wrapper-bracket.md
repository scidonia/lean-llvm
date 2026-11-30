# The endpoint's remaining term is the wrapper, not the buffer

**30 November 2026 · base `01bfb96` · host `walk-fusion-01a21253`, EPYC 9B45.**
Follow-up to `docs/json-endpoint-composition.md`, which read the adapter at 35-40% on three
documents and proposed an ownership variant. Bracketing that term in the endpoint itself
contradicts the composition, and the correction matters more than the number.

## The flat endpoint, same-session baseline, shipped fast fold

| document | A ns | parse-only | fold | B ns | A/B |
|---|---:|---:|---:|---:|---:|
| api-64k | 84,694 | 64,163 | 20,531 | 71,598 | **1.183** |
| config-16k | 19,104 | 14,838 | 4,266 | 16,630 | **1.149** |
| escaped-32k | 34,112 | 29,638 | 4,474 | 22,514 | **1.515** |
| geo-64k | 127,934 | 112,158 | 15,776 | 101,179 | **1.264** |
| log-64k | 70,773 | 58,945 | 11,828 | 58,514 | **1.210** |
| unicode-32k | 31,153 | 25,216 | 5,937 | 22,134 | **1.407** |

Held-out geomean **1.282** (the kind-byte fold arm is 1.03-1.07x slower here, so the ratio uses
the word-read arm). Shapes: dense 1.510, escaped-1m 1.004, nested 0.819, numeric 0.303.

## The adapter, bracketed

| document | n | alloc − nop | copy − alloc | A (adapter) | parse-only | wrapper |
|---|---:|---:|---:|---:|---:|---:|
| api-64k | 67,047 | **306** | 1,813 | 51,528 | 64,138 | **12,609** |
| geo-64k | 65,797 | **315** | 1,638 | 83,136 | 111,945 | **28,808** |
| log-64k | 65,618 | **315** | 1,498 | 50,762 | 58,960 | **8,198** |
| unicode-32k | 33,454 | **10** | 807 | 21,107 | 25,178 | **4,072** |
| config-16k | 17,302 | **10** | 466 | 12,374 | 14,808 | **2,434** |
| escaped-32k | 32,845 | **10** | 601 | 28,213 | 29,630 | **1,417** |

**Allocation is 0.2-0.5%** - the allocation experiment's figure is confirmed. The shipped adapter
performs **no copy**; the copy arm prices one. What the composition called 38% was the batch
endpoint's wrapper and its allocator interaction, not the buffer.

## What the wrapper is, and what it is worth

The wrapper is `decodeNativeOut`'s header decode, `NativeTape` construction and the per-call Lean
interface. Subtracting it from A gives, per document, 1.007 (api), 1.002 (config), 0.980 (geo),
1.069 (log), 1.452 (escaped), 1.224 (unicode) - **geomean about 1.10**.

So the wrapper is the last large lever, and the two string documents carry a separate problem that
would remain after it. The split of the wrapper into header, construction, marshalling and
harness is the next measurement; no variant is built before it.
