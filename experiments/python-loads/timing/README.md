# Timing record: `python-experiment-01a21253`

## Verdict

**`inconclusive-by-measurement`.** The fixed-document preflight on the timing
host exceeded the 2% noise gate, so the ordered run stops before a candidate
number is adjudicated.

The integration revision was checked out detached and asserted:

```
0e34a74147c9483b11fd067942210fc9a6d01481
```

Host: `python-experiment-01a21253`, `europe-west9-a`, `c4-highmem-4`
(4 vCPU, shared core), Intel Xeon Platinum 8581C, 30 GiB, NixOS 6.18.64,
CPython 3.12.3 built from the official tarball (`[Clang 21.1.8]`,
`-DNDEBUG -g -O3`), affinity pinned to CPU 2. Incumbents `orjson 3.13.0`,
`msgspec 0.23.0`, `yjson 0.3.3`; candidate wheel sha256
`f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e`
(89,547 bytes, cp312). Full host record in `host.txt`; exact package and
extension digests there and in each session's environment.

Build attestation (`build.json`, recorded in the candidate session):
`mode: release`, `counters: disabled`, `clang version 21.1.8`, flags
`-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
-falign-functions=64 -fPIC`, built commit `3405bd2`, branch tip `6799259`.

## Preflight at the integration revision

Command, run twice in separate processes:

```bash
cd experiments/python-loads
python -m bench.cli bench --set heldout --rounds 7 --reps 15 \
  --small-rounds 3 --small-reps 500 --cpu 2 --sessions 2 \
  --session preflight-int --raw ... --summary-out ... --combined-out ...
```

The six-document incumbent geomean spread across the two sessions is below the
aggregate 2% gate:

| incumbent | session 1 | session 2 | max/min |
|---|---:|---:|---:|
| `msgspec` | 0.1582 ms | 0.1610 ms | 1.01799 |
| `orjson` | 0.1251 ms | 0.1250 ms | 1.00058 |
| `yjson` | 0.1263 ms | 0.1248 ms | 1.01176 |

The fixed-document spreads are not. Each cell is session max/min for that
incumbent on that predeclared held-out document:

| document | `msgspec` | `orjson` | `yjson` |
|---|---:|---:|---:|
| `heldout/api-64k.json` | 1.0068 | 1.0217 | 1.0107 |
| `heldout/config-16k.json` | 1.0105 | 1.0416 | 1.0084 |
| `heldout/escaped-32k.json` | 1.0126 | 1.0082 | 1.0573 |
| `heldout/geo-64k.json` | 1.0069 | 1.0096 | 1.0107 |
| `heldout/log-64k.json` | **1.1712** | 1.0118 | 1.0200 |
| `heldout/unicode-32k.json` | 1.0427 | 1.0027 | 1.0076 |

Five of the six fixed documents move by more than 2% for at least one
incumbent; the maximum is **17.12%** on `heldout/log-64k.json` (`msgspec`).
Under the preflight rule stated for this run, the timing host cannot resolve a
10% effect, so the result is `inconclusive-by-measurement` and the candidate
pair is not adjudicated.

## Candidate pair recorded before the integration checkout

A complete candidate pair was already recorded on this host at harness tip
`25fca94`, before the integration revision was published and before the
fixed-document preflight rule was stated. `git diff 25fca94 0e34a74 --
experiments/python-loads/bench experiments/python-loads/manifest.tsv
experiments/python-loads/corpus` is empty, and the manifest sha256 is the
pinned `768dd008…`, so the timing code and corpus are the integration ones;
the session's git field nevertheless names `25fca94`. Its own harness gate
also returned `inconclusive-by-measurement` (maximum incumbent geomean spread
1.02011 > 1.02). It is kept as evidence, **not** as an adjudicated result.

The candidate correctness suite passed at that revision: 104 candidate checks,
0 failures; each incumbent 97 checks, 0 failures; held-out and small corpus
digests matched. The build attestation above was accepted
(`build_attested: true`).

Held-out geomean (milliseconds, median of seven 15-repetition rounds):

| arm | session 1 | session 2 |
|---|---:|---:|
| candidate | 0.2690 | 0.2634 |
| `orjson` | 0.1232 | 0.1256 |
| `yjson` | 0.1245 | 0.1240 |
| `msgspec` | 0.1568 | 0.1584 |

Candidate / best incumbent: **2.1837** (session 1, `orjson`) and **2.1238**
(session 2, `yjson`). Raw, unadjudicated: the candidate is about 2.1× slower
than the best incumbent on the held-out aggregate.

Per held-out document, session 1 (milliseconds):

| document | candidate | `orjson` | `yjson` | `msgspec` |
|---|---:|---:|---:|---:|
| `api-64k` | 0.4861 | 0.2490 | 0.2332 | 0.2760 |
| `config-16k` | 0.1022 | 0.0445 | 0.0428 | 0.0519 |
| `escaped-32k` | 0.1686 | 0.0693 | 0.0764 | 0.1023 |
| `geo-64k` | 0.4646 | 0.2245 | 0.2597 | 0.2762 |
| `log-64k` | 0.3896 | 0.1805 | 0.1766 | 0.2034 |
| `unicode-32k` | 0.2495 | 0.1121 | 0.1063 | 0.1809 |

Per synthetic shape, session 1 (milliseconds):

| document | candidate | `orjson` | `yjson` | `msgspec` |
|---|---:|---:|---:|---:|
| `dense-4k` | 0.0335 | 0.0158 | 0.0146 | 0.0176 |
| `dense-64k` | 0.5364 | 0.2674 | 0.2489 | 0.2826 |
| `dense-256k` | 2.1717 | 1.1291 | 1.0180 | 1.1486 |
| `escaped-64k` | 0.3373 | 0.1475 | 0.1540 | 0.2065 |
| `mixed-64k` | 0.5713 | 0.3233 | 0.3217 | 0.3847 |
| `nested-64k` | 0.7050 | 0.3437 | 0.3412 | 0.3820 |
| `numeric-64k` | 0.5492 | 0.2106 | 0.2299 | 1.7732 |
| `unicode-64k` | 0.5110 | 0.2421 | 0.2214 | 0.3632 |

Small messages, session 1 (median nanoseconds):

| message | candidate | `orjson` | `yjson` | `msgspec` |
|---|---:|---:|---:|---:|
| empty object | 172 | 86 | 95 | 136 |
| empty array | 183 | 86 | 95 | 135 |
| `true` | 194 | 141 | 81 | 111 |
| `null` | 168 | 140 | 81 | 112 |
| int `123` | 207 | 144 | 86 | 116 |
| float `1.5` | 200 | 151 | 92 | 129 |
| string `"hello"` | 206 | 177 | 122 | 154 |
| object `{"a":1,"ok":true}` | 346 | 221 | 161 | 199 |
| array `[1,2,3]` | 310 | 182 | 134 | 175 |
| nested small array | 413 | 301 | 254 | 301 |

The candidate is slower than every incumbent on every small message. The
`diagnostic:replay-sink` row (3.00 ms held-out geomean) is construction only
and is not an incumbent.

## Integer beyond 4,300 digits

No held-out or probe row enters that path. The held-out documents keep integral
values within signed 64-bit range; the largest exact-integer correctness probe
is 1000 decimal digits. The candidate has no row in this run whose timing is
extra bignum conversion work; no separate shape is reported.

## Files

- `preflight-integration-0e34a74/` — both session summaries, 288 raw rows per
  session, combined noise report and run log. This is the ordered preflight.
- `candidate-provisional-25fca94/` — both candidate session summaries, 640 raw
  rows per session, combined report and correctness report. Not adjudicated.
- `host.txt` — kernel, CPU, memory, package freeze, wheel and extension
  digests, interpreter build flags, git HEAD.
- `build.json` — release/counters-disabled attestation recorded by the
  candidate session.

## Archived artifact

`artifacts/leanllvm_json_loads-0.0.1-cp312-cp312-linux_x86_64.whl`,
sha256 `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e`, 89,547 bytes.
The wheel is **not byte-reproducible** (zip timestamps): this digest identifies the
retained artifact, and `3405bd2` identifies the source that produced it. It is kept
because an archived experiment that cannot be re-run should at least be inspectable.

## What the profile of the archived wheel supports

The decomposition in [`profile/`](profile/) — measured on a PMU-less shape with
software `cpu-clock:u` sampling, caveats in `profile/host.txt` and
`profile/README.md` — refuses the idea that one harness change makes the
candidate faster: construction at 54.3% of the call plus deallocation of the
previous value at 14.4% is 184 µs against yjson's entire 123 µs, so even
removing all of the wheel's own overhead — staging 6.0%, walk 20.3%, GC 4.7%,
31% together — would still leave it about 1.5× behind; it supports one bounded
iteration rather than a campaign: floats are the largest controllable item at
18.8% overall and 53% of `geo-64k`, and that conversion is ours by contract
(correctly rounded binary64, overflow refused), so a fast path for the short
decimals the corpus actually contains, with the existing correctly-rounded
conversion as fallback, is the candidate — the conversion is about 28 of the
59 ns a `geo` float costs (`_Py_dg_strtod` 21 ns plus the wrapper 6.5 ns), so
such a path could plausibly recover 20–25 µs on the aggregate and more on
`geo-64k`, taking the ratio from about 2.17× to about 2.0×, which is an
improvement and not parity. This profile explains the verdict in
`decision-record.md`; it does not change it.
