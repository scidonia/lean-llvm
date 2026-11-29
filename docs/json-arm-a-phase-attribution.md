# Where arm A's parse time goes, phase by phase

**This is the pre-fix record.** The attribution that follows motivated the three
changes committed with `json-competitive-gate-result.md`'s fix section; the probe now
measures the revised units. The re-attribution on the fixed kernel is
`json-arm-a-phase-attribution-after-fix.md`.


**29 November 2026 · host `diag-split-01a21253` (zone `asia-south1-a`), EPYC 9B45 ·
source `ea6106a` · the gate it explains: `docs/json-competitive-gate-result.md`.**

The gate's verdict was a miss: the native tape is 4.454× simdjson on the held-out
geomean, 3.73× on parse-only alone. This page attributes arm A's parse time to
its phases, tests the per-call staging hypothesis the gate recorded, and names
the largest term. Everything below is measured on one reserved host, pinned to
CPU 0, with `steal` 0 in every round; load was 0.02–0.57.

**The short answer.**

1. **Staging and allocation are not the loss.** The padded copy is the same
   operation at the same speed in both arms (A copy / B copy = 0.94–1.07). The
   staging arena and the tape buffer together cost 0.07–0.16 µs per call, 0.0–0.5%
   of the call, and **no page was faulted in any call of any document** — including
   the 1 MiB shapes, whose two per-call allocations total ~19 MB.
2. **Validation is faster than simdjson's parse.** A's stage 1 + escape list +
   UTF-8 is 0.09×–0.91× B's copy+parse on all ten documents. The units the
   project already proved are not where the time is.
3. **The walk is the whole loss**, and it is 1.12× (nested-1m) to 13.5×
   (escaped-1m) simdjson's DOM walk. Inside it, three measured terms and one
   bucket: the **noncharacter scan** (a policy simdjson never applies),
   **record emission** (separator recovery, the closing-quote span scan, stores),
   the **expander** on escaped documents, and the **per-event core** (grammar
   dispatch, sink call, body hand-off).
4. **The reuse hypothesis is killed.** Retaining the staging arena, the tape
   buffer, or both moves a call by −0.9% to +2.0%, with round-to-round spread
   straddling zero, and saves no faults because there are none to save.

## What was measured, and on what build

`probes/bench/phase-diag/` is a diagnostic build, separate from the measured
one. It compiles the measured units (`kernel/json/{s1_block,entry,escape,utf8,
tape_walk}.c`) **unmodified**, plus:

- `diag_tape.c` — a copy of `kernel/json/tape_native.c` with `lfence; rdtscp;
  lfence` brackets at the phase boundaries, a retained-arena option, and a sink
  vtable selection. Its whole difference from the measured entry is
  `run-diag-split-01a21253-20261129/diag_tape.diff`.
- `diag_sink_template.h` — the record sink generated four times (real, without
  the noncharacter policy, count-only, counting-with-records), so a treatment
  never pays another treatment's per-event branch.
- `diag_expand.c` — the string expander (`s2_string_body` from `stage2.c`)
  replayed over one call's own records, with that call's window, escape list and
  scratch, in document order and with one cursor. This is the expander's own
  cost; it is not a subtraction from the walk.
- `diag_native_main.c`, `diag_simdjson.cc` — drivers that rotate every
  treatment once per rep within one process, so all treatments see the same
  document in the same cache state, and count minor faults per treatment.

Treatments: **P** the measured call; **NC** P without the noncharacter policy;
**REC** P with records not emitted (no store, no separator scan, no span scan);
**RS/RO/RB** staging arena / tape buffer / both retained across calls; **S1**
return after stage 1; **S1NE** S1 without the escape list; **BARE** the measured
entry's own source compiled under a renamed symbol, with no brackets and no
ablations.

**The measured build is untouched.** The worker's checkout of `ea6106a` hashes
to `e6ea0ae9f7b27581b7d82aa9f64d077be0bd487138a8c6b20aefb799be16fd97` over every
tracked file (the probe directory excluded), and the archive it produced has
objects byte-identical to the gate's recorded ones:

| object | sha256 (this build = gate) |
|---|---|
| entry.o | `f712e98adb996c4501560cdb90dd811376994b880144daedde1b56dbf4da4e91` |
| escape.o | `f789691f46e6ec736d571dfbe40e2372ffb1edf3fd1c709ccd78491deb73546e` |
| s1_block.o | `288fb42237c9d5e42940155037ddc1026302e50888e60154b12c006bc7f82991` |
| tape_abi.o | `acac5eb537d2ddb1a45e3025e2700336e982c5cd202f4c0c5d5ee9e66e2939aa` |
| tape_native.o | `e8b00423bdd231a774cee137dfab812996b3a83fd137e5ec431a961999728f7c` |
| tape_walk.o | `6f700d3d0fd93ac3494d97cebaa543fd24428e73954bc0435bb81e8e923bc4b2` |
| utf8.o | `78cd3df8fe422e9fa17c8b9a0cee68c8a09a1d434a9837f18b75dcd8e332e9b9` |

The archive container hashes differently (`0a8ce86f…` here, `68d470f3…` in the
gate record) because `ar` was given the members in the script's order; the
members are the same seven objects. The adapter archive is
`88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc`, the same
as the gate's. The pair executable is
`51d276b23ea15af187868597a381e311f61fc78e8617c8f7a105c46f08b4d11b`; the gate
measured `f9a49c90…`, built at `d9991ad` as target `leanllvm-structural-pair`.
`ea6106a` renames the target and adds one refusal branch to
`ParseNative.lean` that no priority document enters; the kernel C that does the
work is bit-identical, which is what the probe attributes.

The probe's own binaries: `diag_native`
`76f423121df8cbfd2e03583dbb9dece08d56606254f78adad40cfed93c6839ca`,
`diag_simdjson` `18e88d2fdbc63150838b3858757a070cda1345c36451066fb8e91de43204069c`.
Its copies of the five measured units hash identically to the archive's
objects above. Per-document seed and generator hashes are in the archive:
the four 1 MiB shapes reproduce the gate's recorded sha256 exactly
(`d6ca4515…`, `c67d6424…`, `c0100892…`, `6820216a…`).

**Reproduction check.** Probe P against the measured pair executable's
parse-only row, same host: api 118.5 vs 120.7 µs, config 31.1 vs 32.5, escaped-32k
83.1 vs 86.4, geo 96.3 vs 101.9, log 138.2 vs 144.5, unicode 58.2 vs 60.6,
dense-1m 1934.8 vs 1984.4, escaped-1m 2579.3 vs 2598.2, nested-1m 3854.0 vs
3816.1, numeric-1m 754.6 vs 783.3. The probe is −1% to +3% of the measured
call; BARE, which is the measured entry with no brackets, is −0.7% to +5.6% of P.
That band is the bracket/fence and code-layout cost of the probe, and it is the
resolution of every phase below.

The probe also reproduces the gate's parse-only table: A/B = 3.586, 4.218, 5.913,
1.495, 3.896, 4.628, 3.173, 2.521, 2.976, 0.299 for api, config, escaped-32k, geo,
log, unicode, dense-1m, escaped-1m, nested-1m, numeric-1m — against the gate's
3.601, 4.250, 5.955, 1.560, 3.956, 4.786, 3.295, 2.618, 2.937, 0.307.

## The phase table

µs per call, median of six rounds × 21 samples. `copy` is the padded window
(zero 3 + zero 128 + `memcpy`), `s1` the block loop's masks and entry stream,
`esc-list` the escape list inside it, `nonchar` the policy scan over every
delivered key and string body, `record` the sink's separator recovery, closing
quote span scan and stores, `expand` the expander replayed over the call's own
bodies, `core` what remains of the walk. `alloc+free` is both allocations and
both frees; `out+hdr` the tape buffer and the adapter's 16-byte header.

| document | total | copy | s1 | esc-list | utf8 | nonchar | record | expand | core | alloc+free | out+hdr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 118.5 | 0.79 | 20.6 | 2.7 | 1.56 | 33.6 | 16.5 | 11.9 | 33.2 | 0.08 | 0.07 |
| config-16k | 31.1 | 0.22 | 5.2 | 0.6 | 0.24 | 10.8 | 3.7 | 3.0 | 7.7 | 0.08 | 0.06 |
| escaped-32k | 83.1 | 0.40 | 9.8 | 2.4 | 0.42 | 17.8 | **24.0** | 19.3 | 11.2 | 0.08 | 0.07 |
| geo-64k | 96.3 | 0.74 | 19.4 | 2.8 | 0.82 | −1.1 | 12.7 | 3.9 | **59.6** | 0.07 | 0.07 |
| log-64k | 138.2 | 0.75 | 20.0 | 3.7 | 0.82 | 38.8 | 34.2 | 14.0 | 29.5 | 0.08 | 0.08 |
| unicode-32k | 58.2 | 0.41 | 9.9 | 1.3 | 1.22 | 23.2 | 6.5 | 4.7 | 12.2 | 0.08 | 0.07 |
| dense-1m | 1934.8 | 20.4 | 384.9 | 40.9 | 13.0 | 68.1 | 376.1 | 198.4 | 872.1 | 0.14 | 0.09 |
| escaped-1m | 2579.3 | 19.9 | 395.0 | 178.4 | 13.2 | 129.9 | 778.9 | **964.7** | 281.5 | 0.13 | 0.09 |
| nested-1m | 3854.0 | 23.0 | 503.9 | 42.7 | 13.2 | 9.4 | 524.1 | 272.9 | **2487.1** | 0.14 | 0.09 |
| numeric-1m | 754.6 | 19.3 | 222.3 | 60.6 | 13.0 | −1.9 | 66.6 | 20.2 | 415.7 | 0.13 | 0.09 |

Shares of the same call:

| document | copy | s1 | esc-list | utf8 | nonchar | record | expand | core |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 0.7 | 17.4 | 2.3 | 1.3 | 28.4 | 13.9 | 10.1 | 28.0 |
| config-16k | 0.7 | 16.8 | 2.0 | 0.8 | 34.8 | 12.0 | 9.8 | 24.6 |
| escaped-32k | 0.5 | 11.7 | 2.9 | 0.5 | 21.4 | **28.9** | 23.3 | 13.5 |
| geo-64k | 0.8 | 20.1 | 2.9 | 0.9 | −1.1 | 13.2 | 4.1 | **61.8** |
| log-64k | 0.5 | 14.5 | 2.6 | 0.6 | 28.0 | 24.7 | 10.1 | 21.4 |
| unicode-32k | 0.7 | 16.9 | 2.1 | 2.1 | 39.8 | 11.1 | 8.0 | 20.9 |
| dense-1m | 1.1 | 19.9 | 2.1 | 0.7 | 3.5 | 19.4 | 10.3 | 45.1 |
| escaped-1m | 0.8 | 15.3 | 6.9 | 0.5 | 5.0 | 30.2 | **37.4** | 10.9 |
| nested-1m | 0.6 | 13.1 | 1.1 | 0.3 | 0.2 | 13.6 | 7.1 | **64.5** |
| numeric-1m | 2.6 | 29.5 | 8.0 | 1.7 | −0.2 | 8.8 | 2.7 | 55.1 |

A negative `nonchar` is the probe's noise floor — geo, dense-free of strings, and
numeric have no string bodies and so no policy work; |−1.9| µs on 755 µs is
0.25%. On string-bearing documents the term is 21–40% and far outside that floor.
`core` is `REC.walk − expand`; the replay lacks the walk's per-body wrapper, so
the replay figure can only be low, and the wrapper's cost is in `core`.

## The reuse hypothesis: killed

The gate's first candidate was per-call staging: "simdjson reuses a parser and a
padded buffer; our native path copies and pads per call". The copy is indeed per
call — and it is the same copy at the same speed on both sides. The allocation
is per call too, and it is free:

| document | P ns | RS Δ | RO Δ | RB Δ | RB % round range | minor faults/call (P, RS) |
|---|---:|---:|---:|---:|---:|---:|
| api-64k | 118481 | −381 | +130 | +691 | −0.10 … +1.16 | 0, 0 |
| config-16k | 31136 | −65 | −80 | −65 | −0.47 … −0.07 | 0, 0 |
| escaped-32k | 83138 | −25 | −115 | −35 | −3.24 … +0.02 | 0, 0 |
| geo-64k | 96298 | +371 | +105 | −581 | −1.10 … −0.26 | 0, 0 |
| log-64k | 138155 | −195 | −311 | +456 | +0.06 … +1.43 | 0, 0 |
| unicode-32k | 58236 | −60 | +401 | +476 | −0.51 … +2.17 | 0, 0 |
| dense-1m | 1934789 | +2975 | +6585 | +6910 | −0.76 … +0.89 | 0, 0 |
| escaped-1m | 2579290 | −23144 | +40575 | +501 | −0.64 … +0.65 | 0, 0 |
| nested-1m | 3853971 | +35502 | +435 | +44161 | −0.09 … +1.57 | 0, 0 |
| numeric-1m | 754599 | +8317 | +14942 | +15408 | −0.24 … +3.75 | 0, 0 |

Retention is worth −0.9% at best and +2.0% at worst, with no document showing a
consistent sign across rounds; the per-call `malloc`/`free` of the staging arena
is 30–100 ns in the bracket, and `getrusage`'s minor-fault count does not move
across 21 calls that allocate ~19 MB each. The mechanism is that glibc serves
each size from the arena it grew once and never trims it, so the pages stay
resident; retaining a buffer that is already reused cannot save anything.

The measured binary is not glibc-only: its Lean runtime carries **mimalloc**
(the string `mimalloc` appears in the executable), so the tape buffer
(`lean_alloc_sarray`) is a mimalloc allocation while the staging arena is
`tape_native.c`'s own `malloc`. A control on the measured executable targeted
the glibc half: running the pair executable with
`GLIBC_TUNABLES=glibc.malloc.mmap_threshold=1GiB:glibc.malloc.trim_threshold=1GiB`
changes arm A's parse-only time by −1.2% to +2.2% across the ten documents, with
no consistent sign (`tunables/comparison.txt`). **The staging mechanism the
hypothesis names is not costing anything on the binary that was measured.**

## Against simdjson, phase for phase

Both adapters copy and pad; both then validate; then both walk. The comparable
phases, µs, and A/B:

| document | A copy | B copy | A validate (s1+esc+utf8) | B parse | A walk | B walk | copy × | validate × | walk × |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 0.79 | 0.78 | 22.2 | 32.2 | 95.2 | 25.2 | 1.01 | 0.69 | 3.78 |
| config-16k | 0.22 | 0.23 | 5.5 | 7.2 | 25.3 | 4.9 | 0.96 | 0.77 | 5.14 |
| escaped-32k | 0.40 | 0.41 | 10.2 | 13.6 | 72.3 | 5.6 | 0.98 | 0.75 | 12.97 |
| geo-64k | 0.74 | 0.77 | 20.2 | 63.6 | 75.1 | 22.1 | 0.97 | 0.32 | 3.40 |
| log-64k | 0.75 | 0.77 | 20.8 | 34.6 | 116.4 | 13.6 | 0.97 | 0.60 | 8.56 |
| unicode-32k | 0.41 | 0.39 | 11.1 | 12.2 | 46.5 | 7.3 | 1.05 | 0.91 | 6.40 |
| dense-1m | 20.4 | 20.5 | 397.9 | 584.3 | 1514.8 | 506.2 | 0.99 | 0.68 | 2.99 |
| escaped-1m | 19.9 | 20.7 | 408.2 | 1007.4 | 2155.0 | 159.5 | 0.96 | 0.41 | 13.51 |
| nested-1m | 23.0 | 21.6 | 517.1 | 1277.8 | 3293.5 | 2941.9 | 1.07 | 0.40 | 1.12 |
| numeric-1m | 19.3 | 20.6 | 235.3 | 2509.0 | 500.6 | 94.1 | 0.94 | 0.09 | 5.32 |

The staging rows settle the "per-document staging" reading of the gate: A's copy
is not slower than B's, and it is under 1.1% of A's call. The validate rows settle
the next: A's proved stage-1 path beats simdjson's parse on every document, by
9:1 on numbers and by more than 2:1 on geo. What is left is the walk, and it is
the whole ratio.

Arm B's own buffer retention is worth nothing either: allocating the padded
buffer per call (`SF`, `POF`) moves B by −2.3% to +1.4%, because a 1 MiB memcpy
dominates a buffer allocation the allocator already reuses.

## The largest terms

**Over the held-out six** (equal weight, sum of the six P calls = 525.4 µs):

| term | sum µs | share |
|---|---:|---:|
| walk core (dispatch, sink call, body hand-off) | 153.3 | 29.2% |
| noncharacter scan | 123.0 | 23.4% |
| record emission (gap + span + stores) | 97.6 | 18.6% |
| stage 1 (masks + entry stream) | 84.9 | 16.2% |
| expander replay | 56.9 | 10.8% |
| escape list | 13.5 | 2.6% |
| UTF-8 | 5.1 | 1.0% |
| padded copy | 3.3 | 0.6% |
| both allocations + both frees | 0.5 | 0.1% |

**The largest single term over the held-out set is the walk's per-event core:
153 µs of 525 µs (29.2%).** It is a bucket, not one mechanism: it holds the
grammar's per-token dispatch, one indirect sink call per event, and the
`walk_body` wrapper per string. The largest single *named* mechanism next to it
is the noncharacter policy at 123 µs (23.4%) — a check simdjson does not perform
at all, scanning every byte of every key and string body a second time.

**Over `escaped-32k`** (83.1 µs):

| term | µs | share |
|---|---:|---:|
| record emission | **24.0** | 28.9% |
| expander replay | 19.3 | 23.3% |
| noncharacter scan | 17.8 | 21.4% |
| walk core | 11.2 | 13.5% |
| stage 1 + escape list | 12.2 | 14.6% |
| copy + UTF-8 | 0.8 | 1.0% |
| allocations, header, residual | 0.2 | 0.3% |

**The largest single term over `escaped-32k` is record emission at 24.0 µs
(28.9%)**, with the expander (19.3 µs) and the noncharacter scan (17.8) behind it.
The document has 3042 tokens and 608 escaped bodies over 19.9 KB; the sink's
closing-quote scan re-walks every escaped body that the expander has already
decoded, then writes one 64-bit record and recovers the separators from the gaps.
`escaped-1m` shows the same structure at scale: 778.9 µs of record emission and
964.7 µs of expansion in a 2579.3 µs call (30.2% and 37.4%).

## What this changes

- **Do not fund a buffer-reuse change.** It has no measurable effect and no
  mechanism left: 0 faults, 0.1% of the call, and a measured-binary control that
  moves by noise.
- **Do not touch staging or the proved stage-1 units for speed.** They are
  already 0.94–1.07× and 0.09–0.91× of simdjson's corresponding work.
- The next measurable candidates, in the order the numbers put them:
  1. the noncharacter policy — 123 µs of 525 µs held-out, 21–40% on
     string-bearing documents, and not required by the structural endpoint;
  2. record emission — the span re-scan of expanded bodies and the separator
     recovery (a lookahead during the walk, or carrying the closing quote
     through, removes the re-scan);
  3. the per-event dispatch — 153 µs held-out, 64.5% of `nested-1m`; this is a
     walk redesign, not a constant factor;
  4. the expander on escaped documents — 37.4% of `escaped-1m`.
- The gate's fold (32–52% of the summary row) is outside this table: these are
  parse-only calls. A fold change and a walk change are independent.

## Inferences, labelled

- `core = REC.walk − expand`. The replay runs the same `s2_string_body` calls
  over the same bodies with the same escape list, but without the walk's per-body
  wrapper. The expander's in-walk cost is therefore at least the replay figure;
  the wrapper is counted in `core`. **[INFERENCE]**
- The split of record emission into stores, separator scan and span scan is not
  separately measured; the claim that escaped bodies are re-scanned is read from
  the code and the byte counts (608 bodies, 19.9 KB for `escaped-32k`; 55 188
  bodies, 441.5 KB for `escaped-1m`), not from a bracket. **[INFERENCE]**
- The measured executable's tape-buffer allocation is mimalloc's: the string is
  present in the binary, and the probe's RO/RS/RB treatments replace it with
  glibc `malloc`. That the two allocators are both cheap here is supported by
  BARE ≈ the measured parse-only row within 1–5%; it is not a direct measurement
  of mimalloc. **[INFERENCE]**
- Differences between P and BARE of up to 5.6% are attributed to the fences the
  brackets introduce and to code layout; both are the probe's resolution, and
  phase shares rather than raw differences are the report's unit. **[INFERENCE]**

## Evidence and reproduction

`probes/bench/phase-diag/run-diag-split-01a21253-20261129/`:

- `analysis.txt` — the tables above, regenerated by `probes/bench/phase-diag/analyze.py`;
- `native-r{1..6}.tsv`, `simdjson-r{1..6}.tsv` — every treatment, every document,
  per-round medians over 21 samples, with per-treatment minor faults;
- `pair-r{1..6}.tsv` — the measured pair executable's own rows for the same
  rounds (arm order alternating);
- `diag-hashes.txt`, `probe-unit-objects.txt`, `measured-hashes.txt`,
  `measured-sources.txt`, `diag_tape.diff` — both builds;
- `tunables/` — the glibc-threshold control on the measured executable;
- `meta.txt`, `round-{1..6}-meta.txt` — host, load, steal, MHz per round;
- `shapes-emitted.txt` — the four 1 MiB shapes' sha256, equal to the gate's.

Rebuild and rerun:

```bash
nix develop --command bash probes/bench/phase-diag/run-diag.sh --build
nix develop --command bash probes/bench/phase-diag/run-diag.sh --run \
  --corpus ~/diag/corpus/corpus --manifest ~/diag/corpus/manifest.tsv \
  --reps 21 --rounds 6
```

The probe needs the measured archive and pair executable already built
(`structural-bench.sh --build`, then `lake build leanllvm-json-structural-pair`),
and the corpus manifest `768dd008…`.
