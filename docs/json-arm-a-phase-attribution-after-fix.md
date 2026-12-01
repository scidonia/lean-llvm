# Where arm A's parse time goes, after the fix

**29 November 2026 · host `fix-cost-01a21253` (zone `asia-south1-a`), EPYC 9B45 ·
source `74af3ba` · the gate it explains: `docs/json-competitive-gate-result.md`.**

The gate is still a miss: arm A's parse-only held-out geomean is 2.489 against
simdjson, and the parse-plus-fold gate row is 3.650 against 1.10. This page
re-attributes arm A's parse time on the fixed kernel, with the probe rebuilt
for the revised units, and names the largest remaining term. Everything below
is measured on the same reserved host as the pre-fix record, pinned to CPU 0,
with `steal` 0 in every round and load 0.12–0.51.

**The short answer.**

1. **The unguarded policy scan the previous attribution found is gone, and so is
   the closing-quote re-scan.** The ablatable noncharacter term falls from 123.0 µs
   to 10.1 µs over the held-out six (23.4% → 2.9%), and record emission from
   97.6 µs to 60.6 µs (18.6% → 17.7%). It is not the whole noncharacter cost: the
   fixed walk scans every decoded body in the pass it already makes for the
   surrogate rule (below), and that pass is inside the walk term, not in the
   ablation. The walk's total cost falls from 430.8 µs to 246.8 µs (−42.7%), and
   the held-out sum of the six calls from 525.4 µs to 342.2 µs (−34.9%).
2. **The largest remaining term is the walk's per-event core: 121.1 µs of
   342.2 µs over the held-out six (35.4%).** On the largest document it is also
   first: 603.0 µs of 1712.5 µs on `dense-1m` (35.2%). On the worst document by
   the gate's ratio, `unicode-32k`, stage 1 edges it (28.1% against 27.7%), a
   difference inside the probe's spread.
3. **It is a structural cost, not another redundant scan.** The core is
   3.24 ns per event (8.7 cycles at 2.696 GHz) over the held-out documents'
   37 343 events: the grammar's per-token dispatch, the depth and token checks,
   and the body hand-off. The scans that could be removed were removed; what is
   left is the state machine, plus the decoded-body pass the surrogate rule
   requires.
4. **Stage 1 is second at 24.3%, and it is the proved path.** A's validate is
   0.33–0.92× simdjson's parse on the held-out documents, and 0.09–0.69× on the
   shapes. It is not the loss and should not be touched for speed.
5. **The only remaining removable per-event check is the policy guard** — the
   `any_hi` test the sink makes once per source body. It is 8.0 µs held-out
   (2.3%) and 138.9 µs on `dense-1m` (8.1%), because every priority document
   lacks the byte the prefilter tests for and the guard is what remains. It
   could be selected once per call instead of once per body; that is worth 2.3%
   of the held-out call, not the gate. The walk's decoded-body pass is not
   removable this way: the same `tw_body_scan` makes the surrogate check.

## What was measured, and on what build

`probes/bench/phase-diag/` is a diagnostic build, separate from the measured
one. The fix moved the walk into the entry's translation unit
(`TAPE_WALK_DIRECT`) and moved the policy into a shared body scan, so the probe
was rebuilt to the measured call's shape: `diag_tape.c` is
`kernel/json/tape_native.c` with the brackets, the retained-arena option and a
compile-time sink variant, and it includes the measured
`kernel/json/tape_walk.c` directly, exactly as the measured entry does. One
translation unit is compiled per sink variant (measured, without the policy,
counting-only, statistics), each with its own renamed walk and stage-2 entry,
so a treatment never pays another treatment's branch. `diag_expand.c` replays
the expander over a call's own records, unchanged.

Treatments: **P** the measured call; **NC** P without the sink's noncharacter
path (the document prefilter and the guarded per-source-body scan), leaving the
walk's decoded-body scan in both arms; **REC** P with no records
written and no gap or span read; **RS/RO/RB** the staging arena, the tape
buffer, or both retained across calls; **S1** return after stage 1; **S1NE**
S1 without the escape list; **BARE** the measured entry's own source under a
renamed symbol, with no brackets and no ablations. The new bracket
`after_prefilter` times the whole-document noncharacter scan on its own, so the
policy term splits into that scan and the per-body remainder.

**The measured build is untouched.** Its kernel sources are the `74af3ba` blobs
(all 90 files under `kernel/json/` hash to the commit's), and its archive and
executable are the ones the fix run recorded in
`probes/bench/structural/run-fix-cost-01a21253-20261129/gate/meta.txt`:

| artifact | sha256 |
|---|---|
| `libnative_tape.a` | `0881d367fdbba597bdb61f6a10b48a77a0dca41a5497da4c6a341124ac655f60` |
| `entry.o` | `f712e98adb996c4501560cdb90dd811376994b880144daedde1b56dbf4da4e91` |
| `escape.o` | `f789691f46e6ec736d571dfbe40e2372ffb1edf3fd1c709ccd78491deb73546e` |
| `s1_block.o` | `288fb42237c9d5e42940155037ddc1026302e50888e60154b12c006bc7f82991` |
| `tape_abi.o` | `acac5eb537d2ddb1a45e3025e2700336e982c5cd202f4c0c5d5ee9e66e2939aa` |
| `tape_native.o` | `8c14f30b4bbdb2021570003e161ecc6b9eca65b40aef8a59e822b5f380828fed` |
| `utf8.o` | `78cd3df8fe422e9fa17c8b9a0cee68c8a09a1d434a9837f18b75dcd8e332e9b9` |
| pair executable | `a93de13e05a94fcf52adf3cdafb84426991aab5168902d034466f7e1d5c0e10c` |
| adapter archive | `88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc` |

The archive is six members, because the walk is compiled into `tape_native.o`.
The four units the probe recompiles from the same sources at the same flags —
`s1_block`, `entry`, `escape`, `utf8` — hash identically to the archive's
objects; `tape_abi.o` and `tape_native.o` are the archive's alone. The probe's
own binaries are
`diag_native` `e92bbb434fcacf83dd2cae707d348d8470d67018b12c9e6795218bff651a1103`
and `diag_simdjson`
`af9ceeda22f0653d2889590048d0949046ab5b39cc6f81ba6febb335eee1d27c`. The
probe's `tape_native_bare.o` (`a10bcf6625d851aadf6ea6e8292e98789a09341a43c5a38db393107d766dd687`)
is the measured entry under a renamed symbol, so it is not expected to equal
`tape_native.o`; its source hash is recorded beside the measured one.

**Reproduction.** Probe P against the measured pair executable's parse-only
row, same host, median of six rounds:

| document | pair A | probe P | P vs pair | pair A/B |
|---|---:|---:|---:|---:|
| api-64k | 84.22 | 82.14 | −2.47% | 2.665 |
| config-16k | 19.74 | 19.60 | −0.71% | 2.785 |
| escaped-32k | 45.36 | 45.03 | −0.72% | 3.351 |
| geo-64k | 85.01 | 84.91 | −0.12% | 1.384 |
| log-64k | 79.22 | 76.21 | −3.80% | 2.326 |
| unicode-32k | 35.13 | 34.30 | −2.37% | 2.972 |
| dense-1m | 1735.07 | 1712.46 | −1.30% | 3.027 |
| escaped-1m | 1752.73 | 1758.18 | +0.31% | 1.764 |
| nested-1m | 2587.62 | 2682.12 | +3.65% | 2.064 |
| numeric-1m | 717.64 | 712.52 | −0.71% | 0.293 |

The pair's own held-out parse-only geomean is **2.489**, against the gate's
recorded 2.494. The probe is −3.8% to +3.7% of the measured call; BARE, the
same call with no brackets, is −4.3% to +2.5% of P. That band is the
bracket/fence and code-layout resolution of every phase below.

The four 1 MiB shapes reproduce the gate's recorded sha256 exactly
(`d6ca4515…`, `c67d6424…`, `c0100892…`, `6820216a…`).

## The phase table

µs per call, median of six rounds × 21 samples. `copy` is the padded window;
`alloc+free` the staging arena and the tape buffer with their frees; `out+hdr`
the tape buffer's allocation, the adapter's 16-byte header and the buffer's
free; `s1` the block loop's masks and entry stream; `esc-list` the escape list
built inside it (a subtraction from `s1`, not a separate phase); `utf8` the
block scan; `prefilter` the whole-document noncharacter test; `policy` the
sink's per-body remainder, so `prefilter + policy` is the whole ablated
noncharacter term (P − NC), not the whole noncharacter work in the call;
`record` the sink's separator recovery and stores;
`expand` the expander replayed over the call's own bodies; `core` what remains
of the walk.

| document | total | copy | alloc+free | out+hdr | s1 | esc-list | utf8 | prefilter | policy | record | expand | core |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 82.1 | 0.75 | 0.08 | 0.10 | 20.07 | 2.38 | 1.49 | 0.61 | 4.79 | 16.08 | 11.22 | 26.72 |
| config-16k | 19.6 | 0.21 | 0.07 | 0.09 | 5.14 | 0.57 | 0.24 | 0.20 | 0.81 | 3.91 | 2.93 | 5.95 |
| escaped-32k | 45.0 | 0.38 | 0.08 | 0.10 | 9.57 | 2.26 | 0.41 | 0.34 | 0.42 | 6.86 | 18.42 | 8.38 |
| geo-64k | 84.9 | 0.72 | 0.08 | 0.10 | 19.04 | 1.90 | 0.79 | 0.02 | −2.13 | 15.20 | 3.87 | 46.18 |
| log-64k | 76.2 | 0.71 | 0.08 | 0.10 | 19.72 | 3.38 | 0.79 | 0.59 | 2.75 | 11.54 | 13.95 | 24.38 |
| unicode-32k | 34.3 | 0.39 | 0.07 | 0.09 | 9.64 | 1.19 | 1.18 | 0.32 | 1.37 | 7.05 | 4.53 | 9.51 |
| dense-1m | 1712.5 | 19.25 | 0.14 | 0.14 | 375.00 | 37.45 | 12.63 | 10.87 | 138.90 | 361.26 | 191.88 | 602.98 |
| escaped-1m | 1758.2 | 18.64 | 0.13 | 0.15 | 386.66 | 189.91 | 12.67 | 10.93 | −17.18 | 149.07 | 946.48 | 253.87 |
| nested-1m | 2682.1 | 21.30 | 0.14 | 0.17 | 477.94 | 37.23 | 12.59 | 0.03 | −9.63 | 855.92 | 258.12 | 1067.36 |
| numeric-1m | 712.5 | 18.65 | 0.11 | 0.14 | 213.80 | 48.98 | 12.66 | 0.03 | 1.90 | 78.05 | 18.40 | 369.89 |

Shares of the same call:

| document | copy | s1 | esc-list | utf8 | prefilter | policy | record | expand | core |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 0.9 | 24.4 | 2.9 | 1.8 | 0.7 | 5.8 | 19.6 | 13.7 | 32.5 |
| config-16k | 1.0 | 26.2 | 2.9 | 1.2 | 1.0 | 4.1 | 20.0 | 15.0 | 30.4 |
| escaped-32k | 0.8 | 21.3 | 5.0 | 0.9 | 0.8 | 0.9 | 15.2 | **40.9** | 18.6 |
| geo-64k | 0.8 | 22.4 | 2.2 | 0.9 | 0.0 | −2.5 | 17.9 | 4.6 | **54.4** |
| log-64k | 0.9 | 25.9 | 4.4 | 1.0 | 0.8 | 3.6 | 15.1 | 18.3 | 32.0 |
| unicode-32k | 1.1 | **28.1** | 3.5 | 3.4 | 0.9 | 4.0 | 20.6 | 13.2 | 27.7 |
| dense-1m | 1.1 | 21.9 | 2.2 | 0.7 | 0.6 | 8.1 | 21.1 | 11.2 | **35.2** |
| escaped-1m | 1.1 | 22.0 | 10.8 | 0.7 | 0.6 | −1.0 | 8.5 | **53.8** | 14.4 |
| nested-1m | 0.8 | 17.8 | 1.4 | 0.5 | 0.0 | −0.4 | **31.9** | 9.6 | **39.8** |
| numeric-1m | 2.6 | 30.0 | 6.9 | 1.8 | 0.0 | 0.3 | 11.0 | 2.6 | **51.9** |

A negative policy term is the probe's code-layout floor: `geo-64k` has no
strings at all, so the sink's policy cannot run, and the P − NC difference is −2.1 µs
(−2.5%). On the small documents that floor is the resolution of the policy
column; on `dense-1m` the term is 138.9 µs and far outside it.

**The ablatable policy term is now a guard, not a scan — but a scan remains
elsewhere.** Every priority document —
`api-64k`, `config-16k`, `escaped-32k`, `unicode-32k`, `dense-1m`,
`escaped-1m`, and the other shapes — contains zero bytes equal to `0xB7` or
`0xBF`, so the measured prefilter sets `any_hi = 0` and the sink never scans a
source body for a noncharacter. That does not mean no body is scanned: the walk
scans every body the expander decodes, unconditionally, in the pass it already
makes for the surrogate rule (`kernel/json/tape_walk.c:245` at the measured
`74af3ba`, `:298` on this tree). That pass runs in P and NC alike and is counted
inside `core`, not in the policy term. What the P − NC difference measures is
therefore the sink's per-source-body `tw_policy` call and its early return —
8.0 µs over the held-out six (2.3%), 138.9 µs on `dense-1m` (8.1%, 1.3 ns per
source body) — plus the prefilter. On escaped documents whose bodies are all
decoded the sink's policy cannot run at all, so the −17.2 µs on `escaped-1m` is
the ablation's code-layout effect, with the sign the string-free documents also
show; the walk's decoded-body scan is still there, and no bracket in this probe
separates its cost. The prefilter itself is 2.1 µs held-out (0.6%) and 10.9 µs
on `dense-1m` (0.6%).

The scan run by both the sink path and the walk's decoded-body pass is the one
`JsonTapeBodyScan.lean` transcribes and proves against the policy reading
(`twBodyScan_nonchar_iff`, `twBodyScan_surrogate_iff`, `JsonTapeBodyScan.lean:984,993`);
the compiled loop's equality to that transcription is owed
(`JsonTapeWalkRefine.lean:286-294`). The three contract sentences are
`docs/json-proof-obligations.md`.

## Held-out aggregates

Six held-out documents, equal weight, sum of the six P calls = 342.2 µs:

| term | sum µs | share |
|---|---:|---:|
| walk core | **121.12** | **35.4%** |
| stage 1 (masks + entry stream + escape list) | 83.19 | 24.3% |
| record emission (gap + stores) | 60.64 | 17.7% |
| expander (classify and decode bodies) | 54.91 | 16.0% |
| noncharacter policy: the sink's per-source-body guard | 8.01 | 2.3% |
| noncharacter policy: document prefilter | 2.08 | 0.6% |
| UTF-8 | 4.90 | 1.4% |
| padded copy | 3.15 | 0.9% |
| both allocations, tape buffer, header | 1.02 | 0.3% |
| residual | 3.04 | 0.9% |

The walk is 246.8 µs of the 342.2 (72.1%), partitioned as core 121.1 +
record 60.6 + expander 54.9 + policy 10.1; the decoded-body scan sits inside
`core`, because the walk makes it and neither REC nor P − NC removes it. The
escape list is 11.68 µs (3.4%) *inside* stage 1, not in addition to it.

**The largest single term over the held-out set is the walk's per-event core:
121.1 µs of 342.2 µs (35.4%).**

## The current worst documents

| document | total µs | largest term | share | second | share |
|---|---:|---|---:|---|---:|
| unicode-32k | 34.3 | stage 1 | 28.1% | walk core | 27.7% |
| dense-1m | 1712.5 | walk core | 35.2% | stage 1 | 21.9% |
| escaped-32k | 45.0 | expander | 40.9% | stage 1 | 21.3% |
| config-16k | 19.6 | walk core | 30.4% | stage 1 | 26.2% |

- **`dense-1m`**, the largest document, is core-first by a clear margin:
  603.0 µs of 1712.5 (35.2%), then stage 1 375.0 (21.9%), record 361.3 (21.1%),
  expander 191.9 (11.2%), and the policy guard 138.9 (8.1%).
- **`unicode-32k`** is the only priority document where stage 1 is first, and it
  is first by 0.4 percentage points — 9.645 µs against the core's 9.509. The
  round-to-round spread of P's total on this document is 0.2%, and the two terms
  differ by 0.4% of the call, so the probe does not separate them; treat them as
  tied.
- **`escaped-32k`** is expander-first at 18.42 µs (40.9%). This is the certified
  `s2_string_body` path, not a scan the parser added: 608 of its 2128 bodies are
  decoded, and the expander is what decodes them. Record emission is down to
  6.86 µs (15.2%) from 24.0 µs before the fix.
- **`config-16k`** is core-first at 5.95 µs (30.4%).

## Against simdjson, phase for phase

| document | A copy | B copy | A validate | B parse | A walk | B walk | copy × | validate × | walk × |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api-64k | 0.75 | 0.74 | 21.56 | 30.76 | 59.42 | 23.75 | 1.01 | 0.70 | 2.50 |
| config-16k | 0.21 | 0.22 | 5.38 | 6.83 | 13.80 | 4.56 | 0.93 | 0.79 | 3.03 |
| escaped-32k | 0.38 | 0.39 | 9.98 | 13.14 | 34.41 | 5.11 | 0.99 | 0.76 | 6.74 |
| geo-64k | 0.72 | 0.73 | 19.83 | 60.65 | 63.14 | 21.08 | 0.98 | 0.33 | 3.00 |
| log-64k | 0.71 | 0.73 | 20.52 | 33.07 | 53.20 | 11.99 | 0.97 | 0.62 | 4.44 |
| unicode-32k | 0.39 | 0.38 | 10.83 | 11.81 | 22.77 | 6.84 | 1.03 | 0.92 | 3.33 |
| dense-1m | 19.25 | 19.69 | 387.63 | 562.14 | 1305.89 | 478.19 | 0.98 | 0.69 | 2.73 |
| escaped-1m | 18.64 | 19.80 | 399.33 | 950.33 | 1343.17 | 148.57 | 0.94 | 0.42 | 9.04 |
| nested-1m | 21.30 | 20.00 | 490.54 | 1231.06 | 2171.80 | 2700.86 | 1.07 | 0.40 | 0.80 |
| numeric-1m | 18.65 | 19.72 | 226.46 | 2431.79 | 468.26 | 81.94 | 0.95 | 0.09 | 5.71 |

Staging and validation are unchanged conclusions: A's copy is the same operation
at the same speed as B's, and A's proved validate beats simdjson's parse on
every document. The walk is the whole ratio, and within it the core is what no
longer has a scan to delete.

## What this changes

- **The next target is the walk core, at 35.4% of the held-out call (121.1 µs
  of 342.2) and 35.2% of `dense-1m` (603.0 µs of 1712.5).** It is a structural
  cost: 3.24 ns per event (8.7 cycles) of grammar dispatch, depth and token
  checks, and body hand-off. There is no redundant scan of that size left to
  remove. A further constant-factor change — the policy guard is the only
  per-event check still removable — cannot close a 3.3× gap.
- **The policy guard is a measured 2.3% held-out and 8.1% on `dense-1m`.** It
  is the same kind of change as the sink selection the probe already uses: pick
  a policy-free sink once per call when `any_hi` is 0, instead of testing it per
  body. It is worth 8.0 µs held-out, so it is listed, not recommended as the
  next attack. The walk's decoded-body scan is not in this term and is not
  removed by a sink choice; it is the surrogate pass.
- **Record emission is stores, not a re-scan.** At 0.8–2.7 ns per event across
  the documents, with the separators a byte or two from the last stop, the term
  is the packed-record write and the call path; carrying the separator's offset
  through the walk would remove the gap loop but not the store.
- **The expander is the escaped documents' cost and it is certified.** 40.9% of
  `escaped-32k` and 53.8% of `escaped-1m`; it is `s2_string_body` decoding
  608 and 55 188 bodies. A change there is a change to a proved unit, not a
  dispatch fusion.
- **Do not touch staging, allocation, or the proved stage-1 units for speed.**
  Retention still moves a call by −0.6% to +0.9% (round range −2.0% to +2.0%)
  and faults are still 0 per call; A's validate is still 0.33–0.92× simdjson's
  parse.

## Inferences, labelled

- `core = REC.walk − expand`. The replay runs the expander over every key and
  string body in document order with the call's own window, escape list and
  scratch, but without the walk's per-body wrapper (the scratch bound, the span
  save/restore, the token count, the sink call). The wrapper is counted in
  `core`, so the expander's in-walk cost is at least the replay figure and
  `core` is the per-event remainder. **[INFERENCE]**
- The policy term is the sink's per-body guard because every measured document
  lacks `0xB7`/`0xBF` (counted directly over the documents, zero occurrences
  each), which sets `any_hi = 0` and makes the sink's source-body scan
  unreachable. The walk's decoded-body scan is not in the term: it runs on every
  decoded body regardless of `any_hi`, and `escaped-1m`'s 55 188 bodies all take
  that path. The residual scaling with the source-span body count — 6098 bodies
  on `api-64k` at 0.78 ns each, 104 856 on `dense-1m` at 1.33 ns each, zero
  source bodies on `escaped-1m` at −0.4% — supports the reading; the exact
  per-body cost is not separately bracketed. **[INFERENCE]**
- The split of record emission into the gap loop and the store is not separately
  measured. That the gap loop is small is read from the document shapes (a
  separator sits one to three bytes past the previous token) and from the
  per-event cost, not from a bracket. **[INFERENCE]**
- The ±4% band between P, BARE and the pair executable is attributed to the
  brackets' fences and to code layout; the phase shares, not the raw
  differences, are the report's unit. A P − NC difference below about 2.5% of a
  small document's call is inside that floor. **[INFERENCE]**
- The compiled sink's early return may be partially hoisted by the inliner; the
  1.3 ns per body on `dense-1m` is the observed upper bound of the guard's cost,
  not a cycle count of the test alone. **[INFERENCE]**

## Evidence and reproduction

`probes/bench/phase-diag/run-diag-postfix-01a21253-20261129/`:

- `analysis.txt` — the tables above, regenerated by
  `probes/bench/phase-diag/analyze.py`;
- `native-r{1..6}.tsv`, `simdjson-r{1..6}.tsv` — every treatment, every
  document, per-round medians over 21 samples, with per-treatment minor faults;
- `pair-r{1..6}.tsv` — the measured pair executable's own rows for the same
  rounds (arm order alternating by round);
- `diag-hashes.txt`, `probe-unit-objects.txt`, `measured-hashes.txt`,
  `measured-sources.txt`, `diag_tape.diff` — both builds and the whole
  diagnostic modification;
- `meta.txt`, `round-{1..6}-meta.txt` — host, load, steal, MHz per round;
- `nonchar-bytes.txt` — each document's length and its count of `0xB7`/`0xBF`
  bytes (zero for all ten), the fact the prefilter turns on;
- `shapes-emitted.txt` — the four 1 MiB shapes' sha256, equal to the gate's.

Rebuild and rerun from the repository root, with the measured archive and pair
executable already built by `structural-bench.sh` and `lake build`:

```bash
nix develop -c env CC=clang CXX=clang++ \
  bash probes/bench/phase-diag/run-diag.sh --build \
  --measured <tree with the measured archive> --pair <pair executable>
nix develop -c env CC=clang CXX=clang++ REPS=21 ROUNDS=6 \
  bash probes/bench/phase-diag/run-diag.sh --run \
  --corpus <corpus> --manifest <manifest.tsv> --expect <expect.tsv> \
  --pair <pair executable> --measured <tree with the measured archive>
```

The probe needs the corpus manifest `768dd008…` and the pair executable's
`--mode emit-shapes`.
