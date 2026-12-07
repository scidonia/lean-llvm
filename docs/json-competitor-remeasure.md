# The IR-built release on the frozen corpus: artifact, theorem and gate

**6 December 2026 · sources at `248b8d4` · capture `20261206T061544Z-PUeeyL` · corpus
`remeasure-2026-12`, manifest `7f78a824…` · INTEL XEON PLATINUM 8581C, 8 vCPU (2 threads/core,
4 cores/socket, KVM), 62 GB.**

This page's primary record is the IR-built release at sources `248b8d4`: an archive built from the
pinned IR, an executable linked from that archive, and the frozen six-document gate re-run on it.
The C-built measurement at `649ec5b` is kept below as the labelled predecessor; its rows and
numbers are that revision's record and are not extended to the release. The frozen population is
`remeasure-2026-12`, not the historical ten, and its corpus section follows the history.

## The IR-built release (sources at 248b8d4)

### Artifact and build

| item | value |
|---|---|
| revision | sources at `248b8d4`; the capture records its own revision |
| capture | `20261206T061544Z-PUeeyL`, worker `lean-prover-01a2475b` |
| capture manifest | `e93b7e582df4db922d45d6a5dce7bd0742303ae04a83f71b5f8caac541350e33` |
| `SHA256SUMS` | `db75ecbba0122e8381da04c580c687992b9e242f065c551f304a6816028cff3d`, 15 entries, `sha256sum -c` OK |
| pinned modules | 13 |
| IR compiles / C compiles | 13 / 0 |
| IR-built archive | `17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562`, 235,632 bytes, 13 objects |
| C-built archive, for contrast | `7ed801002e252d0d248001b6da6fde996b57a67d9ed8cb2333ec9ebbc48e747d`, 232,456 bytes |
| executable | `leanllvm-json-structural-pair`, 3,915,056 bytes, `0c7258e82b39c2f6d16dd71040dd259ed325748e18eb883a0587383dfadab93b` |
| link command | `rm -f .lake/build/bin/leanllvm-json-structural-pair && lake build leanllvm-json-structural-pair`, with the IR archive in `.lake/build/native-tape/libnative_tape.a`; Lake does not treat `moreLinkArgs` as an input, so the stale binary is removed first and the link re-run |
| fold / entry | `foldWordLoop` at `0x24020`; entry symbol at `0x6d720` |
| adapter archive | `libll_simdjson_lean.a` `88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc` |
| `structural_ptr.o` | `ea8b4463083d995ff4b92df35198d5480d6cc988a318befe46c488a6c6951c69` |
| corpus manifest | `7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`, six documents, 208,896 bytes |
| driver manifest | `73a25a05014d60829b2085266b5ec7721f7ed8801d9e7987ad3af6613b305f9a` |
| compiler | clang 21.1.8; Lean 4.35.0 |
| host | INTEL XEON PLATINUM 8581C, 8 vCPU, 62 GB, KVM; one process per trial, `taskset -c 0` |
| pre-timing check | `CHECKSUM mode=check docs=6 agree=36 mismatch=0` |

The IR-only build compiled 13 IR modules and 0 C translation units in build mode. The entry
`leanllvm_json_tape_native` sits in `tape_abi.o`, and all 13 archive members are reachable. The
external undefined symbols are `__memcpy_chk __stack_chk_fail free lean_alloc_object
lean_dec_ref_cold lean_internal_panic_out_of_memory lean_notify_assert malloc memcpy memset`, and
the pinned IR names the intrinsics `ctlz.i64`, `ctpop.i32`/`ctpop.i64`, `cttz.i16`/`cttz.i32`/
`cttz.i64`, lifetime start/end, `memcpy`/`memset`, `trap`, `umax.i64`, `umin.i32`/`umin.i64`,
`usub.sat.v32i8`, `avx.ptestz.256`, `avx2.pshuf.b`, `bmi.pdep.64`, `pclmulqdq`, `sse2.pmadd.wd`
and `ssse3.pmadd.ub.sw.128`.

The IR-built archive is not byte-identical to the C-built one: 11 of 13 member hashes differ,
`s1_block.o` and `tape_abi.o` are byte-identical, the global and undefined symbol sets are
identical for every member, and the local-symbol sets differ in `escape.o`, `tape_native.o`,
`tape_flat_walk_nopol.o` and `tape_flat_walk_pol.o`. The IR-built archive hash `17988660…` equals
the 3 December first-slice value in `docs/json-tape-ir-g1-result.md`, so the pinned-IR rebuild
reproduces that archive. The measured claim is about this archive, not object equality.

### The theorem and the remaining premise

The release's entry contract is `NativeContract.NativeParserCorrect`, reached as
`nativeParserCorrect_IR` from `nativeRunObservableIR` under the single premise
`nativeTapeRunBridge`. `nativeTapeRunBridge` is a `Prop` definition with no inhabitant in the
tree, and `NativeRunObservable Limits.default` is itself uninhabited in this checkout. The bridge
is the only certified-path route to it; the retired `NativeRunTrust` bundle also implies it through
`nativeRunObservable_of_trust` (`JsonTapeNativeObservable.lean:124`), but neither premise is
inhabited. The one premise carries the pinned `.ll`'s translation to machine code, the
FFI binding of `leanllvm_json_tape_native` and the Lean↔C ABI, the runtime's allocation, libc and
intrinsic semantics, and the model-fidelity equation that the linked entry computes
`nativeTapeRunIR`. None of it is proved here. The contract's axiom pin is
`[propext, Classical.choice, Quot.sound]` and the bridge's is `[propext, Quot.sound]`. The measured
gate is behavioural evidence about the IR-built artifact over the frozen corpus and shapes; it is
not a proof of `nativeTapeRunBridge` and does not stand in for it.

### The heldout gate

Unit: nanoseconds per call. Per document, the columns are the median over the six round medians for
the A-native-tape arm (parse plus fold) and the B-simdjson arm (parse plus fold); the ratio column
is the median of the six round ratios, so it is not exactly the quotient of the medians beside it.

| document | A-native-tape ns | B-simdjson ns | A/B |
|---|---:|---:|---:|
| catalog-48k | 56,496 | 53,247 | 1.0691 |
| settings-12k | 15,981 | 15,284 | 1.0406 |
| escapes-24k | 19,427 | 17,682 | 1.1061 |
| coords-48k | 92,654 | 104,732 | 0.8863 |
| sessions-48k | 53,238 | 50,850 | 1.0370 |
| locales-24k | 24,010 | 20,439 | **1.1905** |

Heldout geomean **1.0509**; worst document `locales-24k` **1.1905**. The aggregate passes the
1.10 bar and the worst document passes the 1.25 per-workload ceiling.

| comparator | aggregate ours/comparator | worst document | verdict |
|---|---:|---:|---|
| simdjson 5.0.5 (pair arm B) | **1.0509** | `locales-24k` 1.1905 | **pass** ≤1.10 / ≤1.25 |
| yyjson 0.13.0 (digest) | not re-run on this artifact | — | no fresh pass claimed |

yyjson was not re-run on this artifact: its pinned source tarball is absent from the tree and the
store, and the measuring worker could not resolve the fetch host. The `0.9793` recorded at
`649ec5b` remains that predecessor's historical value and is labelled as such; no fresh yyjson
pass is claimed.

Outside the six-document gate, the same run recorded four one-MiB shapes (ours/comparator ns and
ratio): `dense-1m` 2,135,455/1,984,214, 1.0824; `escaped-1m` 1,505,505/1,667,030, 0.9024;
`nested-1m` 3,805,248/12,866,182, 0.2979; `numeric-1m` 1,063,818/4,357,674, 0.2433. Shape geomean
0.5158. These are not part of the six-document gate.

### Protocol and harness

Six rounds, each pairing the arms in alternating `STRUCTURAL_ORDER` ab/ba order, one process per
trial pinned with `taskset -c 0`, 21 timed repetitions per row, six documents and three arms by two
modes per document-round: 216 heldout rows (6 rounds × 6 documents × 3 arms × 2 modes) with 0
mismatches; across the run, 180 rows carry `agree=true` — the parse-plus-fold rows of the three
arms for six heldout and four shape documents over six rounds (108 heldout + 72 shape) — and no
row carries `false`. Steal was 0 on both the whole CPU
and CPU 0 in every round.

Harness note: `probes/bench/flat/endpoint-run.sh` aborted after the six rounds with "no heldout
rows", because its post-run selector reads field 2 as `set=heldout` while the pair's rows lead with
`run=r1`. The 216 heldout rows had been produced and were scored directly from the run output; the
script was not changed here.

## The C-built predecessor (`649ec5b`)

The material below is the C-built measurement at `649ec5b`; it is the predecessor of [the IR-built
release](lean-llvm-native-entry-release.md), not the release record.

**3 December 2026 · base `649ec5b` · worker `ns-utf8-01a21253` · corpus `remeasure-2026-12`,
manifest `7f78a824…` · INTEL XEON PLATINUM 8581C, 8 vCPU (2 threads/core, 4 cores/socket, KVM),
62 GB.**

This measures the frozen six-document population, not the historical ten. The candidate is the
native tape endpoint's validate-only lane at this
revision (`FLAT_VALIDATE=1`, entry `leanllvm_json_tape_flat`), linked into
`leanllvm-json-structural-pair`; both comparators were built on the same worker and measured in
the same sessions. The guard this revision adds is in `kernel/json/tape_flat.c`: when the
0xB7/0xBF prefilter hits, a whole-document `tw_body_scan` decides whether the source-span policy
is needed, and a document with no noncharacter takes the policy-free walk. The commit adds 8 lines
to `tape_flat.c` only; the walk, body scan and body check are unchanged. The guard is a policy
decision, not a tuning change; the measured movement between the pre-guard and guarded rows is
reported as observed.

### Verdict, scored separately per comparator

The bar is elapsed ours/comparator ≤ 1.10 on the geometric mean over the six documents. The gate
protocol's 1.25 per-workload ceiling is reported beside it: the protocol defines it over its
priority workloads, and this population declares all six documents as its workloads, so a document
above the ceiling is reported and never dropped.

| comparator | aggregate ours/comparator | worst document | verdict |
|---|---:|---:|---|
| simdjson 5.0.5 (digest) | **1.0556** | `locales-24k` 1.2161 | **pass** |
| yyjson 0.13.0 (digest) | **0.9793** | `settings-12k` 1.1095 | **pass** |

Both aggregates are under the bar: 1.0556 is 0.0444 under it and 0.9793 is 0.1207 under it. The
per-document ceiling is met too, at `locales-24k` 1.2161 against simdjson and `settings-12k` 1.1095
against yyjson, both under 1.25. Removing the worst document would leave 1.0262 on simdjson and
0.9551 on yyjson, but the gate counts every document.

### Per document

Unit: nanoseconds per call, the median of 21 timed repetitions on CPU 0. The rows are the pair's
`A-native-tape` arm (shipped `summaryOfTape`, reuse none) for ours, simdjson's
`parse-plus-digest` row, and yyjson's `digest` row. The `ns` columns are the median of the twelve
per-row medians. Each ratio is the gate's statistic — that round's paired ratio, the median over
the session's six rounds, and for the combined figure the median over all twelve round ratios — so
a ratio is not exactly the quotient of the two medians beside it.

| document | ours ns | simdjson ns | ours/simdjson | yyjson ns | ours/yyjson |
|---|---:|---:|---:|---:|---:|
| catalog-48k | 54,404 | 51,767 | 1.0555 | 57,689 | 0.9419 |
| settings-12k | 15,349 | 15,032 | 1.0327 | 13,812 | 1.1095 |
| escapes-24k | 19,224 | 17,716 | 1.0994 | 18,613 | 1.0322 |
| coords-48k | 90,732 | 100,612 | 0.9093 | 91,795 | 0.9936 |
| sessions-48k | 50,931 | 48,821 | 1.0442 | 55,802 | 0.9130 |
| locales-24k | 24,337 | 20,167 | **1.2161** | 27,052 | 0.9013 |

**Losses.** Against simdjson, five of six documents are above 1: `locales-24k` (1.2161),
`escapes-24k` (1.0994), `catalog-48k` (1.0555), `sessions-48k` (1.0442), `settings-12k` (1.0327);
`coords-48k` (0.9093) is the one win. Against yyjson, `settings-12k` (1.1095) and `escapes-24k`
(1.0322) lose; `coords-48k` (0.9936), `catalog-48k` (0.9419), `sessions-48k` (0.9130) and
`locales-24k` (0.9013) win.

**Repeatability.** Two six-round sessions on the same host, actor order alternating each round:

| session | ours/simdjson | ours/yyjson |
|---|---:|---:|
| run 1 | 1.0473 | 0.9802 |
| run 2 | 1.0613 | 0.9777 |
| combined | **1.0556** | **0.9793** |

Steal was 0 on both the whole CPU and CPU 0 in every round of both sessions; the 1-minute load
average at each round start was 0.08–0.19. Per-session per-document round-ratio spreads (max/min)
are simdjson 1.026–1.156 and yyjson 1.018–1.191. Across the twelve round ratios, `locales-24k`
against simdjson ranges 1.167–1.305 (one round above 1.25; the gate statistic is the combined
1.2161), and `escapes-24k` against simdjson 1.041–1.144.

### Artifacts and build

| item | value |
|---|---|
| revision | `649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a` |
| lane | `FLAT_VALIDATE=1` — validate-only, padded base; build reports `flat_validate=1 lane=default-lane` |
| compiler | clang 21.1.8; Lean 4.35.0 |
| kernel flags | `-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I <repo>/kernel/json` |
| `tape_flat.o` | `21d03fc4c0b8be8183a7b94721cd7adde7fa958fb8a3d6ab487069a39745f00b` |
| `tape_flat_walk_nopol.o` | `f5572c6c7ba6b813a498e6a969895451a1cef30ce0be1060d3475c634d9fa950` |
| `tape_flat_walk_pol.o` | `f215a8ebac77fe24540517a4356f5178dd72f81e589b1e28a2fc7cf3967005c9` |
| `tape_flat_walk_empty.o` | `716fd03fe0092c8d00d40fc35621cf1cf089762e51a4ddc77d29fd3bd836d25a` |
| `tape_abi.o` | `bb56cbfd3f29a44b23e8a7b6834f064a3cb9e609002ce8e578960b4ea00e61cf` |
| `tape_native.o` | `ddc7de9cacad0c4c28d1a1d244cd1508241d3e57c1b7e5e3b5f7fe24364767a4` |
| native archive | `7ed801002e252d0d248001b6da6fde996b57a67d9ed8cb2333ec9ebbc48e747d`, 232,456 bytes, 13 objects |
| executable | `leanllvm-json-structural-pair`, 3,919,248 bytes, `5f2d531690e38ad64e87dacd66032f87788e940c8c7d21fb05e07933808fb901` |
| simdjson | 5.0.5; `digest-bench` `8ba5775a090cfbb57f582a141b43c35d48bbb96670363cdb0805aa38cdea2684`; summary object `f5feda34ec5d083445fd7cce1e282984e4466b276498fc9ac875cfb280f3b6bd`; adapter archive `88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc` |
| yyjson | 0.13.0, tarball `34e0f62a2bc11ab20d601e8ca1cc2b2079503aa45119a19133d89d19b94a0fae`; `yyjson-arm` `5c28f8785705bdce8c8e10dcb80289a17e4dd81ba5deb12c9ca16d05866e9ba0`, 133,520 bytes; `yyjson.o` `5214768a5386a0824bf31e5df5aef2bde2513c6172d6de1ee7c877fed720fe9c`; `yyjson_arm.o` `7f89d8b0c951adf9a783b996e7721d2a0dbfd80b60def3514c9fd40b9a4b0686` |
| corpus manifest | `7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`, six documents, 208,896 bytes |
| driver manifest | `653c6861dc37cd95a7595c2eeef4e0e923a8890e50019b6cda9196ed539f6705` |
| corpus oracle manifest | `199811ee89bb13065e812d46c8fc15f5fb8769feac92b4947c6966ad548bd941` |
| twins oracle manifest | `ce65136f7662c465e2aa6e15716f99179e85156e07b3b94c18b9da1eaaa1c354` |

```bash
nix develop -c bash probes/bench/flat/endpoint-build.sh          # archive, adapter, pair, digest-bench
CC=clang bash probes/bench/yyjson/build.sh --out DIR             # yyjson-arm from the pinned tarball
nix develop -c bash probes/bench/heldout/run.sh --out CORPUS      # verify then materialise
```

The pair executable is the measured object; its `A-native-tape` arm is
`leanllvm_json_tape_flat` with the shipped `summaryOfTape`, reuse none.

### The gate, before any timing

The corpus was generated twice by `run.sh` and compared byte for byte, then verified against the
frozen table: `manifest_sha256=7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd`,
six documents, 208,896 bytes. The `(count, digest)` pairs are the output of an independent Python
tree walk over the parsed document, not of any measured arm; all three actors then agreed with it
on all six documents before a single timed call:

| document | count | digest |
|---|---:|---|
| catalog-48k | 6,495 | `0x024aa277a9c43b59` |
| settings-12k | 2,121 | `0xde7c4cf3dfd0aeb2` |
| escapes-24k | 1,282 | `0x078487b96ccf8b65` |
| coords-48k | 8,466 | `0x55e017c8c6ec78b5` |
| sessions-48k | 6,158 | `0x34694a5aeddba805` |
| locales-24k | 2,450 | `0xb3066c0b78afd75f` |

The pair's check reported `CHECKSUM mode=check docs=6 agree=36 mismatch=0`; the twins check
reported `docs=7 agree=42 mismatch=0`; the simdjson gate compared all six rows with 0 mismatches,
and yyjson's `--verify-only` exited 0 after listing the six rows against a manifest carrying the
oracle digests. After timing, the `(count, digest)` pair embedded in all 216 timed rows (two
sessions × six rounds × six documents × three actors) was re-checked against the oracle:
0 mismatches. Matched observable work is therefore parse plus the shared FNV-1a tag fold on all
three actors, with the boundaries each arm already records: ours allocates a tape per call,
simdjson retains its parser and padded buffer, yyjson frees its document outside the `digest`
clock.

Two controls pin the guard. A `locales-24k` twin carrying one real U+FDD0 noncharacter is refused
by the committed producer and by the guarded lane identically: `status=1 reason=9 offset=52
count=0 digest=7ecbf74019b8f8f9`. A twin with one U+00B7 and no noncharacter moves `anyhi` from 1
to 0 under the guard while `status=0 count=4591 digest=757ab66618aa929b` is unchanged; the corpus
`locales-24k` behaves the same, and the 18 checked arms agree on that twin. `locales-24k` has
45×0xB7 and 56×0xBF bytes, 7,017 non-ASCII bytes and no noncharacter; the other five documents
have no 0xB7/0xBF and no noncharacter.

### What this does not claim

- It is not the historical population: the six `heldout/` documents and four one-MiB shapes are
  not regenerated or timed here, and no ratio is built for them.
- It does not claim an unconditional certification. The `649ec5b` certification recorded
  here was conditional on `NativeABI`, `CompiledWalkImplementsModel` and
  `FlatValidateBodyArtifact`; that C-built route is superseded, and those names are retired
  from the certified path. The release is the IR-built artifact, certified by
  `nativeParserCorrect_IR` under `nativeTapeRunBridge` (the bridge and `NativeRunObservable`
  are uninhabited, and the bridge carries the backend, FFI, runtime and model-fidelity
  assumptions), recorded at the top of this page and in
  `docs/json-validate-only-obligation.md` §9. A page that still presents the old bundle or
  the residual C equalities as the certified path's premises is stale until restated for
  the IR route.

## Pre-guard history (`736fa4a`)

The material in this section is the earlier run at `736fa4a`, before the noncharacter guard. It is
not the guarded lane and not current; it is kept as that run's record.

### Verdict, scored separately per comparator

The bar is elapsed ours/comparator ≤ 1.10 on the geometric mean over the six documents. The gate
protocol's 1.25 per-workload ceiling is reported beside it: the protocol defines it over its
priority workloads, and this population declares all six documents as its workloads, so a document
above the ceiling is reported and never dropped.

| comparator | aggregate ours/comparator | worst document | verdict |
|---|---:|---:|---|
| simdjson 5.0.5 (digest) | **1.162** | `locales-24k` 2.085 | **miss** |
| yyjson 0.13.0 (digest) | **1.079** | `locales-24k` 1.572 | aggregate pass, 1.25 ceiling missed |

The simdjson aggregate exceeds the bar by 5.6%, and five of six documents are above 1. Removing
`locales-24k` from the geomean would leave 1.034 on simdjson and 1.000 on yyjson, but the gate
counts every document, and `locales-24k` is 2.085 against simdjson and 1.572 against yyjson.

### Per document

Unit: nanoseconds per call, the median of 21 timed repetitions on CPU 0. The rows are the pair's
`A-native-tape` arm (shipped `summaryOfTape`, reuse none) for ours, simdjson's
`parse-plus-digest` row, and yyjson's `digest` row. The `ns` columns are the median of the two
sessions' per-document six-round medians. Each ratio is the gate's statistic — that round's paired
ratio, the median over the session's six rounds, and for the combined figure the median over all
twelve round ratios — so a ratio is not exactly the quotient of the two medians beside it.

| document | ours ns | simdjson ns | ours/simdjson | yyjson ns | ours/yyjson |
|---|---:|---:|---:|---:|---:|
| catalog-48k | 53,294 | 51,124 | 1.052 | 56,420 | 0.952 |
| settings-12k | 15,227 | 14,471 | 1.045 | 13,750 | 1.107 |
| escapes-24k | 19,219 | 17,069 | 1.137 | 18,394 | 1.044 |
| coords-48k | 88,852 | 98,186 | 0.906 | 91,541 | 0.979 |
| sessions-48k | 50,334 | 48,179 | 1.042 | 54,123 | 0.930 |
| locales-24k | 41,313 | 19,614 | **2.085** | 26,246 | **1.572** |

**Losses.** Against simdjson, five of six documents are above 1: `locales-24k` (2.085),
`escapes-24k` (1.137), `catalog-48k` (1.052), `settings-12k` (1.045), `sessions-48k` (1.042);
`coords-48k` (0.906) is the one win. Against yyjson, `locales-24k` (1.572), `settings-12k`
(1.107) and `escapes-24k` (1.044) lose; `catalog-48k` (0.952), `sessions-48k` (0.930) and
`coords-48k` (0.979) win. Against yyjson the wins and losses nearly cancel outside
`locales-24k`; against simdjson they do not.

**Repeatability.** Two six-round sessions on the same host, actor order alternating each round:

| session | ours/simdjson | ours/yyjson |
|---|---:|---:|
| run 1 | 1.1674 | 1.0874 |
| run 2 | 1.1582 | 1.0705 |
| combined | **1.1619** | **1.0786** |

Steal was 0 on both the whole CPU and CPU 0 in every round of both sessions; the 1-minute load
average at each round start was 0.22–0.28 (the 5- and 15-minute averages were 1.20–1.23 and
4.73–4.78, carried in from before the run). Per-session per-document round-ratio spreads (max/min)
are 1.03–1.25. Across the twelve round ratios, `locales-24k` against simdjson ranges 1.963–2.217,
and `escapes-24k` against simdjson 1.045–1.198. The two session aggregates agree to 0.8% and 1.6%
on simdjson and yyjson.

### Artifacts and build

| item | value |
|---|---|
| revision | `736fa4a3006b2d83bf6e27539ef3c2f78203e792` |
| lane | `FLAT_VALIDATE=1` — validate-only, padded base, `endpoint-build.sh` prints `lane=default-lane` |
| kernel flags | `-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I <repo>/kernel/json` |
| walk defines | `-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1 -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1 -DFLAT_RUNTIME_NOESC=0` |
| adapter flags | `-march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden` |
| `tape_flat.o` | `baffd2967b2103a992e3ce16791ca7aa32d21ce4eab45410aadedabdd45c94f5` |
| `tape_flat_walk_nopol.o` | `f5572c6c7ba6b813a498e6a969895451a1cef30ce0be1060d3475c634d9fa950` |
| `tape_flat_walk_pol.o` | `f215a8ebac77fe24540517a4356f5178dd72f81e589b1e28a2fc7cf3967005c9` |
| `tape_flat_walk_empty.o` | `716fd03fe0092c8d00d40fc35621cf1cf089762e51a4ddc77d29fd3bd836d25a` |
| `tape_abi.o` | `bb56cbfd3f29a44b23e8a7b6834f064a3cb9e609002ce8e578960b4ea00e61cf` |
| `tape_native.o` | `ddc7de9cacad0c4c28d1a1d244cd1508241d3e57c1b7e5e3b5f7fe24364767a4` |
| native archive | `dae46dc07964891d062f6330aeb0eb360b4fe53edfba9657d7c178a348a086a0` |
| executable | `leanllvm-json-structural-pair`, 3,919,248 bytes, `45f91dde34821b7663546d3d4a47ae2055ecd0690002464e4cb74a53c5890334` |
| fold placement | `foldWordLoop` at `0x24020`, pinned phase `0x20` |
| simdjson | 5.0.5, dispatched `icelake` (AVX-512); `digest-bench` `671579040aaec06beeb60ddf941c1447a3a385641fa1bb19cb9f7d17ca0e3a50`; summary object `f5feda34ec5d083445fd7cce1e282984e4466b276498fc9ac875cfb280f3b6bd`; adapter archive `88e89139caa9ca3c3f006dba41f182fd0ecf7e05a1a2eddc3505435cfd2d11bc` |
| yyjson | 0.13.0, tarball `34e0f62a2bc11ab20d601e8ca1cc2b2079503aa45119a19133d89d19b94a0fae`, `yyjson.c` `d2d58ef0a3b2267862dc363832c4f3185fd375aea933d5d3419d1a940d6ece2e`; `yyjson-arm` `ecc43fc9ca694a09d9484d1c76099f442962017ca03b8d1fe43d8c17983dbd78`, flags `-O3 -DNDEBUG -Wall -Wextra -Werror -flto` |
| compilers | clang/clang++ 21.1.8 for the C kernel and the C++ objects (simdjson adapter, Lean shim); Lean 4.35.0 toolchain; adapter cflags from `leanc --print-cflags` |

After the timed sessions the endpoint build was re-run; its output names the same archive, pair,
`digest-bench` and adapter-archive values as the table above, which were recorded from the first
build, so the measured artifact did not change and the timing was not repeated.

`endpoint-build.sh` names the simdjson 5.0.5 dev and lib store paths literally. Both must be
realised on the measuring host; the dev output was absent on this worker and was substituted from
the same pinned derivation, which is why the table records that path's hash.

### What this does not claim

- It is not the historical population: the six `heldout/` documents and four one-MiB shapes are
  not regenerated or timed here, and no ratio is built for them.
- It does not certify the lane. The body check's C refinement is proved at this revision, but the
  emitted-level relation (`FlatValidateBodyArtifact`) was established outside Lean; that premise
  belongs to the superseded C-built route and is retired from the certified path. The certified
  route in `docs/contract.md` §7.15 remains `leanllvm_json_pipeline`; see
  `docs/json-validate-only-obligation.md`.
- A pass against one comparator is not "competitive" against both: the simdjson bar is missed,
  and `locales-24k` misses the 1.25 per-workload ceiling against both comparators.

## History

The sections below measured earlier trees over different corpora. Their ratios stay those of the
tree and corpus each names and are not extended to the population above.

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

## The population: corpus `remeasure-2026-12`, frozen and measured

**3 December 2026 · frozen at base `212ecb4` · first measured at `649ec5b` · corpus `remeasure-2026-12`.**

The two sections above are **history**: the `f01a4a0` section measured the tree over the committed
flat corpus (`890bda80…`), and the `736fa4a` section is the earlier run's record. Their ratios stay
those of the tree and corpus each names; none of them is extended to the population measured at the
top of this page.

The population measured at the top of this page — by the IR-built release, and earlier by its
C-built predecessor — is frozen. It is named `remeasure-2026-12` and
generated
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

`run.sh` and `gen.py` are the corpus commit's scripts (`aa7293f`, made executable in `fc530f3`).
This page describes what they do; it does not pin a separate behaviour contract for the scripts.
The acceptance check a re-run relies on is the frozen manifest below: a directory is this corpus
only if `gen.py --verify DIR` prints `VERIFIED` with `manifest_sha256=7f78a824…`.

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

## Re-running the measurement

The rows for this population are in the section at the top of this page, taken by the IR-built
release at sources `248b8d4` (and earlier at `649ec5b` for its C-built predecessor) with the
artifacts and hashes recorded there, under the gate protocol in
`docs/json-competitive-gate.md`. The corpus bytes are not tracked: materialise them with
`probes/bench/heldout/run.sh --out DIR`, the committed script described above (`aa7293f`). The
acceptance check for a materialised directory is `gen.py --verify DIR` naming the frozen manifest
`7f78a824…`; this page does not pin a separate contract for the script's own checks. A different
corpus, a different host class, or a changed binary needs its own rows; the values in
this page are not transportable, and the historical values above are not re-used.

The `(count, digest)` oracle for the six documents is derivable with
`probes/bench/structural-oracle.py` (or any independent tree walk using the tag and fold contract
in `docs/json-cross-library-corpus.md`); the pairs are listed in the top section. A re-run must
reproduce them before any timed call, as this one did.
