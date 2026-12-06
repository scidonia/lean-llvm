# First IR slice: build, score and walk cutpoint

**3 December 2026 · base `db2cda7` for the measured IR route, `bf65091` for the
walk checkpoint.** The IR-only build and the first optimized-walk cutpoint both
pass. The decision below is to continue on the pinned IR, not to switch to a
proof-friendly rewrite.

The re-certified release artifact is recorded in `docs/json-competitor-remeasure.md`
(new top section) and `docs/json-validate-only-obligation.md` §9. Its contract is
`nativeParserCorrect_IR` from `nativeRunObservableIR` under `nativeTapeRunBridge`; the
bridge and `NativeRunObservable` have no inhabitant, and the bridge carries the backend,
FFI, runtime and model-fidelity assumptions. The old C-built bundle at `649ec5b`
(`NativeRunTrust`, `NativeABI`, `CompiledWalkImplementsModel`,
`FlatValidateBodyArtifact`) and the residual C equalities are retired from the certified
path; a page that still presents them as its premises is stale until restated for the IR
route. This page is the first slice's
build-and-score record, not the release record: the archive and executable rows below
are that slice's values. The pinned-IR rebuild at sources `248b8d4` — capture
`20261206T061544Z-PUeeyL`, manifest `e93b7e58…` — reproduces this page's IR-built archive
`17988660…`, and the release executable linked from that archive is `0c7258e8…`; its
heldout gate scored simdjson at geomean 1.0509 with worst document 1.1905, recorded with
the artifact in `docs/json-competitor-remeasure.md`.

## IR-only build

The capture route is `probes/bench/native-tape-ir.sh`; it runs the scored lane
(`FLAT_VALIDATE=1 TAPE_BATCH=0`) through `native-tape.sh` and emits optimized IR
for every compile with the recipe's own flags and macros. The build mode refuses
C compilation and maps each object to its pinned module.

The script also carries the downstream `client` route used by
`tests/native-client/check.sh`: a clean external Lean client built through the
package path dependency, an archive-change relink, and one success and one
refusal through `parseBytesNativeTape`, with the link map asserted to name
`libnative_tape.a(tape_abi.o)`. The scored rows above are unchanged.

| item | value |
|---|---|
| capture | `20261203T123738Z-ZCCDL3` on the measurement host |
| manifest | `b4bc842c9b35b20124e8f3194647c526d16f84b09625c07668aa0ce9d29fcf43` |
| pinned modules | 13, with `sha256sum -c SHA256SUMS` OK |
| C-built archive | `7ed801002e252d0d248001b6da6fde996b57a67d9ed8cb2333ec9ebbc48e747d` |
| IR-built archive | `17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562` |
| IR compiles / C compiles | 13 / 0 |
| entry | `leanllvm_json_tape_native`, `T` in `tape_abi.o` |
| reachability | all 13 archive members; no unreachable member |
| symbol sets | same global and undefined sets per member; local-symbol differences only |

The archives are not byte-identical: 11 of 13 member hashes differ. Recompiling
the pinned `entry.ll` at `-O2` reproduces the C-built `entry.o`, so at least that
difference is the second `-O3` pass over already-optimized IR; the other
differences remain code generation and are not claimed away. The measured claim
is about the IR-built archive, not object equality.

## Score on the frozen corpus

Host: INTEL XEON PLATINUM 8581C, 8 vCPU, 62 GB, KVM, CPU 0, 21 reps, six rounds.
Corpus manifest `7f78a824…`; driver manifest `73a25a05…`. Both sessions emitted
216 heldout rows (6 rounds × 6 documents × 3 arms × 2 modes), 6 distinct
documents, 0 mismatches.

| comparator | aggregate (geomean) | worst document | verdict |
|---|---:|---:|---|
| C baseline | 1.0490 | `locales-24k` 1.2228 | reference |
| simdjson 5.0.5 (pair arm B) | **1.0589** | `locales-24k` 1.1922 | **pass** ≤1.10 / ≤1.25 |
| yyjson 0.13.0 (digest) | **0.9672** | `settings-12k` 1.1217 | **pass** ≤1.10 / ≤1.25 |
| IR candidate vs C baseline | **0.9961** | `settings-12k` 1.0167 | no regression |

The IR build has not lost the gate: both comparator aggregates and both worst
documents remain under the recorded thresholds. The four one-MiB shapes are
outside the six-document gate; `dense-1m` is the one shape where the IR build is
slower than C (1.0430), recorded for completeness.

The first measurement attempt used the frozen three-column manifest directly;
the pair's driver expects `file set shape target_bytes bytes sha256 records
max_depth`, so it selected no documents and emitted only shape rows. The run was
discarded. `probes/bench/flat/mkdriver.py` now produces the driver manifest from
the frozen one (re-checking bytes and sha256), and `endpoint-run.sh` fails on an
empty or incomplete heldout selection (commit `000ce76`).

## First optimized-walk cutpoint

Commit `bf650914cd` adds `LeanLLVM/JSON/Refinement/JsonTapeWalkStringCut.lean`
and the pinned fixture `probes/install/ir/tape-flat-walk-string-cut.ll`.

**Superseded 3 December 2026 by `docs/json-tape-walk-ir-result.md`.**  The later
checkpoint models the `switch` and proves the block-45 predecessor cutpoint over
a shared relation; the boundary bullets below that call the switch unmodelled
and next, and the decision list's first item, describe the tree at `bf65091`,
not the current one.

`stringValue_cutpoint` starts at block 160 of
`@leanllvm_json_walk_flat_nopol` (the quote case of the value switch) and proves
the three-block run 160 → 167 → 198:

- the IR reaches block 280 (`after_value`) with the record written;
- the model's `step_stringValue_cont` takes `.stringValue` to `.afterValue`,
  appends `recWord 10 p (close + 1)` and advances the entry index;
- the slice relation `SimAt` is re-established at the next cutpoint, with the
  record count and entry-index registers updated;
- the store writes exactly the eight bytes at the next record slot and leaves
  every byte outside them unchanged.

The module builds; the fixture parses to the stated AST under a `#guard`; the
axiom pins are `[propext, Classical.choice, Quot.sound]` (with `run167` at
`[propext, Quot.sound]`). There is no `sorry`, `admit` or `native_decide`.

Boundaries, recorded rather than hidden:

- the theorem starts at block 160; the block-45 switch that reaches it is the
  next cutpoint and is not modelled (the reader has no `switch` terminator);
- the whole pinned function still carries constructs outside the reader's
  fragment: `switch` terminators and call attribute-group references;
- the body validator call is not executed; the model's `walkBody … = .ok ()`
  is a premise, exactly as in `step_stringValue_cont`;
- no concrete `SimAt` inhabitant is constructed, so the hypothesis set's
  non-vacuity is not mechanically witnessed at this slice.

## Decision

Both first-dispatch results pass. Continue on the pinned `-O3` IR as the certified
target; do not introduce a proof-friendly rewrite yet. The next work is:

1. extend the reader/semantics for the `switch` terminators and the call
   attribute groups so the predecessor cutpoint can be stated;
2. compose the cutpoint lemmas block by block, then the staging and adapter
   layers;
3. prove termination and the observable bundle at the IR composition;
4. only if a proof slice exposes an unmodelled memory or intrinsic operation,
   isolate that feature rather than changing the measured code.
