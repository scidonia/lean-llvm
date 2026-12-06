# lean-llvm

Lean 4 development of a certified LLVM transformation and refinement framework.
`DESIGN.md` states the refinement relation and the modelling choices; this file
records how to build and what a change must prove.

## Toolchain

Lean `v4.35.0` and LLVM tools come from the flake.  Run every toolchain
command through the dev shell so the environment belongs to this checkout:

```bash
nix develop -c lake build
nix develop -c lake build LeanLLVMTest
nix develop -c lake exe leanllvm tests/constfold.ll
```

`llvm-as`, `llvm-dis`, `opt`, `llc` and `clang` are provided by the shell.

`CC` is `leanc`, exported by the shell's `shellHook`.  Lake compiles emitted C
and links Lean executables with `$CC`; the image exports `CC=gcc`, and the
recorded failure is a gcc link of an executable whose closure pulls a
`libLeanExport.a` member: the link scans that archive after its only `-lLean`
group, so the member's references to `lean_initialize`,
`runtime_initialize_Lean` and the `l_Lean_*` symbols stay undefined.  `leanc`
is the toolchain's own driver.  A route that overrides `CC` names `leanc`
itself, and `probes/abi/build.sh` refuses any other compiler with this reason
and records the compiler it built with.

Run Lean and Lake under a **memory ceiling**, so a runaway elaboration dies
inside its own cgroup instead of taking the session or the machine with it:

```bash
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=4G --quiet \
  nix develop -c lake build
```

The ceiling is per invocation and inherited by everything the shell starts.
A build killed by it is a signal that the file it was elaborating needs
splitting or its `maxHeartbeats` raising — not a reason to run the same
command without the ceiling.  The figure is a headroom decision, not a target:
a single module's elaboration on this host has been measured above 6 GB, so
the ceiling sits at 12 GB rather than at the smallest value that works.

A proof search whose memory is uncertain — an unbounded `simp`, a large
`decide`, a reflection tactic — runs on a separate machine rather than on the
development host, and every local invocation still carries the ceiling.

### Remote worker sizing

Choose the worker in this order; each step removes a degree of freedom the next
would otherwise absorb, and the figures below decide only the shape.

1. **Architecture.** x86-64 unless the work is an aarch64 build.  Store paths
   are architecture-specific, so this host's x86-64 closure cannot run on an
   Arm worker, and an Arm worker cannot use the local store.
2. **Image.** The project's precompiled family for that architecture, with
   `--disk-gb 50` (below), unless the ref is far from the bake — then a plain
   image plus the transfer recipe in `probes/remote-build/README.md`.
3. **Request and placement.** Ask for `--cores` and `--memory-gb` from the work
   (the figures below), and let `create` choose the machine type and zone by
   the estimated **cost of the work**: hourly rate times the family's measured
   seconds for the reference build (`scripts/gcloud-speed.ts` in omp-tools),
   compared across every shape a covered zone offers.  The cheap hour is not
   the instrument — a family that builds faster can cost less per build at a
   higher hourly rate.  `plan` prints the shape, rate and per-build cost
   without spending.  The image's storage region is not a tiebreak: a worker
   placed elsewhere streams the image at create time, and a cross-region spawn
   measured the same order as an in-region one (timings in
   `probes/remote-build/README.md`).  Pass `--idle-minutes` with the gap the
   session expects to wait: the estimate becomes `hourly × (build + idle)`, and
   idle is billed at the rate.  Only a machine-independent duration moves the
   ranking — a utilisation ratio multiplies every candidate equally and cancels
   — and a gap of minutes can favour the slow-build, cheap-hour family over the
   quick build.
4. **Capacity.** Spot by default; `--ondemand` only for a run with no
   checkpoint to return to.
5. **Lease and teardown.** Size the lease from the expected wall clock, and
   delete at the work-item boundary: an idle machine bills at its rate, so a
   gap of minutes is cheaper to cross by deleting and recreating from the image
   than by holding it.

The RAM, disk and vCPU figures below are what the request must carry, and the
cost model cannot see them: 16 GB for a lane and 64 GB for the full target stay
requirements even where a smaller shape would price lower.

A worker is sized from a measured build peak, not from idle use.  On
2026-11-19 an 8-vCPU `e2-highmem-8` worker used ~1.4 GB idle, and the
largest leaf module then in the tree (`JsonStage2WalkScopeClassAB`, 81 KB)
peaked at ~1.9 GB over a 15 s elaboration; the 6 GB single-module figure
above predates the module splits and is not the current sizing signal.  The
full default target's peak is the number that decides the shape: on
2026-11-20 it peaked at **27,867 MB** over 1,888 s and 2,227 jobs on
`e3f8f2e`, so the full build takes **64 GB** (32 GB leaves ~4 GB headroom).

- RAM: 64 GB for a worker that runs the full default target; 16 GB is enough
  for a single-module proof lane, whose largest leaf peaks under 2 GB.
- Disk: 50 GB is the precompiled images' boot disk, and a worker booted from
  one must request at least that; 40 GB for a plain worker (11 GiB package
  closure, repository, builds, slack).
- vCPU: 8 for lane concurrency; 4 for a single cone.

Measure with `probes/remote-build/measure-peak.sh` on a worker, running the
**full default target**, not one module.  Record the date, tree, command,
peak and chosen shape in `probes/remote-build/README.md`, and re-measure when
a module split or merge changes the largest leaf materially, when the Lean or
mathlib pin moves, or when a milestone closes.

The default targets are the `leanllvm` executable, the `ITree` library and the
`LeanLLVMTest` library, so `lake build` covers `LeanLLVM` (through the
executable), the generic tree library, and every pin in `LeanLLVMTest/`.  The
generic library depends on `leanprover-community/mathlib4` at the revision
pinned in `lakefile.toml`, which is tag `v4.35.0`.  The shell supplies mathlib
and every library it requires prebuilt from nixpkgs' `leanPackages` set, and its
`lake` wrapper passes `--packages` overrides that resolve them all to a writable
copy of those packages under `${XDG_CACHE_HOME:-$HOME/.cache}/lean-llvm/packages`,
so a checkout elaborates only this project's modules: no git fetch, no mathlib
elaboration, and no `.lake/packages`.  The copy is what makes linking work: Lake
writes the C objects it needs for an executable into each dependency package's
own `.lake/build/ir`, and a package taken straight from the read-only store
cannot receive them.  It is made once per user with `cp -r --reflink=auto` and
reused while the store path is unchanged: a stamp per copy is written beside
the copies and kept across invocations, so a second invocation copies nothing,
and `tests/lake-cache-stamps.sh` checks both the copy and the no-copy case.  A
fresh cache costs the copy plus the compilation of the objects for the modules
an executable actually imports.
`packages.<system>.lake` is that wrapper on its own, for a consumer such as a
machine image that needs the same resolution without the shell.  The mathlib
revision, `lean-toolchain` and the flake's `leanPackages` are one unit: moving
one needs the other two to match.  `pkgs.lean4` is not interchangeable with
`leanPackages.lean4` — only the latter's Lake accepts a `/nix/store` package
directory as up to date — and nixpkgs' mathlib is at `v4.35.0`, so a mathlib
revision that is not that tag has to be built, not substituted.

### Two attempts on a hard proof

For a proof milestone that is materially uncertain, two independent attempts on
separate workers can be cheaper than one: an attempt that stalls is replaced,
and the milestone keeps moving instead of waiting on it.  Keep the goal and the
statement fixed across both.  When one attempt stalls, start the fresh one from
the target and the stuck state — the definitions, the pinned body and what the
first attempt established — rather than from the same context.  The price is
double worker cost for the duration, so reserve it for a milestone that is
uncertain or has already stalled once.  The first completed proof is kept; the
other attempt is stopped at once; its findings are folded in or dropped.

Each attempt writes its own module or file, not a shared one, and each green
checkpoint is committed as it lands rather than held until the finished proof.
A predicate or shared statement is not raced: one attempt owns it and the other
rebases.  The first complete proof's module becomes the canonical module; the
other attempt's module or branch is removed, and duplicate declarations are
never imported together.

Each green checkpoint is committed and announced to the other attempts with the
declaration names read from the committed module and its file and line, so a
blocked attempt imports it instead of re-proving it; a name seen only in a
scratch file or in an agent's report is not a checkpoint.  A wide or stalled
goal is split into independent lemmas before another whole-proof attempt is
added: acceleration tracks independent sub-goals, not lane count.  A statement
that reads from a body state binds every cell the invariant or the exit word
carries, read from that field list rather than from the block text; and a
pointwise predicate does not carry a list's length, nor a congruence its width,
so a statement that mentions a length or compares `ofNat` values carries that
fact as its own hypothesis.  Measure a
lane's wall clock against the serial estimate, and keep a lane only while it
reduces it.

### Precompiled worker images

`lean-llvm-precompiled-x86-64` and `lean-llvm-precompiled-aarch64` are the
project's own image families, baked from a live instance, and carry a checkout
at `$HOME/lean-llvm` (the OS Login user's home), a bare mirror at
`$HOME/lean-llvm.git`, the realised dev shell, the Lake package cache with its
stamps, and the full `.lake` build.  **Spawn proof and build workers from
these families**, not from the plain image, unless the ref is far from the
baked revision.

Measured on 4-vCPU/16 GB workers in `europe-west4-b`, with both images stored
in `europe-west4`:

| image | shape | `create` | tunnel ready | first `lake build` | second |
|---|---|---|---|---|---|
| x86-64 | `n4-standard-4` | 26 s | 46 s | 28.9 s | 1.51 s |
| aarch64 | `n4a-standard-4` | 9 s | 36 s | 15.1 s | 1.11 s |

The first `lake build` is not re-elaboration: its user CPU was 2.9 s and 1.9 s,
so the wall time is cold I/O and startup.  A worker is iterating in about a
second; these rows say nothing reliable about architecture — one sample per
shape, different hardware families.

For scale, the full cold build on 8-vCPU high-memory workers was 21.5 minutes
on `n4d-highmem-8` (x86-64) and 17.3 minutes on `n4a-highmem-8` (aarch64), one
sample each.  That is the only compute-heavy comparison here, and it suggests
Arm is somewhat faster without establishing it.

```bash
bun scripts/gcloud-worker.ts create --purpose lean-prover --cores 8 \
  --memory-gb 64 --disk-gb 50 --lease 8h --session <session-id> \
  --image-family lean-llvm-precompiled-x86-64        # --arch aarch64 for Arm
bun scripts/gcloud-remote.ts git-push --session <session-id> \
  --repo . --remote '~/lean-llvm.git' --ref <branch>
bun scripts/gcloud-remote.ts run --session <session-id> -- \
  'cd "$HOME/lean-llvm" && git fetch origin <branch> && git merge --ff-only FETCH_HEAD && nix develop -c lake build'
```

`--dir` and `--remote` are sent literally, so a local `$HOME` expands to the
local path before the argument reaches the worker, whose OS Login home is a
different one: use a quoted `~/` git URL, and `cd "$HOME/…"` inside the command
or the literal remote path.  Transfer a ref through the tunnel: the worker has
no IPv4 route, so push from the
local checkout into the image's bare mirror and fetch it there.  `--disk-gb
50` is the image's own disk size and a smaller boot disk is refused.

**Rebake when the image stops being warm.**  The image commits to one revision;
every checkout on top of it re-elaborates the modules that changed.  Rebake
when any of these holds:

- a spawned worker's `nix develop -c lake build` takes more than about two
  minutes on a ref that is close to `main` — the bake no longer covers the
  dependency cones that changed;
- `main` has moved by roughly a hundred commits or several weeks since the
  bake, whichever comes first;
- the Lean, mathlib or `lake-toolchain` pin moves, because the shell closure
  and therefore the image's store contents change with it.

The bake route is in `probes/remote-build/README.md` ("Rebaking the images"):
build on a live worker from the plain `nixos-x86-64`/`nixos-aarch64` image,
freeze its disk under the same family name, and verify a cold boot has the
revision and a sub-2-second build.  `nixos-lean-x86-64` is being retired; do
not bake from it.

The image's own record is its labels and `$HOME/lean-llvm.IMAGE` beside the
checkout: `source-rev`/`source-repo` name the checkout, and a rebased image adds
`base-image`, the nixpkgs `base-rev` and `nixos-images-rev`.  Both families were
rebaked on 2026-11-25 from revision `b0526fc` by booting the 2026-11-23 images,
switching them to `nixos-images` `cb994f4` (the worker-telemetry change) and
re-elaborating the delta.

## Layout

- `LeanLLVM/` is the library: syntax, semantics, parser, printer, refinement,
  the pass framework, and the passes.
- `LeanLLVM/Refinement/` is the generic refinement layer.  Its rule is that the
  generic layer takes parameters and the JSON layer supplies them: a module here
  names the semantics (`State`, `Instr`, `Function`, `Path`, `Calls`), the
  carrier (`ByteArray`, `BitVec`) or the refinement relation, never a JSON
  grammar, token, tape, mask or pipeline.  `BlockSemantics` is the shared
  instruction-step vocabulary and the run-level *unwritten cell* lemma that
  `BlockEval`, `BlockEvalVector` and `PathTransport` build on; `LoopFuel` and
  `PathTransport` are the loop frame and the register transport, parameterised
  over the block semantics; `BitLanes` and `Pclmul` are the lane and carry-less
  algebra with no instance attached.  The JSON development that instantiates
  them — the classifier's specification (`JsonScanSpec`), the emitted-IR
  bridges, the stage-1/entry/UTF-8 units, the pipeline bodies, and
  `QuoteDerive` — lives under `LeanLLVM/JSON/Refinement/` as modules
  `LeanLLVM.JSON.Refinement.*`; those files keep their `Json*`,
  `PipelineBody*`, `PipelineDischarge` and `QuoteDerive` names and their
  existing Lean namespaces, and they import this layer, never the reverse.
  `tests/refinement-boundary.sh` asserts both the direct and the transitive
  form of that edge, so a generic module that names `LeanLLVM.JSON` fails the
  suite.  The bullet below describes that JSON development; its module paths
  are one directory deeper than the names it uses.
- `LeanLLVM/Refinement/` is the refinement layer: `Contract`, `Refines` /
  `SemRefines`, `Correct`, the contextual theorems, the comma-mask instance,
  the emitted-IR bridge (`CommaMaskIR`), the IR-level caller (`SeamContext`),
  the two-environment contextual replacement (`ModuleRefinement`:
  `RefinesWithinAcross`, `replaceFunction_sound`, `memCaller_replaces_loop`),
  the stage-1 depth counter (`DepthCountRefine`: `depth_count_refines` for the
  emitted `@depth_count`, over its stripped text in `tests/v16/depth_count.ll`),
  and the JSON classifier's three: `JsonScanSpec` writes the classifier's
  interface in the model's vocabulary — the delimiter predicate, the packed words,
  the in-string and candidate masks, and the carry — with the candidate mask's
  unescaped-quote reading recorded as the specification decision, the bridges to
  `ScanBlock`'s fold and to `ScanBody`'s byte rule's `inside` field proved, the
  identification with `ScanWindow`'s `windowOf`/`carryAt` proved **at the projection**
  `BodyState.classPart := ⟨inside, oddRun⟩` (the classifier has no UTF-8 field, so the
  theorem is about those two fields, not about `BodyState` equality) on a full window
  with no stop — the quote, backslash and structural mask equalities there, the
  closing lane empty on both sides exactly when the window stops nowhere, the same bit
  at a closing stop's own lane, and the carry — the closing-lane comparison under
  `NoBackslashOutside` and the carry under `ContinuesBefore` and
  `NoBackslashOutside`, each with its counterexample,
  and the post-stop divergence stated as a divergence (`classCarryAt_succ_of_stop`,
  `classCarryAt_succ_closed`) rather than a caveat — and the identification with
  the kernel's registers proved for two of the three extracted units, and for the
  third in its own module, while owed for any other emission; `JsonClassifyIR`
  relates the emitted
  classifier body to the block layer's mask (`scannerLLVM_refines`, over
  `probes/install/ir/json-classify.candidate.ll`); and `JsonSeam` states the
  reference selection, the installed body's selection, and the framed
  replacement through a staging caller (`classifySeam_refines`,
  `replaceScanner_sound`, `replaceScanner_ret`, over
  `probes/install/ir/json-caller.ll`); and the stage-1 mask unit's own bridge:
  `JsonS1MasksIR` pins `probes/install/ir/json-s1-masks.candidate.ll` by
  `#guard`, and `JsonS1MasksSteps` proves `s1_masks_refines` over that body — the
  six masks `JsonScanSpec` specifies and the outgoing carry, at the body's own
  registers, under an environment binding its five intrinsic calls — with the six
  per-mask identities and the totality companion `s1_masks_undefined_of_no_read`
  (a block absent across the 64 bytes the body reads is `ub`).  `Pclmul` is the
  classifier's arithmetic
  underneath those three: `clmul` as the truncated GF(2) polynomial product
  written as a fold of shifted XORs, the all-ones instance as the prefix parity
  (`clmul_allOnes_self`) and its uniqueness (`clmul_allOnes_unique`), and the two
  mask identities — `inStringMask_eq_clmul` over a window and
  `specInString64_eq_clmul` over a sixty-four-byte block — with the outgoing carry
  `specInString64_outgoing_carry`, all stated over `JsonScanSpec`'s own masks.
  `BitLanes` models the bit and lane intrinsics the four units' kernels use
  besides `pclmulqdq` — `pext`, `pdep` and `ctlz`, `ctpop`/`cttz` for the entry
  kernels, `subsSat`/`ptestz` for the UTF-8 stage, and `umin`/`pmaddUbSw`/
  `pmaddWd` for the escape unit, ten lane definitions over eleven intrinsic
  spellings — in lane vocabulary, with `rank` and the two alignment
  facts that pair a mask's set
  lanes with their positions (`rank_setLanes_getElem`,
  `setLanes_getElem?_rank`), the Galois connection `pdep_pext`/`pext_pdep`,
  `ctlz (~~~m) = trailingRun m`, the `ctpop`/`cttz` readings of a mask's set
  lanes a position emitter uses, and the four controls the escape unit's three
  rest on (`umin_highBit_control`, `pmaddUbSw_operand_order_control`,
  `pmaddUbSw_saturate_control`, `pmaddWd_wrap_control`).  `QuoteDerive`
  proves the kernel's escape arithmetic: `kernelEscape_eq` — the kernel's
  `pext`/`pdep` scatter is the parity mask on the lanes that are not backslashes —
  `kernelQuote64` — the kernel's `%qmc2 = %qrawc2 & ~%escc2` over a sixty-four-lane
  block *is* `JsonScanSpec`'s `specQuote64` — and `ppn64`, the same for the outgoing
  parity `%ppnc2` against the `classStep` fold's `oddRun`.  That derivation carries
  `st.oddRun = (runOpen && ppar)` as a hypothesis, and both sides keep it rather
  than being restricted by it: `nextParity_and_not_top` and
  `nextParity_ne_zero_imp_open` confine the kernel's parity to its top lane, while
  `classStep_oddRun_gated`, `specCarry_hypothesis` and `classState_self_open` read
  the specification's parity as its own run-open bit.  Its docstring records what it
  does not prove: the sequence is a **hand transcription** of `tests/v16/ci2.ll`, no
  fixture of that file is `include_str`'d and no AST is pinned, so no theorem reaches
  `@ci2`; the `i1`-vector bitcast and the low-then-high join are the conventions the
  transcription reads, not theorems about the instructions; and any relation to the
  emitted IR is owed here for `@ci2` — as it is in `Pclmul` — while the extracted
  stage-1 mask unit's body is related to these definitions by `JsonS1MasksSteps`.
  The entry positions unit is the second unit's chain: `JsonEntSpec` writes the
  entry stream's specification out of `JsonScanSpec`'s masks — `specScalar64` as
  the complement of four of them, its run starts `scalarStarts64`, the joined
  `entryMask64`, `structuralOnly64` for the `S1F_GRAIN=1` granularity the measured
  build does not select, the `lim` tail `limMask`, the positions read
  `positionsOf`, and the `pos8Row` table row; `JsonEntryIR` pins both bodies of
  `probes/install/ir/json-entry.candidate.ll` by `#guard`, binds their intrinsics
  in `entryCalls`, gives the rewritten table read an address so no clause depends
  on a global, and proves the tail statement `entry_tail_eq`; `JsonEntrySteps`
  proves `entry_pos8_refines` — the returned cursor, the words below it read as
  the model's positions, and every byte outside the span the body's stores reach
  unchanged — and `JsonB8Steps` proves `entry_b8_refines`, the two measured kernels'
  agreement `entry_pos8_b8_agree` and B8's totality companion
  `entry_b8_undefined_of_no_read`; `JsonB3Steps` proves `entry_b3_refines` for the
  unit's own sparse emitter.  These are the statements the block layer asks for,
  and `JsonUnitContracts` gives each emitter its `Satisfies` record.
  The UTF-8 unit is the third unit's chain: `JsonUtf8IR` pins
  `probes/install/ir/json-utf8.candidate.ll` by `#guard`, binds the three
  intrinsics the stage calls in `utf8Calls`, and states the window the body
  stages; `JsonUtf8Spec` states the vendored header's three 32-byte tables, the
  per-position error byte in the eight-class vocabulary, the per-block error
  vector and the accumulator, and proves the per-position characterization
  `klErrByte_eq_zero_iff`, the window aggregation `klErrAll_window_iff` and the
  two block-boundary witnesses `witness_C0_nonmultiple` and `witness_C0_block`;
  and `JsonUtf8Steps` proves `utf8_stage_refines` — the returned word is zero
  exactly when the staged window is a valid prefix, the memory unchanged, for
  both gate values — with the gate's invariance `klAll_gate_invariant`, the
  corollaries `utf8_stage_refines_chars` and `utf8_stage_refines_mod0`, the
  empty-document case `utf8_stage_refines_zero`, and the totality companion
  `utf8_stage_undefined_of_no_read`.  `JsonUtf8Fused` states the two cells a
  caller's block loop carries beside the block it already holds — the
  accumulated word `u8k` and the previous block's `prev_ascii` — and proves its
  step is `klStep`'s at the caller's own carry reads, its word at the document's
  block count is `klAll` for either gate value, its verdict's zero set is
  `utf8_stage_refines`' post, and that an all-ASCII document's verdict is zero,
  so that call can be skipped.
  The theorems the refinement claims rest on are pinned in
  `LeanLLVMTest/Refinement.lean`, each at the ceiling `[propext, Quot.sound]` or with a
  `Classical.choice` carrier the pin names — the three `private` numeral lemmas of
  `BitLanes` cannot be named from another file — each choice-carrying `BitVec`/`List`
  lemma replaced by a local proof.  The pins are the instrument and not a formality:
  **a proof term that picks up a carrier no pin names** shows in no build, no warning
  and no diff.  `JsonScanSpec`'s bridge had exactly one,
  closed by `simp` deciding a concrete `UInt8` comparison inside a proposition-valued
  definition; it was caught by `#print axioms` on the declaration and fixed by
  `unfold`/`decide` and re-probing every theorem in the module.
- `LeanLLVM/JSON/` is the byte-level JSON development: the independent
  semantics (`Spec`), scanner (`Scan`), parser (`Parse`), tape (`Tape`) and
  their correctness modules; the block layer `ScanBlock` — `maskOfList`,
  `maskOf`, `scanBlock` and `scanBlock_correct`, which reads the mask per lane
  against the scalar transition and confines `ok` to a full 32-byte block; and
  the stateful scanner model above both chains: `ScanBody` is the single
  `BodyState` carry (in-string flag, escape-run parity and pending UTF-8) and
  the byte rule, `ScanWindow` the window fold and the masks it reports,
  `ScanString` the window-driven scan and the tail, and `ScanBlocks`
  `scan_simd_refines_scalar`, the whole-scan statement relating that scan to
  the parser's own string scanner.  The parser imports none of the four:
  outside the model modules themselves, `LeanLLVM/JSON.lean` is the only
  importer, and it imports all four.
- `ITree.lean` and `ITree/` are a second Lake library, `ITree`: the generic
  interaction tree.  `ITree/Core` is the public tree API, `ITree/Coinduction`
  the parameterised-fixpoint layer, `ITree/IEq` exact equality,
  `ITree/Monad` the lawful functor/monad instances, `ITree/TauClosure` the
  finite/infinite delay object, `ITree/MonadIter` the ported iterator and the
  seeded guarded recursion `mfix` with its equations and positive-delay
  witnesses, and
  `ITree/EffectAlgebra` the tree-valued handler with its directly guarded
  interpreter; `ITree/Effect` is the separate one-step handler with a computable
  fold.  No module here imports a `LeanLLVM` module.  `ITree/README.md` records
  the public surface, both interpreters, the single mathlib adapter and the
  upstream provenance.
- `LeanLLVM/ITree/` is the LLVM instantiation of that library: `Interpret` is
  the fuel semantics as an `Ev` tree, `MemoryEffect` folds `Ev` into an
  `ObsEv` handler so memory becomes an effect, `Simtt` the directed relation on
  the resulting bare handled trees, `LoopRule` the framed loop rule with its
  postcondition weakening, handler jump-delay and decreasing-measure facts,
  `Bridge` the correspondence and elimination against a completed run, and
  `LoopInstance` the rule's two instances: a visibly recurring call tree and the
  comma-mask loop/candidate pair.  `LeanLLVM.lean` imports it after the refinement layer's
  modules, so `LeanLLVMTest/` reaches it through the same entrypoint as the rest
  of `LeanLLVM`.  `LeanLLVM/ITree/README.md` records the handler, the relation,
  the rule and the open obligations.
- `LeanLLVMTest/` is the check library.  It imports `LeanLLVM` from outside, so
  it sees exactly the public interface, and holds `#guard` checks,
  `#guard_msgs` pins, and small theorems.
- `reference/vellvm/` is vendored Vellvm source for study.  It is not built,
  linted or edited.
- `tests/` holds textual IR exercised by the driver, and executable scenarios of
  user-facing routes: `m4-loop-gate.sh` drives the installer selector with a
  manifest that binds no loop theorem and no loop certificate, and asserts that
  such a request fails closed and that the baseline is installed instead;
  `m4-loop-install-gate.sh` drives the same selector against a manifest that
  does bind the loop's theorem and certificate, and asserts that a matching one
  installs the loop, that a certificate naming another unit's theorem or another
  unit's object hash is refused, and that a non-strict mismatch falls back to
  the baseline; `m4-depth-install-gate.sh` does the same for the depth counter,
  adding another unit's contract to the wrong-name refusals, and
  `depth-count/check.sh` compares the installed depth object, rebuilt from
  `tests/v16/depth_count.ll`, against `depthSpec` over an index-array corpus
  with a tampered expectation and a defect object as controls;
  `m3-certificate-gate.sh` drives the same
  selector against a certificate with one changed field, an absent certificate
  and a structurally malformed one, and asserts strict refusal and non-strict
  baseline fallback; `m4-loop-emission.sh` drives the fixture-capture
  route and the driver's command line, and asserts that the loop fixture is
  regenerated from the Lean emission and that a function header carrying an
  unmodelled attribute is refused.  The installer scenarios build their
  manifest and tool shims in a private temporary directory: they reach no
  compiler, proof checker, network or external service.  Three further routes
  exercise the JSON parser: `json-api.lean` and `json-tape.lean` are `#guard`
  programs over the public entry point -- accepted documents with their decoded
  values and their tape's input, refusals naming their reason, limit outcomes
  reported as themselves, and tapes whose spans do and do not name their
  tokens -- while `tests/json/check.sh` runs the built `leanllvm-json` over
  `tests/json/corpus` against the hand-written `tests/json/manifest.tsv` and
  asserts that a tampered expectation is a mismatch.  The JSON classifier
  has its own two: `tests/json-classify.lean` with
  `tests/json-classify.contract.md` exercises the block layer, the emitted body
  and the seam under the semantics, and `tests/json-classify/check.sh` compares
  the installed object — rebuilt from the committed fixture, `sha256` recorded
  in its transcript — against `leanllvm-json-classify` over every 32-byte
  window of the corpus and a mixed block, with a defect object and a tampered
  expectation as its controls.  Its object arm stages each window in a
  32-byte-aligned buffer, so it claims agreement on aligned windows only.
  The stage-1 mask unit has two routes of its own: `tests/json-s1-masks.lean`
  asserts the six masks and the carry of a mixed block under three carry states,
  that no byte outside the two slots moved, and the three clause witnesses; and
  `tests/json-s1-masks/check.sh` compares the installed object — compiled from
  `kernel/json/s1_block.c` and called through `probes/json/s1_masks_driver.c`,
  every window staged at offset 1 of a 96-byte buffer so the object is called
  misaligned — against the Lean body over the corpus and the three generated arms
  (byte, class alphabet, fixed-seed random), with a defect object and a tampered
  expectation as its controls.  It also regenerates the fixture from that source
  and byte-compares it; a difference is a setup failure, not an assertion result.
  The entry positions unit has two routes of its own: `tests/json-entry.lean`
  holds the fixture pin, the positions and two-stream assertions over a mixed
  block, and the clause witnesses, every observation a `#guard`; and
  `tests/json-entry/check.sh` makes two actors agree row for row — the pinned
  ASTs, run by `leanllvm-json-entry` under the semantics, and the installed
  object, compiled from `kernel/json/entry.c` and called through
  `probes/json/entry_driver.c` — over a corpus whose mask streams are derived from
  committed JSON documents' block bytes and six generated arms (one-lane,
  one-byte, fixed-seed random, empty, full, and one stream longer than a caller
  chunk), asserting the word at the cursor plus eight on every row as the
  body's stop sentinel, with a defect object per kernel and a tampered
  expectation as its controls.
  The UTF-8 unit has its own route: `tests/json-utf8/check.sh` compares the
  specification's three tables with the vendored `u8kl.h`'s bytes, then makes
  three actors agree over `tests/json-utf8/corpus.tsv` and the driver's
  generated arms — the object from `kernel/json/utf8.c` through
  `probes/json/utf8_driver.c`, the Lean body through `leanllvm-json-utf8`, and
  the measured `s1f_build2` through `probes/json/utf8_measured.c` — against the
  driver's scalar reference, with a defect object and a tampered expectation as
  controls and each transcript required to hold one accept and one reject, and
  `tests/json-utf8.lean` pins the fixture and the specification's verdicts.
  The escape unit's intrinsic vocabulary has its own check:
  `tests/escape-intrinsics.lean` reads
  `probes/install/ir/json-escape.inventory` on each run and fails when the fixture
  names a spelling `JsonEscapeIntrinsics.escapeCalls` does not bind, with the two
  sides of that comparison asserted non-empty and a detector control each way; it
  also states one step lemma per call form the emission contains —
  `llvm.ctpop.i64` and `llvm.cttz.i64` at that environment as well as the unit's
  three — each concluding in the model its binding returns, with the
  operand-order, saturation and wrap controls `BitLanes` carries and each lemma's
  axiom footprint pinned.  Run it with
  `nix develop -c lake env lean tests/escape-intrinsics.lean`.
  One more check sits beside those routes: `tests/json-import-boundary.sh`
  filters the actual `import` declarations of `LeanLLVM/JSON/*.lean` and
  asserts that `Parse.lean` imports exactly `Spec`, `Scan` and `Tape`, that
  `ScanBlock.lean` imports `Bytes` alone, that no module of the parser's chain
  names the block layer or the model in an `import` line, and that the four
  model modules are imported only by each other and by `LeanLLVM/JSON.lean`.
  Every detector runs on an in-memory sample it must catch — and, where the
  corpus allows, on a file it must catch — before any absence is asserted.
  Run it with `nix develop -c bash tests/json-import-boundary.sh`.
  `tests/json-units-bench/` is not a check but the measurement instrument beside
  them: `bench.sh` compiles the three stage-1 units at the measured compiler
  line, generates the fixed-seed synthetic corpus and tiles the route documents
  for size, and reports GB/s and calibrated cycles per byte per unit from a warm
  buffer on both core classes, with the corpus, flags, host and gates recorded.
  `bench-simdjson.sh` measures simdjson 5.0.5 on the same corpus with the same
  pinning, repetitions and trials: `simdjson-baseline.cc` reports its stage 1
  (classification, UTF-8 validation and the structural-index array) separately
  from its full on-demand parse, and the script checks every corpus file against
  the units' size and sha256 before timing. It builds against the realised
  `simdjson-5.0.5-dev` and `simdjson-5.0.5` store outputs and writes
  `simdjson-transcript.txt`; run it with
  `nix develop -c bash tests/json-units-bench/bench-simdjson.sh`. Its rows are
  not a check, and the note's last section states which comparisons are
  like-for-like. Run the units' bench with
  `nix develop -c bash tests/json-units-bench/bench.sh`; its numbers and limits
  are the last section of `docs/json-pipeline-performance.md`.
  `tests/json-fair/` is the fair-measurement harness: `gen.py` regenerates the
  148-document heterogeneous corpus and the three canonical 64 KiB documents
  from the committed generator and manifest, `fair.cc` is the C consumer, and
  `run.sh` runs the arms alternately — the no-event reading and the certified
  pipeline, against simdjson's `parse`, `ps` and `pw` — and writes the
  per-document table whose `rpn/ps` column is the per-document quotient of the
  no-event route's core time to simdjson's direct-scan time; the row is the
  median of those quotients over the corpus (`RECOUNT 151 128 22 1 0.8735 148
  127 21 0 0.8729`), and a change to the generator, the corpus, the entry's
  object set, the host class or the governor handling replaces the 3 × 51
  discipline and the row with a new session.
  `tests/json-noevent/check.sh` is the two additive entries' route: the two
  no-event actors' readings against the certified event stream and its consumer,
  every refusal's zeros and offset, and the event arm against its 183-row base
  fixture.  Run the fair harness with
  `nix develop -c bash tests/json-fair/run.sh`, the entries' route with
  `nix develop -c bash tests/json-noevent/check.sh` after
  `nix develop -c bash probes/json/route/build.sh` (whose `nm` assertions are
  anchored, so losing either of the two pipeline calls is a red), and the
  identity arms with
  `nix develop -c bash kernel/json/identity/source-identity.sh --unit noevent --arms-only`,
  `nix develop -c bash kernel/json/identity/source-identity.sh --unit pipeline-noevent --arms-only`
  and `nix develop -c bash kernel/json/identity/ir-identity.sh --unit noevent`.
  `probes/bench/native-tape-ir.sh` is the IR-only capture/build route for the
  native tape lane (no C compile in the build mode), and
  `tests/native-client/check.sh` is its downstream route: a clean external Lean
  client built through the package path dependency, an archive-change relink, and
  one success and one refusal through `parseBytesNativeTape`, asserting the link
  map names `libnative_tape.a(tape_abi.o)`.  Run it with
  `nix develop -c bash tests/native-client/check.sh`.
  `probes/install/ir/capture-json.sh` regenerates the classifier fixture and
  records its invocation and stripped items, and `lake exe leanllvm-json-emit`
  prints the caller fixture.  Each route carries a
  staged cut recorded in `docs/json-route-evidence.md`: the cut is a runtime
  override in a throwaway copy, never an edit to a definition that carries a
  proof, because such an edit falsifies the proof and the route then stops at
  import rather than at an assertion.  The tape route's red is a reachability
  red: it shows the scenario's accept path depends on the decoder's positions,
  not that the span refusals are sensitive — their sensitivity rests on their
  pairing with the affirmative controls and on `tape_valid`, and is not
  claimed by a cut.
- `kernel/json/` holds the three extracted units of the measured SIMD JSON
  stage 1 — `s1_block.c`, the classification mask unit; `entry.c`, the entry
  positions unit; and `utf8.c`, the UTF-8 validity unit — each with its own ABI,
  its own specification in `LeanLLVM/Refinement/`, its own identity arms and its own
  route.  None is the pipeline, and `kernel/json/measured/` is read-only
  reference that the identity and bench scripts and the UTF-8 route's table
  dumper read, and no `lake` target builds.  `kernel/json/README.md`
  records each unit's entity list, deletion list, boundary and limits.
- `docs/` holds the design notes and evidence records: `contract.md` and
  `capabilities.md` for the trust ledger, `json-route-evidence.md` for the
  staged cuts, and `json-pipeline-performance.md`, which records the measured
  performance of a native SIMD JSON pipeline against simdjson.  The measured
  pipeline is a scratch implementation **not in this tree**: the note records
  observed ratios and the shapes refuted at measured cost, and no theorem,
  contract or axiom pin covers the code those numbers came from.  Three units of
  that pipeline are here — the classification mask unit, the entry positions
  unit and the UTF-8 validity unit named above — each pinned and proved
  (`s1_masks_refines`, `entry_pos8_refines`, `entry_b8_refines`,
  `utf8_stage_refines`); the note's ratios are measurements
  of the scratch build and are not claims about those units, and the note's
  last section records the units' own measurement, with its instrument, corpus,
  flags, host and variance, kept separate from those ratios.  That section also
  records a simdjson 5.0.5 stage-1 and full-parse measurement on the same
  corpus, with the store paths, flags and transcript, and states that stage 1
  is the stage-for-stage counterpart while the full parse is not.

## What a change must satisfy

- No `sorry`, no `admit`, no `native_decide`.
- A transformation is not done until it has a `Pass.Sound` theorem.  The build
  enforces that the theorem typechecks; a test is not a substitute.
- Every theorem that claims soundness should have its axiom footprint pinned in
  `LeanLLVMTest/` with `#guard_msgs in #print axioms ...` once it is stable.
  The generic layer pins the same way in `tests/itree-import.lean`; its ceiling
  is the carrier's own footprint (`PFunctor.M.dest` already carries
  `Classical.choice`), so a generic `rfl` lemma may report it too.
- The parser and printer are part of the contract: round-trip checks in
  `LeanLLVMTest/Core.lean` must pass, and emitted IR must assemble with
  `llvm-as`.  A fixture read through `include_str` is not a `lake build` input,
  so elaborate its proof module from source after changing it; keep the mutation
  that shows the pin bites (`probes/install/check.sh` does this for the candidate
  and loop fixtures).  A fixture whose portable form is produced by the
  optimiser is emitted at `-O2` with its flags and target recorded:
  `json-classify.candidate.ll` is `-O2 -mavx2`, because instcombine folds the
  tab and newline comparisons into a range test and that form is what the proof
  analyses, and `probes/install/ir/capture-json.sh` records the invocation and
  every piece of syntax stripped before the parser sees it.
- `phi` is part of the modelled fragment: `Instr.phi` carries its type and its
  labelled incoming list, `State` carries the predecessor a jump writes, and a
  `phi` whose list omits the actual predecessor is `ub`.  The additive claim is
  a theorem, not an assertion: `runFuel_init_setPre` (and its step and relational
  forms) says a `phi`-free function's run is unchanged whatever predecessor the
  state carries, pinned in `LeanLLVMTest/Core.lean` with the rest of the
  footprint.  Its conformance evidence is `tests/phi-fragment.lean` (the paired
  edge-timing evaluation, three predecessors, an entry-block `phi`, a missing
  predecessor and the exercised non-interference instance) and its differential
  observation is `tests/phi-differential.sh`, which compares `clang`'s answers
  with the model's on the same files and is an observation, not a proof.
- The parser refuses the surfaces it checks, with a message naming the
  construct: unmodelled instructions, block structure, a definition's function
  attribute or attribute group reference after the parameter list, and, on a
  declaration, a return attribute, a parameter attribute and a variable argument
  list (`tests/m4-loop-emission.sh --return-attr`, `--function-attr`,
  `--declare-attr`, `--declare-param-attr`).  A return attribute before a
  definition's return type is read and dropped (see below), and a token in that
  position the return-attribute reader has no rule for is refused by name.  Do
  not silently approximate an unmodelled construct on those surfaces.  The
  attribute-shaped tokens accepted and dropped are the closed linkage,
  visibility and calling-convention set `isHeaderSurface` names, on both
  headers; a definition's return attributes; and a definition's *parameter*
  attributes, read by `parseParamAttrs` and split by what their violation does:
  `noundef` is dropped because the model's argument class is `Value.defined`,
  which reads every lane: the entry premise is `ArgsDefined args`, not
  `∀ v ∈ args, v ≠ Value.poison`, because a `vecPoison` carrying one poison lane
  is a distinct value that satisfies the inequality and fails `noundef`; a
  parsed definition's parameter is one type token, so a vector parameter is
  refused by the type grammar and the vector case is a hand-built `Function`'s;
  the executable entry `runDefined` applies the same predicate, and a `call` whose
  operand reads are defined forwards an `ArgsDefined` list
  (`ArgsDefined.of_evalOperands`), so the `Calls` environment is asked only about
  that class, with the overwrite's plain vector (`Value.vec`) inside it; the ABI
  sign tokens (`zeroext`, `signext`, `noext`,
  `inreg`) and the callee's own capture, memory and lifetime promises
  (`captures`, `nocapture`, `nofree`, `readonly`, `writeonly`, `readnone`,
  `returned`) are claims about the body the compiler emitted rather than caller
  obligations on the argument; and the caller obligations that
  *do* change definedness — `nonnull`, `align N`, `dereferenceable(N)`,
  `dereferenceable_or_null(N)`, `range(...)`, `nofpclass(...)`, `noalias` — are
  refused by name with the obligation in the message, because the module has no
  field to carry them as a hypothesis and dropping one would claim the imported
  body correct on arguments the source leaves undefined.  The hidden-argument
  and ABI tokens (`sret`, `byval`, `byref`, `inalloca`, `preallocated`,
  `elementtype`, `alignstack`, `allocalign`, `allocptr`, `immarg`, `nest`,
  `swiftself`, `swiftasync`) are refused as unmodelled, the reading linkage
  gets.  A token outside those sets is refused rather than dropped.
- The module header is accepted and dropped: `source_filename = "..."`, the two
  `target` lines, globals (`@name = ...`), attribute groups
  (`attributes #N = { ... }`) and metadata nodes (`!name = !...`) are read for
  the shape each must have and then dropped, because `Module` has no field for
  any of them — the source name and target identity say where the text came
  from, a global's initializer is a constant grammar the model has no table for
  (a symbol operand's value is the address the run binds to it), and an
  attribute group or metadata node attaches to nothing the model reads.  A named
  `%name = type` definition is the exception: it is dropped as text, but a
  `%struct.X` body's byte extent is computed from its fields and the target data
  layout, because `Ty.struct` carries exactly that extent and the driver passes
  no `Layout`; a declared extent and the module's must agree, a data-layout spec
  the extent rule does not model is refused by name rather than skipped, and a
  header's struct may name one defined later.  The pair is: a text with the
  non-type header parses to the same `Module` the text without it parses to, and
  a text with the `type` lines parses to the same `Module` the declared-layout
  spelling parses to (`LeanLLVMTest/Core.lean`, `tests/core-extension.lean`).
- A definition's return attribute before the return type is read, checked for the
  shape its name requires, and dropped: it can only exclude return values, so
  dropping it models a superset of the text's defined values, and the returned
  value is the `Calls` environment's outcome, which no field here constrains.
  The pair is the same AST and the same run as the attribute-free spelling, plus
  the refusal by name of an attribute the reader has no reading for
  (`nofpclass`, whose argument is a floating-point class vocabulary).  A
  declaration's return attribute is still refused, with the rest of its header,
  and the asymmetry is deliberate: `Decl` is the module's own statement of the
  symbol's interface, so a constraint dropped from it would leave that interface
  claiming more than the text does, while a definition's returned value is the
  `Calls` environment's.  `LeanLLVMTest/Core.lean` pins both sides, so changing
  one without the other fails a guard.
- An entry block written without a label is accepted and given the smallest
  decimal the body's tokens do not use; LLVM lets only the entry block stand
  unlabelled and gives it no predecessors, so no jump can reach the synthesized
  name.  The pair is the same AST as the same program with that label written
  out, and the same run; every later block must carry its label.
- The arithmetic overflow flags `nuw` and `nsw` are accepted and dropped on
  `add`, `sub`, `mul` and `shl`, and `nuw` on `getelementptr`: a flag that can
  only exclude inputs models a superset when dropped, the reading `samesign`
  gets, and the pair is the same AST and the same run.  The flags stay refused
  where LLVM does not define them (`udiv nuw`, `zext nneg`, `or disjoint`), and
  `getelementptr`'s `inrange`/`nusw` stay refused.
- Five surfaces are accepted rather than refused, and each has its paired check
  in `LeanLLVMTest/Core.lean`.  Four are dropped because the model has nothing
  for them to affect: a function's linkage, visibility and calling convention,
  on a definition or a declaration (no linkage or calling-convention semantics
  — the `Calls` environment decides which definition answers and how the call
  is made), `icmp`'s `samesign` (the modelled predicate is the plain one and
  the flag can only exclude inputs, so dropping it widens), a call's `tail`
  marker (no ABI, stack or frame), and a call written without a destination
  (it binds nothing).  The fifth, a call's written callee function type, is
  read and checked positionally against the argument list (a final `...`
  admits further arguments; a disagreement, a non-final `...` or an unreadable
  type is refused by name) and then dropped, because the callee is a symbol
  the environment resolves and the AST has no field for a type.  For the four
  dropped surfaces the pair is: the construct parses to the AST the same
  program without it parses to, and the program runs to the same answer.  For
  the written callee type the pair is the same AST and the same run, plus the
  refusal of a disagreeing type.  A new accepted surface needs the same pair
  and the reason written where the decision is made.
- A vector constant has one accepted spelling beside its literals:
  `zeroinitializer` at a vector type is the splat of zero, which is that value
  exactly, so it parses to the AST the splat spelling does and runs to the same
  answer (`zeroInitializerSample`/`zeroSplatSample` in
  `LeanLLVMTest/Core.lean`, and the run pair in `tests/vector-lanes.lean`).  The
  lane-list literal and the lane accesses `extractelement`/`insertelement` are
  modelled, not accepted-and-dropped.  An index outside the vector's lane range
  is `ub`: LLVM calls it poison, and the model has no poison — the same reading
  `Const.toValue` gives a `poison` literal — so the accepting case and the
  refusal are stated as theorems (`evalInstr_extractelement`,
  `evalInstr_extractelement_out_of_range`, and the `insertelement` pair) and
  pinned in `LeanLLVMTest/Core.lean`.  `tests/vector-lanes.lean` is the scenario:
  a lane read returns that lane and an out-of-range index is `ub`, with the lane
  values chosen so a read of another lane, or of zero, fails one of the pair.
- A vector form is modelled only where a body uses it, and each is admitted
  beside its nearest unmodelled neighbour, refused by name: `shufflevector` with
  a defined mask naming lanes below `2n` (a mask entry at or past `2n`, or one
  written `undef`/`poison`, is refused); a vector `store` at integer lanes —
  `store <n x iW>` whose total width is whole bytes (`n * w % 8 = 0`, the mask
  store being that rule at `w = 1`) — where `store <5 x i1>` and `store
  <3 x i2>` are refused, and a value operand the function defines at another
  type than the written one is refused by name while an undefined register has
  no type, stays accepted and is `ub` when read; a non-mask vector `bitcast` at
  equal total width, where an unequal width is refused; vector `lshr`, which the stage-1
  fixture emits twice (`lshr <16 x i16> …, splat (i16 4)` reading `%12` and
  `%22`, the high-nibble extraction), and vector `shl` with it — the two
  directions are one operation, and no tracked `.ll` emits a vector `shl`, so
  that side is exercised as an accepted control in `tests/vector-s1.lean`
  (accepted, printed, re-parsed and evaluated) and in `tests/json-s1-parser.lean`
  — where a vector `ashr` is refused; a vector `load` at integer lanes whose
  total width is whole bytes; and the thirteen intrinsic spellings
  `checkIntrinsicShape` has a rule for —
  `llvm.x86.avx2.pshuf.b` at two arguments, `llvm.x86.pclmulqdq` at immediate 0,
  `llvm.x86.bmi.pext.64`, `llvm.x86.bmi.pdep.64`, `llvm.ctlz.i64` with the
  non-poison flag, `llvm.ctpop.i32`, `llvm.ctpop.i64`, `llvm.cttz.i64` at both
  flag values, `llvm.usub.sat.v32i8` at two `<32 x i8>` operands,
  `llvm.x86.avx.ptestz.256` at two `<4 x i64>` operands with an `i32` result,
  `llvm.umin.i32`, `llvm.x86.sse2.pmadd.wd` and
  `llvm.x86.ssse3.pmadd.ub.sw.128`, the latter three at two operands and no flag
  — each validated at symbol, arity, type and
  immediate, with its neighbouring spelling refused.  The two `cttz` flags are
  not symmetric:
  `i1 false` is exact at the zero word, and `i1 true` is admitted because the
  entry claims read no lane the poison can reach, the bound stated once in
  `LeanLLVM/Refinement/BitLanes.lean` — and the escape unit's list record carries the
  same bound over its batch reserve — while `ctlz … i1 true` has no such bound
  and stays refused.  `umax` at every width is bound by no environment and
  called by no capture under `probes/`, so a call to one is `ub`, and the shape
  check has no rule for it: `umax` is unresolved rather than refused by name.
  `umin` at any width other than `i32` is refused by name, and the escape unit's
  `llvm.umin.i32`, `llvm.x86.sse2.pmadd.wd` and
  `llvm.x86.ssse3.pmadd.ub.sw.128` are refused by the shape rule at another
  arity, another operand type or another result type.  `tests/vector-s1.lean` checks every acceptance and its refusal
  in one run, `tests/vector-entry.lean` does the same for the widened store and
  the entry intrinsics, `tests/vector-utf8.lean` for the two UTF-8 spellings and
  their refusals, and `probes/install/ir/json-s1-masks.candidate.ll` is the
  fixture that uses every stage-1 form except a vector `shl`, which appears in no
  tracked `.ll`; `probes/install/ir/json-entry.candidate.ll` is the entry
  kernels' fixture, and `probes/install/ir/json-utf8.candidate.ll` is the UTF-8
  stage's.
- An installation certificate is data, not source.
  `probes/install/InstallCertificate.lean` derives it from the imported proof
  graph rebuilt from current project source, from a freshly source-elaborated
  `CommaMaskIR` (and, for the loop, a `CommaMaskLoop` re-elaborated after it,
  since it imports `CommaMaskIR`, and for the depth counter a
  `DepthCountRefine` re-elaborated from source), and from the object, fixture
  and marker paths
  the manifest names; it checks the statement of the theorem covering the
  requested unit — `IR_refines` for the candidate and the baseline,
  `loop_refines_candidate_within` for the loop, which the loop's certificate
  names in place of `IR_refines`, and `depth_count_refines` for the depth
  counter, whose certificate names the propositional boundary `depthContract`
  (the theorem's own hypothesis set and conclusion) instead of the pure
  `commaContract` — the contract link and
  the axiom footprint in the loaded environment and refuses a stale proof
  module whose pinned fixtures differ from the files it hashes.
  `probes/install/select.sh` parses the certificate with a closed grammar,
  compares each field with the input it names, and reproduces the certificate
  byte for byte before linking. The depth unit is built from
  `tests/v16/depth_count.ll` at the same `clang -c` flags as the other units,
  and its caller is the corpus driver `probes/install/depth_driver.c` rather
  than the one-word comma seam. Never `source` a certificate, never accept a
  supplied theorem, axiom set or target as proof, and keep certificate files
  out of compiled units.
- `probes/install/build.sh`, the app build and the selector serialize the
  proof-module rebuilds and the certificate producers under the
  `.lake/install-certificate.lock` directory, created atomically by `mkdir`.
  The install and app builders hold it through their
  final manifest publication, and the selector holds it from before the
  manifest is sourced through the link and selection record.  Not obtaining the
  lock refuses before source elaboration or any published-input read; a lock
  directory
  left behind by a crashed run is removed only after verifying that no owner is
  running. Lake warm-up builds and the fixture emitter are writers too: run them
  through `probes/install/lake-locked.sh` rather than a bare `lake build` or
  `lake exe`, which take the same lock for that command only. Do not run a
  concurrent `lake build` that bypasses the wrapper. `probes/install/check.sh`
  and `probes/app/check.sh` are the end-to-end routes;
  `probes/install/build.sh` must run before reading the manifest or the
  certificates it publishes.
- The 64-bit seam identities are kernel-checked in
  `LeanLLVM/Refinement/CommaMaskKernel.lean` by a byte-lane argument.  Do not
  reintroduce `bv_decide`, `native_decide`, `sorry` or `admit`; the pins in
  `LeanLLVMTest/Refinement.lean` must stay at the standard axiom footprint.
- Checks are behavioural where behaviour is observable: parse a program, run it,
  run the pass, compare.  Avoid tests that merely restate a definition.
- A mathematical obligation — a refinement, a framing law, a loop rule — is
  discharged by a theorem, its axiom pin, and an adversarial example that fails
  (`LeanLLVMTest/Refinement.lean` has both the loop's framed statement and a write
  outside the frame that it refuses).  A user-facing route gets an executable
  scenario instead: `tests/m4-loop-gate.sh` drives `probes/install/select.sh`
  with no loop theorem or certificate bound and asserts refusal and fallback,
  and `tests/m4-loop-install-gate.sh` drives it with both bound and asserts the
  loop install, the wrong-theorem and wrong-hash refusals, and the fallback.
- The tree relation (`LeanLLVM/ITree/Simtt.lean`) is a second, finer statement
  beside `Refines` and `RefinesWithin`, not a replacement for them.  Those
  keep their definitions and their proofs, and no pass or route reasons
  through the tree layer yet; do not describe it as the semantics' refinement
  relation.  It relates **bare handled trees**: memory is an effect, folded by
  `MemoryEffect.handle`, so the relation has no memory index and no frame
  parameter, and a private access is silent because the handler inserted a
  `tau`.  Its own statements follow the same discipline: a positive theorem, a
  negative example the same detector rejects, and an axiom pin no wider than
  `[propext, Classical.choice, Quot.sound]` in `LeanLLVMTest/Refinement.lean`.  The
  congruence theorems (`simtt_bind`, `simtt_interp`) are conditional, and their
  refused witnesses are part of the statement: do not drop a hypothesis to make
  a congruence easier.  The tree layer describes **`PureEnv` environments only**:
  its call event carries a value and no memory, so `handled_runFuel` and the
  fifteen declarations that gain a `PureEnv` hypothesis carry one (sixteen
  change; `HandledExec.vis_call_inv` gains `retAt` only).  A `Calls` entry
  returns the callee's value, memory and allocator state for the semantics, and
  nothing in the tree layer may be described as covering a callee that writes.
  `Classical.choice` is budgeted there for the arbitrary-`Prop` frame the host
  handler decides with `Classical.propDecidable`; that handler is
  proof-facing, `runFuel` and the routes are untouched, and making it
  computable needs a decidable frame contract rather than a silent narrowing.
  The loop rule (`LeanLLVM/ITree/LoopRule.lean`) is conditional too: `simtt_loop`
  does not assert that any pair of loops satisfies its premise, and it says
  nothing about `Refines`/`RefinesWithin`.  Its frame is expressed at the return
  (`oT.AgreesOutside frame oS`), which is why postcondition weakening
  (`simtt_post_mono`), not definitional equality, recovers the plain framed post.
  The loop instance is one pair at fixed budgets and one allocator-derived frame;
  a wider frame, a bigger budget or a rule at the executable refinement relation
  is new work, not a variation on that theorem.
- Keep mathlib behind its adapter.  A new module anywhere in the package
  imports `ITree.Core`/`ITree.Coinduction` (or a module above them), never
  `Mathlib.*`, and clients name trees through `ITree.Core` rather than
  `PFunctor.M`, `MIntl` or `CofixA`.  Only the adapters under
  `ITree/Internal/` import mathlib directly -- `PFunctor.lean` for the tree
  carrier and `FloatingPoint.lean` for the floating-point arithmetic -- and
  `tests/itree-boundary.sh` holds that list as a set, so a further adapter is a
  deliberate edit to the check rather than a drift.  No
  module under `ITree/` or `ITree.lean` may import a `LeanLLVM` module, so
  `lake build ITree` builds without the instantiation.
- The generic library has two focused checks beside the builds:
  `tests/itree-import.lean` elaborates a client that imports `ITree` only, and
  `tests/itree-boundary.sh` checks the import inventory against the actual
  `import` declarations — with a positive control on the same detector before
  each absence claim.  Run them with
  `nix develop -c lake env lean tests/itree-import.lean` and
  `nix develop -c bash tests/itree-boundary.sh`.
- `ITree.mfix` is the seeded reading of the ported `iter`, not a second
  corecursor: its equations and guards are the iterator's.  Do not add a fixed
  point for an arbitrary function-argument body — such a body can choose an
  unguarded recursive seed — and keep each recursive operation's `FiniteLater`
  witness positive: a `now` witness is refused by `not_finiteLater_now`, and the
  import test pins both the witness and that refusal.

## Adding a pass

1. Write `Function → Function` in `LeanLLVM/Transform/`.
2. Prove the local effect lemma for each rewritten instruction/terminator.
3. Lift to `runFuel` by induction, then state the `Beh` result and derive
   `Refines`.
4. Package it as a `Pass` with a `Sound` theorem; add it to
   `LeanLLVM/Pipeline.lean` only if it is ready.
5. Add a `#guard` check showing the pass fires on a concrete program and that
   observable behaviour is unchanged.

## Style

- Keep passes block-local until dominance is modelled; cross-block rewrites
  need an explicit statement of what makes a substitution valid.
- Document a modelling simplification where it is made, not only in this file.
- The driver's output is a toolchain artifact: canonical syntax, one instruction
  per line, block labels preserved.

### Module granularity

A module's cost is its **work cone**: elaborating it and every module that imports
it.  That cone is also the unit of a parallel lane, so a coarse module is paid by
every lane and serialises work that would otherwise be independent.

- New facts go in the narrowest module that can state them.  A front-end module
  imports and re-exports only what its callers name; `JsonStage2WalkScope` and
  `JsonStage2StringBody` are front-ends over eleven and seven modules, and stay
  that way.
- A module in the hundreds of lines is the default.  A file past about a thousand
  lines states in its header why it is one module — a generated arm family, one
  long tactic block, or a single induction that cannot be split without restating
  its motive — rather than a front-end plus leaves.
- Split when a file holds two concerns whose lemmas never reference each other,
  when a change to one concern re-elaborates the other, or when a doc-only edit
  costs minutes.  Move a lemma down when a lower module cannot use it: import
  direction decides the cone, not ownership.
- Measure the cone after a change — modules re-elaborated and elapsed time — and
  prefer the split that reduces both.
- Reviewers flag a new large module that could be a front-end plus leaves, and a
  lemma placed above the consumer that needs it.
