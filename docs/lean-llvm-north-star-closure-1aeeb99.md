# Captain’s handoff · Ship the certified native JSON parser for Lean

**6 December 2026 · Baseline `scidonia/lean-llvm` main at `1aeeb99`.**

**Decision.** Keep the fast pinned-IR implementation. Start the next proof at the real entry symbol, `leanllvm_json_tape_native`, and work inward from its outstanding calls. Give packaging and benchmarking to a separate owner immediately. The next merge should connect an actual entry-to-return path. Another isolated grammar lemma has lower priority.

## What counts as reaching the north star

A downstream Lean project installs the package and calls its documented public parser. For **every byte array at `Limits.default`**, under stated runtime, target and allocation assumptions, execution of the linked kernel’s pinned IR terminates with defined memory accesses. A successful call exposes the reference’s ordered tokens, kinds and source spans with buffer extent `16 + 8 * count`. On refusal, the public wrapper returns the reference error, including limit outcomes. The installed kernel meets the frozen six-document performance gates against simdjson and yyjson. One release record identifies the theorem, IR modules, archive, installed route and benchmark.

For this release, specify the **decoded token view** as the supported observation. A promise to third-party consumers about canonical raw tape words needs its own invariant. The current decoder maps multiple raw tags to the same token. [Observable contract](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeNativeObservable.lean)

## Starting position

| Reuse | Remaining obligation |
|---|---|
| `producerSound` proves generic model/reference agreement, including both acceptance directions. | Show that execution of the release entry implements that producer’s public observations. [Producer theorem](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/NativeEntry.lean#L1570) |
| The IR-only build compiles 13 release modules. Archive `17988660…` was reproduced. The first IR build scored 1.0589× simdjson and 0.9672× yyjson. The December 6 executable scored 1.0509× simdjson, worst 1.1905×. | Install the kernel behind the public Lean API and score the final route against both comparators. The December 6 executable has no fresh yyjson score. [First IR run](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/docs/json-tape-ir-g1-result.md) · [Release measurements](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/docs/json-competitor-remeasure.md) |
| Fourteen walk cutpoint statements have proofs. A generic string path writes the expected eight-byte record and preserves memory outside the slot. There are staging, adapter and fuel lemmas. | Reach these cutpoints from the release entry, discharge their call and frame premises, and cover every reachable exit and walk variant. The retained walk function has a synthetic entry and 63 selected blocks. [Walk proof](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeWalkIR.lean#L1698) · [Termination scope](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeIRTermination.lean#L1) |

## Correct the target before handing out proofs

Today `nativeTapeRunIR` computes `packedObject (producerOfOutcome (producer …))`. The current public theorem takes `nativeTapeRunBridge`, an assumption of byte equality between the extern and that Lean computation for every input and every limit tuple. A native implementation that writes a wrong token would falsify this assumption. The release theorem must derive token agreement from execution of the pinned code. [Runner and bridge](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeNativeIR.lean#L53) · [Public theorem](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeNativeIR.lean#L306)

**Captain owns the theorem signature.** Bind the semantic runner to the exact parsed modules in the release manifest, their target layout, and lookup of the exported entry symbol. For arbitrary input and admissible initial memory, establish a completed execution within an input-derived bound. Show that its returned pointer denotes an owned, readable Lean byte array, with its input ownership and caller frame accounted for. Then prove these two observations:

- If the model accepts, native status is zero, the extent is correct, and decoding the native records yields the reference token sequence.
- If the model refuses, the native status is nonzero and the **existing wrapper replay theorem** gives the public error. Derive refusal agreement for malformed input and exceeded limits. State allocator success explicitly wherever the runtime can panic.

If the execution semantics admits choices, cover every allowed execution as well as establishing progress. Parameterize external calls by their independently stated contracts. The final FFI premise may identify the linked symbol and its calling convention, and backend trust may relate compiled code to the pinned IR. A premise asserting that a native parser call returns the model’s JSON answer would leave the central obligation open.

## First integration milestone

**Prove the over-limit exit from the real exported entry to the returned Lean object**, for arbitrary input lengths triggering that guard. This path exercises the adapter, ownership, header allocation, status, return and wrapper replay without first solving the walk. It tests that the new theorem actually starts at the installed symbol. In parallel, start the first successful path with an arbitrary caller state satisfying the walk invariant. Carry it from real dispatch through one record emission to the next reachable state. The over-limit lemma is a first merge. Closure requires the universal theorem across both branches.

## Parallel work orders

| Owner | Scope and merge criterion |
|---|---|
| **Captain / artifact** | Pin a single release manifest. Map every call reachable from the exported symbol to a parsed definition or an external contract. For each normalized fixture, prove transport of the relevant runs to the release blocks or prove directly against those blocks. Record the entry edge and call substitutions as well as the block bodies. Reject a mismatched module or unresolved live call in the integration check. |
| **Adapter / runtime** | Take the over-limit exit first. On the success path, compose the actual callee return with header writes, record extent and the returned Lean allocation. Carry the input’s ownership and disjoint output storage through the call. Return a callable entry theorem parameterized by the staging/walk specification. |
| **Staging / dispatch** | Join the real inline fast entry to the existing block-loop invariant. Cover empty, single-block, multiblock and tail inputs, the actual UTF-8 call and refusal, and the `any_hi` dispatch store. Use the existing policy theorem for raw and escaped noncharacters. Deliver the initialized walk state **and** the memory frame the callee requires. These gaps are inventoried in the module itself. [Staging scope](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/LeanLLVM/JSON/Refinement/JsonTapeStagingIR.lean#L1) |
| **Walk / termination** | Establish `WalkSim` at each reachable variant’s real entry. Compose phase lemmas, including validator calls, guarded and unguarded paths, sentinel states, refusals and return. Reuse shared proofs across variants with checked correspondence. Lift model fuel to a bound on actual IR steps, including internal loops and calls. Deliver a returning walk summary with status, records and frame. |
| **Packaging / remote runner** | Build a clean external Lean client through the package’s documented dependency and import. Make the native archive a tracked link input so incremental builds relink after it changes. Check the link map for the defining archive member and exercise both success and refusal through the public API. The current installed route is still `leanllvm_json_pipeline`. [Route status](https://github.com/scidonia/lean-llvm/blob/1aeeb99424125da8c095a7a7bb12450f4cec766b/docs/contract.md#L2177) |

Each owner works on a task branch and owns separate proof modules. The captain owns changes to shared signatures, the manifest and final assembly. Each merge names the upstream premise discharged and the downstream theorem consuming it. Use fixtures, differential tests and deliberately wrong records to catch broken statements early. Count only general, composable proofs toward coverage.

## Release gate

- [ ] A clean proof build establishes the public contract and termination at default limits from the parsed release entry. Attach the theorem type, transitive axiom report and explicit hypotheses. Audit the hypotheses for assumed parser behavior as well as checking for placeholders.
- [ ] The remaining trust ledger names the backend, linker/loader, FFI, runtime/allocation and intrinsic or semantics assumptions actually used. The theorem covers every reachable parser algorithm under those assumptions.
- [ ] A clean downstream build and a relink after an archive change both resolve the public Lean call to the intended kernel. Record package revision, manifest, archive hash, defining member and executable hashes.
- [ ] On one remote host, score the installed kernel against **both** comparators on the frozen six documents, with matched output work and the existing digest oracle before timing. Require elapsed ours/comparator geometric mean **≤1.10** and every workload **≤1.25** for each comparator. Attach per-document rows, flags and hashes. If a separate benchmark driver is used, show that it imports the same public route and resolves the same kernel as the downstream client.
- [ ] Publish one record joining these results. State precisely which target, public API, input limits and corpus the claim covers.

**Review scope.** Main was rechecked at `1aeeb99`. The timings and existing proof results above are from the repository. This handoff proposes the remaining work. No build, benchmark or installation was rerun for it.

