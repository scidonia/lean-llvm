# Roadmap — close the native entry from the pinned IR

The closure handoff at `docs/lean-llvm-north-star-closure-1aeeb99.md` states the
remaining release obligation: today's public theorem consumes `nativeTapeRunBridge`,
a byte-equality assumption between the extern and the Lean computation, so a native
implementation that writes a wrong token would falsify the bridge rather than be
caught. The release theorem must derive token agreement from execution of the pinned
IR at the exported symbol `leanllvm_json_tape_native`.

The first integration milestone is the over-limit exit from the real exported entry to
the returned Lean object; it exercises dispatch, ownership, header allocation, status,
return and wrapper replay without the walk. In parallel the first success path carries a
real dispatch through one record emission to the next reachable state. The universal
theorem across both branches closes the release.

The walk item is split: **N6** delivers the conditional `WalkSim` interface at the walk guard
entries (pc 39/43) with the phase and fuel premises explicit, and **N6b** proves the real-entry
prologue, the phase composition through the actual validator calls, and the universal fuel
correspondence. N7 consumes both.

Packaging and benchmarking are separate from the proof work: a clean downstream Lean
client must resolve the public call to the intended kernel, and the installed kernel
must be scored against both comparators on the frozen six documents. The
supported public observation is the decoded token view; canonical raw tape words are
not promised without their own invariant.

```json
{
  "version": 2,
  "collector": "dag/native-entry",
  "base": "8ccd7db",
  "merge": "squash",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop -c lake build",
  "interfaces": [
    {
      "id": "ENTRY",
      "name": "release entry and reachable-call inventory",
      "owner": "N1",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean"
      ]
    },
    {
      "id": "PACKAGE",
      "name": "packaged kernel and downstream link input",
      "owner": "N3",
      "surface": [
        "probes/bench/native-tape-ir.sh",
        "tests/native-client/"
      ]
    },
    {
      "id": "WALKENTRY",
      "name": "WalkSim at each reachable walk entry",
      "owner": "N6",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeWalkEntrySim.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "N1",
      "title": "Pin the release entry and its reachable-call inventory",
      "outcome": "A release manifest names the parsed IR modules, the exported symbol, the target layout and every call reachable from the symbol, each mapped to a parsed definition or a named external contract, with the entry edge and call substitutions recorded; an integration check rejects a mismatched module or an unresolved live call.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryIR.lean",
        "probes/install/ir/tape-native-entry.ll"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the manifest and call inventory are Lean declarations pinned to the fixture bytes",
        "every reachable call maps to a parsed definition or a named external contract",
        "the integration check rejects a mismatched module and an unresolved live call, with a positive control",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: pin the release entry and its call inventory"
    },
    {
      "id": "N3",
      "title": "Package the kernel behind the public Lean API",
      "outcome": "A clean external Lean client builds through the package's documented dependency and import, links the pinned native archive as a tracked link input, resolves the public call to the defining archive member in the link map, and exercises both success and refusal through the public API.",
      "dependsOn": [],
      "ownedPaths": [
        "probes/bench/native-tape-ir.sh",
        "tests/native-client/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a clean downstream build and a relink after an archive change both resolve the public call to the intended kernel",
        "the link map names the defining archive member",
        "one success and one refusal run through the public API",
        "recorded package revision, manifest, archive and executable hashes"
      ],
      "commit": "JSON: package the native kernel behind the public Lean API"
    },
    {
      "id": "N2",
      "title": "Prove the over-limit exit from the exported entry",
      "outcome": "For arbitrary input lengths triggering the over-limit guard, execution from the real exported entry reaches a completed return whose status and extent match the reference refusal, with the returned object owned and the caller frame intact.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "ENTRY"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryOverLimit.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a theorem from the parsed exported entry to the returned Lean object for arbitrary over-limit input",
        "the status, extent and wrapper replay agree with the reference refusal",
        "a negative control rejects a wrong status or extent",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the over-limit exit from the exported entry"
    },
    {
      "id": "N4",
      "title": "Join the fast entry to the staging block-loop invariant",
      "outcome": "The real inline fast entry reaches the staged block-loop invariant for empty, single-block, multiblock and tail inputs, covering the UTF-8 refusal and the any_hi dispatch store, and supplies the initialized walk state and the memory frame the callee requires.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "ENTRY"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryStaging.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "cutpoints from the real dispatch to the block-loop invariant for all four input shapes",
        "the UTF-8 refusal and any_hi dispatch store are covered",
        "the walk state and memory frame are supplied as the callee's premises",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: join the fast entry to the staging block-loop invariant"
    },
    {
      "id": "N6",
      "title": "Establish WalkSim at the real walk entries",
      "outcome": "WalkSim holds at each reachable walk variant's real entry; the phase lemmas compose through validator calls, guarded and unguarded paths, sentinel states, refusals and return, and the model fuel lifts to a bound on actual IR steps including internal loops and calls.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "ENTRY"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeWalkEntrySim.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the conditional WalkSim interface at the walk guard entries (pc 39/43), with the prologue and phase premises explicit",
        "phase lemmas compose to a returning walk summary at supplied phase values",
        "the fuel bound is the conditional ep-form over a supplied summary",
        "a negative control rejects a wrong cutpoint",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: establish WalkSim at the walk guard entries"
    },
    {
      "id": "N6b",
      "title": "Prove the walk entry prologue and the entry-to-dispatch phase",
      "outcome": "From the walk entry label 581 of the flattened walk function, through the 38-instruction prologue to the guard entries (pc 39/43), and through the entry and guard steps to a two-block WalkPhase at dispatch, the fuel bound is stated on actual IR steps with each validator call counted atomically; the returning tail summary is supplied as a premise and owned by N6c.",
      "dependsOn": [
        "N6"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntrySim.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the prologue is simulated block-locally by `blockEntry_run` (EntryRun at the entry label), and `blockEntry_step_guarded`/`_unguarded` reach pc 39 and pc 43, not supplied",
        "the entry-to-dispatch phase composition, with the returning walk summary supplied under a stated contract",
        "the fuel correspondence on the prologue's IR steps, with Calls applications atomic",
        "a negative control rejects a wrong cutpoint or a skipped validator call",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: establish the walk prologue and the entry-to-dispatch phase"
    },
    {
      "id": "N6c",
      "title": "Prove the dispatch-to-close cutpoint chain and a concrete returning walk summary",
      "outcome": "From the dispatch exit, the phase lemmas compose through the validator calls to the walk summary's producer and yield a concrete returning WalkSummary, so no tail is supplied.",
      "dependsOn": [
        "N6b"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryClose.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the phase chain from pc 45/193/196 to pc 280 proved at its cutpoints",
        "a concrete returning WalkSummary produced, not supplied",
        "the fuel bound counts each validator call once, so the body's internal loops are not separately budgeted",
        "a negative control rejects a skipped validator call",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: close the walk from dispatch to its summary"
    },
    {
      "id": "N5",
      "title": "Carry the first success path from dispatch to the next record",
      "outcome": "From a real dispatch under the walk invariant, the walk emits one record and reaches the next reachable state with the frame preserved, as the first composable success cutpoint.",
      "dependsOn": [
        "N4",
        "N6"
      ],
      "consumes": [
        "ENTRY",
        "WALKENTRY"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntrySuccess.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a theorem from real dispatch through one record emission to the next reachable state",
        "the frame outside the record slot is preserved",
        "a negative control rejects a wrong record span",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: carry the first success path to the next record"
    },
    {
      "id": "N7",
      "title": "Prove the native entry's guard and its accepting and refusing arms",
      "outcome": "The exported entry's accepting and refusing arms are proved with the guard, the executed documents' chains and the status-zero/status-one returns, each arm stated at the called block over the caller state and an AbiProducer; the composed public-outcome theorem against the reference is owed by N7b.",
      "dependsOn": [
        "N2",
        "N4",
        "N5",
        "N6",
        "N6b",
        "N6c"
      ],
      "consumes": [
        "ENTRY",
        "WALKENTRY"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryTheorem.lean",
        "docs/json-validate-only-obligation.md",
        "docs/contract.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the accepting and refusing arm theorems on the executed documents, with the guard",
        "the executed chains return status 0 and status 1 at the reported fuel bound",
        "the axiom pins name the module and chain and fall inside {propext, Classical.choice, Quot.sound}",
        "a negative control distinguishes the accepting and refusing returns"
      ],
      "commit": "JSON: assemble the universal entry theorem"
    },
    {
      "id": "N7b",
      "title": "Prove the composed native-entry outcome theorem against the reference",
      "outcome": "For every input within the model's limits, the exported entry's public outcome is the reference outcome: a valid document returns the reference's tape value and the memory at the pointer; an over-limit or refused input returns the reference's public error; every other input is `ub`.",
      "dependsOn": [
        "N7"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeEntryOutcome.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the composed public-outcome theorem (`entry_contract`) assembled from the landed chains",
        "the reference object rows (`entryDocSummary`, `entryDoc_object`) relate the returned object to the reference's value",
        "the universal walk refinement or an explicitly accepted narrowing, stated where the theorem lives",
        "a divergent input produces the refusal, not a hang",
        "axiom pins inside propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: compose the native entry's outcome against the reference"
    },
    {
      "id": "N8",
      "title": "Score and publish the installed release",
      "outcome": "The installed kernel behind the public Lean API is scored against both comparators on the frozen six documents with the digest oracle before timing, and one release record joins the theorem, IR modules, archive, installed route and benchmark with hashes.",
      "dependsOn": [
        "N3",
        "N7",
        "N7b"
      ],
      "consumes": [
        "PACKAGE",
        "ENTRY"
      ],
      "ownedPaths": [
        "docs/json-competitor-remeasure.md",
        "docs/json-certification-gap.md",
        "docs/lean-llvm-native-entry-release.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "per-document rows against simdjson and yyjson on the frozen six documents, same host session",
        "geometric mean at most 1.10 and every workload at most 1.25 for each comparator",
        "the digest oracle agrees before timing; flags, hashes and route recorded",
        "one release record identifying the theorem, manifest, archive, defining member and executable"
      ],
      "commit": "JSON: score and publish the installed native entry"
    }
  ]
}
```
