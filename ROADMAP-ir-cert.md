# Roadmap — certify the native tape entry at its LLVM IR

The measured native lane is already fast enough and its archive can be built
from pinned LLVM IR instead of C. The remaining question is behavioral: does
that IR implement the model `NativeParserCorrect` states, on the admitted input
domain, and does it terminate?

The first slice is done. `probes/bench/native-tape-ir.sh` captures the scored
configuration and builds the archive from its modules with no C compile;
`docs/json-tape-ir-g1-result.md` records the score and the first optimized-walk
cutpoint. The pinned walk is not wholly inside the current reader’s fragment:
the function carries `switch` terminators and call attribute-group references,
and the proved string step begins at block 160 rather than the switch. That gap
sets the first item.

The target remains the pinned `-O3` IR already measured. A proof-friendly
rewrite is not authorized by this roadmap; if a slice cannot model a construct,
the construct is modelled or named, not assumed away.

The model side is settled: `producerSound` and `NativeParserCorrect` exist, and
`NativeRunObservable` is the premise the entry theorem consumes. The IR work is
to inhabit that premise, prove termination, and bind the proof-visible entry to
the extern.

The staging gate refusal is split into one item per refusal arm and one
assembly item. Proving the whole statement in one module reached an elaboration
wall inside each arm separately; the input-bound arm now closes green and
pinned, and the wall's cause is known — a definitional equality stated across
hoisted state definitions must be discharged by naming that chain, not by
`rfl`. A per-arm item owns its arm's module and restates the frozen conjunct it
proves; the assembly item proves `staging_gate_refusals` from the three arm
theorems, keeping the public theorem's signature byte-identical to the frozen
record. No arm may edit the base, the fixture, or another arm's module.

The staging walk and loop rows share one gate invocation proof — the path from
the entry state to pc "80" with its denotations, prefix arms, shared tail and
`StageGateHead` — and that is the section that failed to elaborate in both
assembled modules. It is its own item (`S1G`, `GateRun.lean`), and both the loop
run and the walk side consume its public statement rather than a vendored copy.
The walk side is split again: the loop, exit and single-block assembly
(`S1C9A`, `LoopWalk.lean`) and the final `staging_walk_supply` assembly
(`S1C9`).

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "A Term.switch constructor forces the printer, constant folder and ITree bridge to add a case; keep the switch in the AST",
      "changes": [
        {
          "item": "F1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "LeanLLVM/Syntax.lean",
            "LeanLLVM/Parser.lean",
            "LeanLLVM/Semantics.lean",
            "LeanLLVMTest/Core.lean"
          ],
          "to": [
            "LeanLLVM/Syntax.lean",
            "LeanLLVM/Parser.lean",
            "LeanLLVM/Semantics.lean",
            "LeanLLVMTest/Core.lean",
            "LeanLLVM/Printer.lean",
            "LeanLLVM/Transform/ConstantFold.lean",
            "LeanLLVM/ITree/Bridge.lean"
          ]
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "The Term.switch constructor forces six further exhaustive match sites; record them in F1 ownership before verification",
      "changes": [
        {
          "item": "F1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "LeanLLVM/Syntax.lean",
            "LeanLLVM/Parser.lean",
            "LeanLLVM/Semantics.lean",
            "LeanLLVMTest/Core.lean",
            "LeanLLVM/Printer.lean",
            "LeanLLVM/Transform/ConstantFold.lean",
            "LeanLLVM/ITree/Bridge.lean"
          ],
          "to": [
            "LeanLLVM/Syntax.lean",
            "LeanLLVM/Parser.lean",
            "LeanLLVM/Semantics.lean",
            "LeanLLVMTest/Core.lean",
            "LeanLLVM/Printer.lean",
            "LeanLLVM/Transform/ConstantFold.lean",
            "LeanLLVM/ITree/Bridge.lean",
            "LeanLLVM/ITree/Interpret.lean",
            "LeanLLVM/Transform/FoldBranches.lean",
            "LeanLLVM/Refinement/PathTransport.lean",
            "LeanLLVM/Refinement/Relation.lean",
            "LeanLLVM/JSON/Refinement/JsonUnitContracts.lean",
            "LeanLLVM/JSON/Refinement/JsonStage2WalkScopeBudget.lean"
          ]
        }
      ]
    }
  ],
  "collector": "dag/parity",
  "base": "1b251d5",
  "merge": "squash",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop -c lake build",
  "interfaces": [
    {
      "id": "IRFRAG",
      "name": "IR switch and attribute semantics",
      "owner": "F1",
      "surface": [
        "LeanLLVM/Syntax.lean",
        "LeanLLVM/Parser.lean",
        "LeanLLVM/Semantics.lean"
      ]
    },
    {
      "id": "WALKREL",
      "name": "optimized walk cutpoint relation",
      "owner": "W1",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeWalkIR.lean"
      ]
    },
    {
      "id": "STAGEREL",
      "name": "staging IR relation",
      "owner": "S1B",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/Base.lean"
      ]
    },
    {
      "id": "ABIOBS",
      "name": "adapter observable relation",
      "owner": "A1",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeAbiIR.lean"
      ]
    },
    {
      "id": "TERMREL",
      "name": "IR termination measure",
      "owner": "T1",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeIRTermination.lean"
      ]
    },
    {
      "id": "ENTRYOBS",
      "name": "proof-visible native entry",
      "owner": "O1",
      "surface": [
        "LeanLLVM/JSON/Refinement/JsonTapeNativeIR.lean",
        "LeanLLVM/JSON/ParseNative.lean"
      ]
    }
  ],
  "items": [
    {
      "id": "F1",
      "title": "Model the pinned walk's switch and attribute surface",
      "outcome": "The reader and semantics accept and interpret the pinned walk's switch terminators and the call/parameter attribute-group references it carries, or refuse a construct the model deliberately excludes by a named rule; the pinned walk's reachable blocks can be parsed without hand-extracting them.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/Syntax.lean",
        "LeanLLVM/Parser.lean",
        "LeanLLVM/Semantics.lean",
        "LeanLLVMTest/Core.lean",
        "LeanLLVM/Printer.lean",
        "LeanLLVM/Transform/ConstantFold.lean",
        "LeanLLVM/ITree/Bridge.lean",
        "LeanLLVM/ITree/Interpret.lean",
        "LeanLLVM/Transform/FoldBranches.lean",
        "LeanLLVM/Refinement/PathTransport.lean",
        "LeanLLVM/Refinement/Relation.lean",
        "LeanLLVM/JSON/Refinement/JsonUnitContracts.lean",
        "LeanLLVM/JSON/Refinement/JsonStage2WalkScopeBudget.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a parse of the pinned walk module, or a named refusal for each construct left outside the fragment",
        "switch selection and fallthrough agree with the pinned text on concrete arms",
        "the existing core parse/run guards still pass",
        "no sorry, admit or native_decide; axiom pins for any new soundness statement"
      ],
      "commit": "JSON: model the switch and attribute surface of the pinned walk"
    },
    {
      "id": "W1",
      "title": "Compose the optimized walk",
      "outcome": "Every reachable walk cutpoint composes through the shared simulation relation: the value dispatch reaches the string path, the body-validator branch and sentinel states are covered, and the run reaches an outcome with the record buffer and frame stated.",
      "dependsOn": [
        "F1"
      ],
      "consumes": [
        "IRFRAG",
        "WALKREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeWalkStringCut.lean",
        "LeanLLVM/JSON/Refinement/JsonTapeWalkIR.lean",
        "probes/install/ir/tape-flat-walk-string-cut.ll",
        "probes/install/ir/tape-flat-walk.ll"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "cutpoint lemmas for dispatch, string, container and sentinel paths",
        "composition to the walk's refusal/accept outcome",
        "the pinned fixture parses to the AST the relation is stated over",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: compose the optimized walk cutpoints"
    },
    {
      "id": "S1B",
      "title": "Split the staging scaffold into a statement base",
      "outcome": "The staging definitions, frozen statements, fixture and the closed C5/support proofs live in JsonTapeStaging/Base.lean; the base builds green and the seven remaining ledger rows are separate modules.",
      "dependsOn": [
        "F1"
      ],
      "consumes": [
        "IRFRAG"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/Base.lean",
        "probes/install/ir/tape-flat-staging.ll"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Base.lean builds green with the C5/support proofs",
        "the frozen statements and fixture are byte-identical to the canonical scaffold",
        "no sorry for a closed base row; axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: split the staging scaffold into a statement base"
    },
    {
      "id": "S1C3",
      "title": "Assemble the staging gate refusals",
      "outcome": "staging_gate_refusals (C3) is proved in Refusals.lean from the three per-arm modules, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1C3A",
        "S1C3B",
        "S1C3C"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/Refusals.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "staging_gate_refusals (C3) is proved in Refusals.lean from the three per-arm theorems, with its axiom pin",
        "its module imports only Base.lean and the three per-arm modules, and builds with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: assemble the staging gate refusals"
    },
    {
      "id": "S1C3A",
      "title": "Prove the staging gate input-bound refusal",
      "outcome": "The input-bound arm of staging_gate_refusals is proved in RefusalsArm1.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/RefusalsArm1.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the input-bound arm theorem is proved in RefusalsArm1.lean against the frozen base, with its axiom pin",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging gate input-bound refusal"
    },
    {
      "id": "S1C3B",
      "title": "Prove the staging gate byte-order-mark refusal",
      "outcome": "The byte-order-mark arm of staging_gate_refusals is proved in RefusalsArm2.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/RefusalsArm2.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the byte-order-mark arm theorem is proved in RefusalsArm2.lean against the frozen base, with its axiom pin",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging gate byte-order-mark refusal"
    },
    {
      "id": "S1C3C",
      "title": "Prove the staging gate allocation-failure refusal",
      "outcome": "The malloc-failure arm of staging_gate_refusals is proved in RefusalsArm3.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/RefusalsArm3.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the malloc-failure arm theorem is proved in RefusalsArm3.lean against the frozen base, with its axiom pin",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging gate allocation-failure refusal"
    },
    {
      "id": "S1C12",
      "title": "Prove the staging loop entry",
      "outcome": "stageLoop_entry (C12) is proved in LoopEntry.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopEntry.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageLoop_entry (C12) is proved in LoopEntry.lean against the frozen base, with its axiom pin.",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging loop entry"
    },
    {
      "id": "S1C7",
      "title": "Prove the staging loop exit",
      "outcome": "stageLoop_exit (C7) is proved in LoopExit.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopExit.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageLoop_exit (C7) is proved in LoopExit.lean against the frozen base, with its axiom pin.",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging loop exit"
    },
    {
      "id": "S1C11",
      "title": "Prove the staging loop empty case",
      "outcome": "stageLoop_empty (C11) is proved in LoopEmpty.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1C3"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopEmpty.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageLoop_empty (C11) is proved in LoopEmpty.lean against the frozen base, with its axiom pin.",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging loop empty case"
    },
    {
      "id": "S1C6",
      "title": "Prove the staging loop step",
      "outcome": "stageLoop_step (C6) is proved in LoopStep.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1C12",
        "S1C7"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopStep.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageLoop_step (C6) is proved in LoopStep.lean against the frozen base, with its axiom pin.",
        "its module builds against Base.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging loop step"
    },
    {
      "id": "S1C8",
      "title": "Prove the staging loop run",
      "outcome": "stageLoop_run (C8) is proved in LoopRun.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1C12",
        "S1C7",
        "S1G"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopRun.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageLoop_run (C8) is proved in LoopRun.lean against the frozen base, with its axiom pin.",
        "its module builds against Base.lean and GateRun.lean with no sorry",
        "it uses the public stageGate_run from GateRun.lean rather than a vendored gate proof",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging loop run"
    },
    {
      "id": "S1G",
      "title": "Prove the staging gate invocation",
      "outcome": "stageGate_run is proved in GateRun.lean against the frozen base: the gate path from EntryState to pc \"80\" with its denotations, prefix arms, shared tail and StageGateHead, with its axiom pin.",
      "dependsOn": [
        "S1B"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/GateRun.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stageGate_run is proved in GateRun.lean against the frozen base with its axiom pin",
        "the gate denotations, prefix arms, shared tail and StageGateHead elaborate from Base alone with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging gate invocation"
    },
    {
      "id": "S1C9",
      "title": "Assemble the staging walk supply",
      "outcome": "staging_walk_supply (C9) is proved in WalkSupply.lean from the gate invocation and the walk assembly, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1G",
        "S1C9A"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/WalkSupply.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "staging_walk_supply (C9) is proved in WalkSupply.lean from the public stageGate_run (S1G) and the walk assembly (S1C9A), with its axiom pin",
        "its module builds against Base.lean, GateRun.lean and LoopWalk.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: assemble the staging walk supply"
    },
    {
      "id": "S1C9A",
      "title": "Prove the staging walk assembly",
      "outcome": "The loop, exit and single-block assembly needed by staging_walk_supply is proved in LoopWalk.lean against the frozen base, with its axiom pin.",
      "dependsOn": [
        "S1B",
        "S1C6",
        "S1C12",
        "S1C7",
        "S1G"
      ],
      "consumes": [
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStaging/LoopWalk.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the walk assembly is proved in LoopWalk.lean against the frozen base with its axiom pin",
        "its module builds against Base.lean and GateRun.lean with no sorry",
        "axiom pin within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the staging walk assembly"
    },
    {
      "id": "S1",
      "title": "Certify the staging IR",
      "outcome": "The reachable staging IR implements stage/kStage, including the block loop, dispatch, tail handling and refusal paths, and supplies the walk's staged inputs.",
      "dependsOn": [
        "S1B",
        "S1C3",
        "S1C6",
        "S1C7",
        "S1C8",
        "S1C9",
        "S1C11",
        "S1C12"
      ],
      "consumes": [
        "IRFRAG",
        "STAGEREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeStagingIR.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a loop invariant over the 64-byte block walk",
        "dispatch and refusal paths related to the model",
        "the staged entry/escape arrays are the walk's preconditions",
        "axiom pins within propext, Classical.choice, Quot.sound",
        "the front-end imports Base and every row; the staging module builds with no sorry",
        "both final reviews accept the delivered bytes"
      ],
      "commit": "JSON: prove the staging IR implements its model"
    },
    {
      "id": "A1",
      "title": "Prove the adapter IR",
      "outcome": "The reachable adapter IR produces the observable status, extent and record-token view on an acceptance, and the observable refusal status, with the input frame and output object relation stated.",
      "dependsOn": [
        "F1"
      ],
      "consumes": [
        "IRFRAG",
        "ABIOBS"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeAbiIR.lean",
        "probes/install/ir/tape-abi.ll"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "allocation size and header status proved for both paths",
        "record-copy and token-view relation",
        "the input is not read after release and the returned object is fresh",
        "a negative control rejects a wrong extent or status",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the adapter IR's observable object"
    },
    {
      "id": "T1",
      "title": "Prove IR termination",
      "outcome": "The staging, walk and adapter runs terminate within bounds derived from the input and limits, with the six sentinel states and every loop measure stated; JSON refusal, allocation failure and fuel exhaustion remain distinct.",
      "dependsOn": [
        "W1",
        "S1"
      ],
      "consumes": [
        "WALKREL",
        "STAGEREL",
        "TERMREL"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeIRTermination.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a fuel bound and a proof the run reaches an outcome within it",
        "loop measures for the block walk and the walk state machine",
        "sentinel and allocation paths covered",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the native IR terminates within its bounds"
    },
    {
      "id": "O1",
      "title": "Inhabit the observable contract",
      "outcome": "NativeRunObservable is inhabited from the staged, walked and packed IR, NativeParserCorrect follows, and the Lean entry is a proof-visible definition whose extern replacement is a single named bridge.",
      "dependsOn": [
        "A1",
        "T1"
      ],
      "consumes": [
        "ABIOBS",
        "TERMREL",
        "ENTRYOBS"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeNativeIR.lean",
        "LeanLLVM/JSON/Refinement/JsonTapeNativeObservable.lean",
        "LeanLLVM/JSON/ParseNative.lean",
        "LeanLLVM.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a proof of NativeRunObservable at Limits.default from the IR composition",
        "NativeParserCorrect from the existing observable theorem",
        "the old trust bundle and the new observable route remain distinguishable",
        "the extern bridge is one explicit premise, not an axiom",
        "axiom pins within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: inhabit the native entry's observable contract from IR"
    },
    {
      "id": "C1",
      "title": "Re-certify the IR-built release",
      "outcome": "The final revision is rebuilt from the pinned IR, scored on the frozen corpus, and documented with the theorem, build and benchmark records identifying the same artifact and the remaining backend, FFI, runtime and model-fidelity assumptions named.",
      "dependsOn": [
        "O1"
      ],
      "consumes": [
        "ENTRYOBS"
      ],
      "ownedPaths": [
        "docs/json-tape-ir-g1-result.md",
        "docs/json-certification-gap.md",
        "docs/json-native-tape-pipeline.md",
        "docs/json-validate-only-obligation.md",
        "docs/json-competitor-remeasure.md",
        "probes/bench/native-tape-ir.sh"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "an IR-built archive and linked executable with recorded hashes",
        "the frozen corpus gate re-run on that executable",
        "the release record names the theorem and the remaining premises",
        "the C equality names are retired from the certified path"
      ],
      "commit": "JSON: re-certify the native entry at its pinned IR"
    }
  ],
  "settlements": [
    {
      "interface": "IRFRAG",
      "commit": "b4adccca32"
    }
  ]
}
```
