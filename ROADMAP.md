# Roadmap — the JSON fast paths are correct parsers

The specification is `LeanLLVM/JSON/Spec.lean`: RFC 8259's grammar as an inductive relation
over bytes, plus the character policy. `LeanLLVM/JSON/Correct.lean` proved the **reference
Lean parser** against it in both directions — `parseRef_sound` (a successful parse yields a
tape whose decode is a value the accepted language assigns, and a syntax rejection is a
proof that no value satisfies `ValidDocument`) and `parseRef_complete` (every valid document,
within limits, is parsed to a tape that decodes to it). `tape_valid` and `decodeTape_correct`
establish that the tape carries the meaning.

What is not proved is that the **C producer**, the **delivery walk** and the **Python
builder** implement that reference. They are related to it today by differentials (record and
arena comparators over 270,000 mutations, 16/16 refusals, four-actor digest agreement). Those
are evidence, not proof, and this roadmap closes that gap.

Interfaces between items: the **record contract** (`kernel/json/tape_deliver.h`, fixed at
kickoff), the **reference parser and its Value** (`Spec`/`Parse`/`Tape`, read-only), and the
**pinned fixtures** each item adds under `probes/install/ir/` or `probes/bench/`.

Limits make no validity claim (`parseBytes` documents the asymmetry), and the Python delivery
entry deliberately yields `int`/`float` rather than lexemes. Both are contract sentences, not
proof targets.

```json
{
  "version": 1,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "The builder model was developed against the semantic record stream in its own module; C3 owns that module.",
      "changes": [
        {
          "item": "C3",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "LeanLLVM/JSON/Refinement/JsonBuild.lean",
            "probes/bench/python-delivery/pdjson.c"
          ],
          "to": [
            "LeanLLVM/JSON/Refinement/JsonDeliveryBuild.lean",
            "LeanLLVM/JSON/Refinement/JsonBuild.lean",
            "probes/bench/python-delivery/pdjson.c"
          ]
        }
      ]
    }
  ],
  "collector": "dag/json-correctness",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "items": [
    {
      "id": "C1",
      "title": "C producer refinement",
      "outcome": "Every accepted document's tape records and every refusal's reason and offset are those the reference parser produces, stated as a theorem over a pinned fixture and a model of the producer's staging and record emission.",
      "dependsOn": [],
      "ownedPaths": [
        "kernel/json/tape_flat.c",
        "kernel/json/tape_deliver.h",
        "LeanLLVM/JSON/Refinement/JsonTapeProducer.lean",
        "probes/bench/native-tape/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "#guard-pinned IR fixture for the producer's walk",
        "steps theorem from the fixture to the reference tokens",
        "refusal rows equal on the 16-document refusal set",
        "axiom footprint at propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: model the tape producer against the reference parser"
    },
    {
      "id": "C2",
      "title": "Delivery walk refinement",
      "outcome": "The delivery walk's record stream equals the certified walk's on every accepted document and refuses exactly the same documents, including a Lean statement of the source-span body scan.",
      "dependsOn": [],
      "ownedPaths": [
        "kernel/json/tape_flat_walk.c",
        "kernel/json/tape_bodyscan.h",
        "LeanLLVM/JSON/Refinement/JsonTapeWalk.lean",
        "probes/bench/value-pair/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the representation-or-proof classification of each walk difference",
        "the body-scan spec over a source span, with the surrogate and noncharacter cases",
        "fixture-pinned record equality",
        "axiom footprint at propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: prove the delivery walk refines the certified walk"
    },
    {
      "id": "C3",
      "title": "Builder model",
      "outcome": "A Lean model of the Python builder over delivery records, with a theorem that the objects it constructs are the Spec value the reference produces, and the key-identity contract written down.",
      "dependsOn": [
        "C1"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonDeliveryBuild.lean",
        "LeanLLVM/JSON/Refinement/JsonBuild.lean",
        "probes/bench/python-delivery/pdjson.c"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "records-to-Value model with the stated number rule",
        "fixture-pinned equality against decodeTape of the reference parse",
        "contract sentence for memoised key identity",
        "axiom footprint at propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: model the Python builder against the specification value"
    },
    {
      "id": "C4",
      "title": "Number grammar and conversion",
      "outcome": "The consumer's number check is the reference grammar, and the converted binary64 is the correctly rounded one, stated as theorems rather than bit-comparison tests.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonNum.lean",
        "probes/bench/python-delivery/num_bench.c",
        "probes/bench/python-delivery/num_fuzz.py"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "validator iff the Spec number grammar, on all lexeme shapes",
        "a statement of correct rounding, or the precise gap with its counterexample",
        "the existing 900,000-lexeme bit-comparison as corroboration, not proof"
      ],
      "commit": "JSON: prove the number grammar and rounding against the specification"
    },
    {
      "id": "C5",
      "title": "Contract sentences",
      "outcome": "The three deliberate differences from a strict reference parser are written where a reader meets them: limit outcomes make no validity claim, Python delivery yields values not lexemes, and memoised keys share identity.",
      "dependsOn": [
        "C1",
        "C2",
        "C3",
        "C4"
      ],
      "ownedPaths": [
        "docs/json-proof-obligations.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "each sentence cites the theorem or measurement that supports it",
        "a reader can reach every claim from the page"
      ],
      "commit": "JSON: record the contract sentences for the fast paths"
    }
  ]
}
```
