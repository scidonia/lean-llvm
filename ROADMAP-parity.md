# Roadmap — the fast build becomes the certified default, and the walk reaches parity

The correctness programme proved the fast paths **as models, over captured fixtures**, and recorded at
each claim what is owed. Two obligations stand between that and a certifiable fast build: the UTF-8
gate's facts must be carried onto the tape's string span, and the compiled C must be related to its Lean
models rather than merely captured. A third programme stands beside them: the Python delivery endpoint's
binding cost is the walk's per-entry work, and parity is unreachable without it.

The records this programme starts from are `docs/json-validate-only-obligation.md` (what the
validate-only build owes), `docs/json-proof-obligations.md` (what the fast paths do not claim), and the
performance records named in `docs/json-competitor-remeasure.md`.

```json
{
  "version": 1,
  "collector": "dag/parity",
  "delivery": "branch",
  "items": [
    {
      "id": "P1",
      "title": "Document-to-body transfer",
      "outcome": "The UTF-8 gate's per-character facts are carried onto the tape's string span, as a proved statement: every decoded body the walk revisits is one the gate admitted, character for character.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeValidate.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the transfer stated over the gate's own predicate and the tape's span",
        "the existing body sentence derived from it with no new hypothesis, or every new hypothesis named",
        "axiom footprint within propext, Classical.choice, Quot.sound"
      ],
      "commit": "JSON: carry the UTF-8 gate's facts onto the tape's string span"
    },
    {
      "id": "P2",
      "title": "Compiled body-scan semantics",
      "outcome": "A model of the emitted body-scan loop, and the statement that the compiled tw_body_scan returns what the transcription returns - the 32-byte finder and the vector tail included - proved or reduced to a named instruction semantics.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeWalkRefine.lean",
        "kernel/json/tape_bodyscan.h"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the kernel loop modelled at the instruction boundary the tree already uses",
        "the finder and tail equivalence stated as a theorem, or as a named obligation with a counterexample if false",
        "the existing iff theorems derived from the C-level statement",
        "axiom footprint within the stated ceiling"
      ],
      "commit": "JSON: relate the compiled body scan to its model"
    },
    {
      "id": "P3",
      "title": "Compiled producer staging",
      "outcome": "The producer's staging loop refined universally rather than pinned at one capture, on the same bridge as the scan.",
      "dependsOn": [
        "P2"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeProducer.lean",
        "kernel/json/tape_flat.c"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the staging model derived from the bridge, not from the capture",
        "the capture retained as corroboration, not as the statement",
        "axiom footprint within the stated ceiling",
        "the walk model fuel corrected to a sufficient bound, with accepted and refused nested-array witnesses as regression guards"
      ],
      "commit": "JSON: refine the producer's staging loop"
    },
    {
      "id": "P4",
      "title": "The fast build as the certified default",
      "outcome": "With the owed links discharged, the fast build becomes the certified default, and every number the repository quotes names the build it measured.",
      "dependsOn": [
        "P1",
        "P2",
        "P3"
      ],
      "ownedPaths": [
        "docs/json-validate-only-obligation.md",
        "docs/json-native-tape-pipeline.md",
        "docs/json-python-delivery.md",
        "probes/bench/flat/endpoint-build.sh"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the gate path naming the proved units and refusing the rest",
        "each measurement record states the build it measured",
        "a reader reaches every claim from the page",
        "the obligation pages name the source scan as reduced to the named lane semantics, not owed",
        "the pipeline page names the scan as reduced to the named lane semantics, with its two owed-link sentences and their dead citation corrected"
      ],
      "commit": "JSON: make the proved fast build the certified default"
    },
    {
      "id": "P5",
      "title": "The walk's per-entry work",
      "outcome": "The Python delivery endpoint's binding term, the walk's per-entry cost, falls so that parity is reachable without an incorrect shortcut; or a ceiling is proved and the goal retired.",
      "dependsOn": [],
      "ownedPaths": [
        "probes/bench/python-delivery/",
        "kernel/json/tape_walk.c"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "same-session ratios against the comparator, with the build and compiler named",
        "each rejected step recorded with its measurement",
        "a ceiling, if found, with its witness"
      ],
      "commit": "JSON: cut the walk's per-entry work"
    },
    {
      "id": "P6",
      "title": "The proof kit the experiments measured",
      "outcome": "The two abstractions measured as accelerators are in the tree and used at their sites: the byte-grammar prefix schema for Utf8Char and StrChar, and the strict-advance fuel lemma. The two rejected abstractions are recorded with their measurements and are not built.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/Refinement/ProofKit/",
        "LeanLLVM/JSON/Refinement/JsonTapeSegment.lean",
        "LeanLLVM/JSON/Refinement/JsonTapeBodyScan.lean"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "the prefix schema lowers tactic execution from 403 ms to 186 ms at equal lines, statements unchanged",
        "the fuel lemma replaces a nine-line argument with two lines per obligation, with a second consumer",
        "the arithmetic kit and the single-instantiation finder are rejected on their measured numbers and recorded as conditional rules",
        "axiom pins within the stated ceiling"
      ],
      "commit": "JSON: add the two proof abstractions the measurements support"
    }
  ]
}
```
