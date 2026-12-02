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
      "title": "The fast build as the default lane, and the certificate it owes",
      "outcome": "The fast build becomes the gate endpoint's default lane, every number the repository quotes names the build it measured, and the pages state the certification the lane still owes: the C body refinement `flatValidateBody_refines`, with the producer's end-to-end contract additionally taking the premises the obligation page's §6 refuses. The certified route remains `leanllvm_json_pipeline` until that refinement lands.",
      "dependsOn": [
        "P1",
        "P2",
        "P3",
        "P7",
        "P8",
        "P9"
      ],
      "ownedPaths": [
        "docs/json-validate-only-obligation.md",
        "docs/json-native-tape-pipeline.md",
        "docs/json-python-delivery.md",
        "probes/bench/flat/endpoint-build.sh",
        "docs/json-proof-obligations.md",
        "docs/json-endpoint-parity.md",
        "docs/json-cross-library-result.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the gate path naming the proved units and refusing the rest",
        "each measurement record states the build it measured",
        "a reader reaches every claim from the page",
        "the obligation pages name the source scan as reduced to the named lane semantics, not owed",
        "the pipeline page names the scan as reduced to the named lane semantics, with its two owed-link sentences and their dead citation corrected",
        "the pages state the certification the lane owes rather than asserting it"
      ],
      "commit": "JSON: make the fast build the default lane and name its certificate"
    },
    {
      "id": "P5",
      "title": "The walk's per-entry work",
      "outcome": "The Python delivery endpoint's binding term, the walk's per-entry cost, falls so that parity is reachable without an incorrect shortcut; or a ceiling is proved and the goal retired.",
      "dependsOn": [],
      "ownedPaths": [
        "probes/bench/python-delivery/",
        "kernel/json/tape_walk.c",
        "probes/bench/python-delivery/build.sh",
        "probes/bench/python-delivery/ablate/walk_diag.c"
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
        "LeanLLVM/JSON/Utf8Prefix.lean",
        "LeanLLVM/JSON/Refinement/JsonTapeSegment.lean",
        "LeanLLVM/JSON/Refinement/JsonTapeBodyScan.lean"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "the fuel lemma replaces a nine-line argument with two lines per obligation, with a second consumer",
        "the arithmetic kit and the single-instantiation finder are rejected on their measured numbers and recorded as conditional rules",
        "axiom pins within the stated ceiling",
        "in its own module the schema re-measured at about 342 ms to 195-210 ms of tactic execution on the lab, with net lines +6; the 403-to-186 figure was the experiment's own measurement, not this build"
      ],
      "commit": "JSON: add the two proof abstractions the measurements support"
    },
    {
      "id": "P7",
      "title": "The native parser contract",
      "outcome": "The entry-level contract is elaborated and its corollaries derived for a call on arbitrary bytes: success agrees with the reference tape, refusals equal the reference's error, mixed outcomes are impossible, and each resource limit keeps its own public result.",
      "dependsOn": [],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/NativeContract.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the module elaborates verbatim, with the skeleton proved on the reference theorem",
        "success and error corollaries for every outcome arm",
        "an inhabitant is not claimed until the producer, walk and ABI items provide one"
      ],
      "commit": "JSON: state the native parser's contract at the entry"
    },
    {
      "id": "P8",
      "title": "The walk universalized",
      "outcome": "The walk's reachable cursors, grammar stack and emitted prefix are related to the reference parse, and successful writes decode through the native tape's token view including the buffer extent and the record tags.",
      "dependsOn": [
        "P1",
        "P3"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeProducer.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a generic preservation and termination statement consumed by the producer theorem",
        "the five nested empty arrays and the refused all-opens runs in the regression suite",
        "axiom pins within the stated ceiling",
        "the lab measured a general phase-rank theory as 1.8x lines and 2.7x type-check at a mirrored toy; the bespoke rank is the measured-cheaper route"
      ],
      "commit": "JSON: universalize the walk's grammar and writes"
    },
    {
      "id": "P9",
      "title": "The native entry defined",
      "outcome": "A defined native execution at the entry Lean calls: the input-memory relation, the helper contracts, the returned status, the header extent on every path, and the owned result buffer, with replay shown unable to hide a false refusal.",
      "dependsOn": [
        "P7",
        "P8"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/ParseNative.lean",
        "LeanLLVM.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "every observable read in bounds, with the allocation and runtime assumptions explicit",
        "the producer and the reference agree on whether to refuse before replay",
        "axiom pins within the stated ceiling",
        "the lab's reported-view and gate-chain abstractions are available on request (each measured slower today); use them only if P9's proof needs them"
      ],
      "commit": "JSON: define the native entry's execution"
    },
    {
      "id": "P10",
      "title": "One kernel as direct IR",
      "outcome": "A hot kernel is integrated as the direct IR the backend consumes, imported by Lean, linked into the validated entry, and benchmarked on the corresponding executable, with the IR, compiler, flags, objects and comparator run recorded.",
      "dependsOn": [
        "P9"
      ],
      "ownedPaths": [
        "probes/install/direct-ir/",
        "probes/bench/direct-ir/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the exact optimized module Lean imports is the one linked",
        "the proof module re-elaborates and the executable relinks when its IR changes",
        "same-session ratios against the comparator at matching validation and output work"
      ],
      "commit": "JSON: link one hot kernel from its direct IR"
    },
    {
      "id": "P11",
      "title": "The record codec the lab measured",
      "outcome": "One codec over tag and span widths, with projections, round-trip, tag injectivity and span-fit, and the buffer-extent formula as a lemma; instantiated at the tape decoder and the delivery records, replacing duplicated record lemmas.",
      "dependsOn": [
        "P8"
      ],
      "ownedPaths": [
        "LeanLLVM/Refinement/ProofKit/Codec.lean",
        "LeanLLVM/JSON/TapePacked.lean",
        "LeanLLVM/JSON/Refinement/JsonDeliveryProducer.lean"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "the lab measured instance type-checking about fourteen times cheaper than the merged proofs",
        "the extent is a lemma of the codec, not a hypothesis of a structure",
        "the two instances are the tape view and the delivery record unpacking"
      ],
      "commit": "JSON: share one record codec across the tape and the delivery records"
    },
    {
      "id": "P12",
      "title": "Bound the walk's sentinel read",
      "outcome": "The walk never dereferences the sentinel at or past the input's length: every read of the staged stream is bounded, with the end-of-input states reached without a load, and the shipped configurations unchanged in acceptance on the corpus plus the counterexamples that exercise the bound.",
      "dependsOn": [],
      "ownedPaths": [
        "kernel/json/tape_flat_walk.c",
        "kernel/json/tape_abi.c",
        "probes/bench/flat/sentinel-bound.sh",
        "probes/bench/flat/sentinel_check.c",
        "probes/bench/flat/sentinel-bound/",
        "probes/bench/native-tape.sh",
        "LeanLLVM/JSON/Refinement/NativeEntry.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the counterexample that reads past the input under the shipped padded-base setting is in the regression suite",
        "the bounded read's cost is measured against the shipped arm, same session",
        "both validation arms and the corpus stay green, refusals included"
      ],
      "commit": "JSON: bound the walk's reads at the input's end"
    },
    {
      "id": "P13",
      "title": "The walk resumes the reference grammar",
      "outcome": "The native frames are interpreted as pending reference array or object tails: after a successful array element, with any valid outer stack and prior output, the reference continuation resumes at the correct byte and its output gains exactly the records consumed. A comma, a closing bracket, a refusal and end of input are covered, nesting follows by instantiation, and the invariant yields acceptance equivalence and token agreement for the words the producer returned.",
      "dependsOn": [
        "P1",
        "P3",
        "P8"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeArrayResume.lean",
        "tests/tape-array-resume.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the driver lemma resumes at the correct byte with exactly the consumed records",
        "a nested array inside an object follows by instantiation",
        "acceptance equivalence and token agreement for produced words are stated from the invariant",
        "the item lands partial: the after-value drivers, reverse-tail lemmas, both nesting theorems and the from-invariant local results are proved",
        "the unconditional whole-run acceptance equivalence and producer-quantified token agreement remain P17, not claimed",
        "a conditional composition was withdrawn after review found its premise refutable on the fixture"
      ],
      "commit": "JSON: resume the reference grammar from the walk's frames"
    },
    {
      "id": "P14",
      "title": "Genuine halts and genuine refusals",
      "outcome": "Using the landed step_rank and cursor bound, actual halt outcomes differ from the fuel fallback, including errors propagated by walkBody; and every genuine model refusal carries a non-zero status, so ModelRefusalStatus is a theorem rather than a premise. The two statements stay distinct: the fuel fallback already has non-zero status.",
      "dependsOn": [
        "P3",
        "P8"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeOutcome.lean",
        "tests/tape-outcome.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "fuel adequacy proved from step_rank and the cursor bound",
        "ModelRefusalStatus proved from the refusal constructors",
        "the fallback and genuine refusal statements are separate theorems"
      ],
      "commit": "JSON: prove the genuine halts and the genuine refusals"
    },
    {
      "id": "P15",
      "title": "The held-out comparison on the repaired binary",
      "outcome": "The fixed validated entry is run on the same host and in the same session as the comparators with matching output work, and the release decision cites that run's source revision, flags, linked object and executable hashes, per-document ratios and suite aggregate. The historical ratios 0.910 and 0.895 are named as history, not as the repaired binary's result.",
      "dependsOn": [
        "P4",
        "P12"
      ],
      "ownedPaths": [
        "probes/bench/heldout-run.sh",
        "docs/json-competitor-remeasure.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the run records revision, flags, object and executable hashes",
        "per-document ratios and aggregate are from the repaired binary",
        "the release decision names which of the three release conditions each result satisfies"
      ],
      "commit": "JSON: measure the repaired binary against the comparators"
    },
    {
      "id": "P16",
      "title": "The validate-only body's refinement",
      "outcome": "The validate-only body's refinement is **stated**: `flatValidateBody_refines` and the arms obligation are defined, with their supporting facts proved and pinned; the entry seating and the reduction `flatValidateBody_refines_of_arms` are absent, so the obligation is not shown to imply the refinement and C1 is unmet. The lowering gap between the captured fixture and the emitted body is stated where the theorem reads it.",
      "dependsOn": [
        "P2",
        "P4"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeValidateBodyIR.lean",
        "probes/install/ir/json-tape-validate.strip.tsv",
        "probes/install/ir/json-tape-validate.rewrites.tsv"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "both validation arms and the corpus unchanged by the proof's target",
        "the lowering correspondence from the captured fixture to the emitted body is stated, not assumed",
        "partial: the refinement is stated and not proved; the entry and reduction declarations are absent, so C1 is unmet",
        "the module's 13 pins enforce the supporting facts' footprints"
      ],
      "commit": "JSON: state the validate-only body's refinement and its obligation"
    },
    {
      "id": "P17",
      "title": "Resume the whole run",
      "outcome": "The grammar resume closes over the whole run: acceptance equivalence and the producer-quantified token agreement hold universally, from the staging alignment (P6's schema) and the value, scalar, string and object phases. The array/object-tail invariant and both nesting theorems are already proved; this item supplies the remaining phase premises the conditional composition names.",
      "dependsOn": [
        "P3",
        "P6",
        "P13"
      ],
      "ownedPaths": [
        "LeanLLVM/JSON/Refinement/JsonTapeResumeWhole.lean",
        "tests/tape-resume-whole.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the conditional composition's premises are each discharged, not assumed",
        "acceptance equivalence and token agreement proved for the whole run",
        "the phases and staging alignment named in the remainder each have a theorem",
        "partial: both whole-run forms are reduced to one phase-determined premise, ValueResume, with full kernel inhabitants on five fixtures",
        "the unconditional forms remain the remainder (R1 staging alignment and R2-R4 phases), not claimed",
        "two limit controls show the unconditional forms false (capacity-tight and 521-nested), and the premise excludes exactly those"
      ],
      "commit": "JSON: resume the whole run"
    }
  ]
}
```
