# The direct-IR installation contract

`probes/install/direct-ir/build.sh` installs the stage-1 classification mask
unit twice: once as the C-compiled `s1_block.o`, and once as the object clang
compiles from `s1_masks.direct.ll`, the proof fixture completed with the
scaffolding the fixture's comment records and `align 1` restored on its two
`<4 x i64>` loads.  This contract pins the three externally visible facts the
installation claims.

```
nix develop -c bash probes/install/direct-ir/contract.sh
```

The run writes its commands and their output as observed to
`contract-record.txt` next to this file — machine paths, user names and process
IDs are retained, not sanitised — and exits 0 only when every expected
observation below holds.  It produces both the green install and the red
provenance refusal in one run.

## D1 — the two arms are one behaviour, and the object is reproducible

`build.sh --both` elaborates `JsonS1MasksDirectIR.lean` (every `#guard` compares
the module's projection, digest and byte length to their pins), builds the C
archive with `probes/bench/native-tape.sh --lib-only`, compiles the module,
derives the IR archive by replacing the C archive's `s1_block.o` member, links
each arm twice, and runs the validated entry's `--suite` on each.

The contract asserts:

* both arms' `--suite` rows are byte-identical and end
  `total=4 agree=4 diagnostic=0 behaviour=0`;
* the manifest's `selection_sha256` equals the sha256 of the delivered
  `selection.env`;
* the IR object built inside the run and the object built again by a second
  `--object-only` invocation are byte-identical, and equal to the run's own
  `ir_object_sha256`; the C archive has no `s1_masks.direct.o` member and the
  IR archive has one and no `s1_block.o`;
* the two links of each arm are identical within the run, the symbol's address
  and size agree between the arms, and the symbol's object body and executable
  body agree between the arms; the linked executable's bytes are not stable
  across separate runs, so only object reproducibility and within-run relink
  identity are asserted;
* the full clang `-S -emit-llvm` emission of `kernel/json/s1_block.c`, fed back
  through `clang -c`, is byte-identical to the C object.

## D2 — the loads require `align 1`; a misaligned call faults

`kernel/json/s1_block.h` promises 64 readable bytes at no alignment.
`unaligned_probe.c` declares that ABI (rather than including the header, so a
changed header cannot make the probe agree with itself), stages every block at
offset 1 of a 96-byte buffer, and prints one row per block and carried state.
Its `--arms` set is the mixed block, the byte sweep, every 4-byte sequence over
the class alphabet, and 4096 splitmix64 blocks, each once per state: 688136
rows.

The contract compiles the committed fixture
`probes/install/ir/json-s1-masks.candidate.ll` as-is — its two loads carry no
alignment field — links the probe against it, and runs `--arms`: the call
faults before printing a row, exit 139 (SIGSEGV).  It links the probe against
the committed module's compile and against the C object, and asserts both
return exit 0 and print byte-identical rows over all 688136 `--arms` rows.

The cut is the fixture's own bytes, which clang compiles despite the
scaffolding the fixture leaves out; the module differs from the fixture by
that scaffolding (target lines, declarations, attribute groups) and by the two
`align 1` fields.  `build.sh` separately performs the same alignment removal
on the module for its own single-block control.

## D3 — the IR archive must carry the IR object

`build.sh --both --ir-object <C object>` substitutes the given file for the IR
archive's member.  The contract passes the C object and asserts the run exits 1
with exactly

```
build: FAIL: provenance: the IR archive does not carry s1_masks.direct.o
```

and does not reach `both arms built and asserted`.  The substituted archive
carries `s1_block.o` and not `s1_masks.direct.o`.  The refusal is about
provenance, not behaviour: the two executables the run linked before the check
still pass `--suite`, with byte-identical rows and
`total=4 agree=4 diagnostic=0 behaviour=0`.

## Pins

`selection.env` pins the module's sha256, Lean digest, character and byte
lengths, the fixture's sha256, the C object's sha256 and size, and the exact
Lean, clang and leanc versions and compile lines.  `build.sh` refuses a
mismatch before doing any work, so a change to the module cannot pass without
moving the pin with it.  `contract-record.txt` is an observation of one run,
not a pin; the pins live in `selection.env` and in
`JsonS1MasksDirectIR.lean`.  The records also carry
`revision_scope=probe paths untracked at this revision; …`: the probe
directories are untracked here, so a record is reproducible from the working
tree, not from committed history alone.

## What this does not prove

The contract checks the compiled object and the linked executable's behaviour
against the C object over a fixed row set.  It does not prove that the object
refines the body's modelled semantics, that the codegen attributes have a
proved meaning, or that the alignment obligation is discharged by a theorem.
The body's refinement is `LeanLLVM.Refinement.s1_masks_refines`; the object is
checked here by compilation, provenance, reproducibility and the differential.
