# The released entry's pin: proved module to executable

`build.sh` is one path from the released JSON entry to a running executable,
with every step recorded by digest.  It builds, verifies its own output, and
publishes `build/pin.env` only if the verification passed; `verify.sh` can be
run at any time against a published pin, and `check.sh` runs the build and the
negative controls.

```bash
nix develop -c bash probes/abi/check.sh      # build + verify + controls
nix develop -c bash probes/abi/build.sh      # build + self-verify, publish
nix develop -c bash probes/abi/verify.sh     # re-check the published pin
```

## The chain

| Step | Artifact | Recorded as |
|---|---|---|
| proved module | `LeanLLVM/JSON/Public.lean` — `parseBytes_default_sound`, `parseBytes_default_complete` | `module_source_sha256` |
| proof artifact | `.lake/build/lib/lean/LeanLLVM/JSON/Public.olean` | `module_olean_sha256` |
| C emission | `.lake/build/ir/LeanLLVM/JSON/Public.c` | `module_c_sha256` |
| object | `.lake/build/ir/LeanLLVM/JSON/Public.c.o.export` | `module_object_sha256` |
| executable | `.lake/build/bin/leanllvm-public-pin` | `executable_sha256`, `executable_bytes` |

The same five steps are recorded for `LeanLLVM/JSON/Parse.lean`
(`region_*`), the module that defines `parseBytes` and whose object the
executable must contain, and for the probe's caller `PinMain.lean`
(`caller_*`).  The module and object paths are pinned as absolute paths; the
pin is a local artifact, like the installation manifest.

`object_compiler`, `link_driver` and `link_command` record the compiler Lake
says it ran, read from the traces it writes beside each artifact.  They are
part of the pin because the same bytes can come from a different driver.

The build's own statements, each a failure rather than a warning:

- the module is re-elaborated from current source: its olean is removed under
  the repository source-elaboration lock and must be rewritten by the run
  (`-nt` the run's stamp), so the olean is Lake's elaboration of the pinned
  text and not an olean another process left behind;
- `PinCheck.lean` is elaborated against the built olean and its output is
  pinned; both release theorems must report the footprint
  `[propext, Quot.sound]` and `sorryAx` is refused;
- the caller's emitted C contains a call to a `parseBytes` symbol, and that
  symbol is defined by the region object;
- the link response file names the module's, the region's and the caller's
  objects;
- the target triple and data layout are clang's, the compiler flags are
  `leanc --print-cflags`, and a `-march`/`-mavx`/`-msse`/`-mfma`/`-mtune` flag
  that appears without being named in `target_features` fails;
- the executable is ELF64, its machine agrees with the pinned triple, and its
  ELF notes are pinned;
- the program answers its own committed input with an `ok` outcome.

## What `verify.sh` re-establishes

Every field is compared with a file or a tool read now, never with another
field:

- each named source, olean, C, object and executable hashes to its digest;
- each of the three objects re-derives from its pinned emitted C under the
  compile command Lake recorded in the object's own trace, byte for byte;
- the executable relinks from its response file and the bytes match — so the
  executable is a function of exactly the pinned object set and the
  toolchain's libraries (the link is deterministic on this toolchain; the
  check has to fail rather than pass on a nondeterministic link, and does);
- the link-input set, every object with its digest, digests to
  `link_inputs_sha256` and has `link_object_count` members;
- the compiler Lake recorded for the three objects (`object_compiler`) and for
  the link (`link_driver`, `link_command`) is the pinned one, and the drivers
  are `leanc`;
- the target, layout, flags, ELF facts, theorem-check output, toolchain
  revision and program output are unchanged.

`check.sh` tampers with the executable, the module olean, the module C, the
region object, the module source and the link response file one at a time and
requires the pin to be refused each time, then restores it; it also points the
region object's recorded compile command at a different translation unit while
leaving the C and the object untouched, so only the re-derivation step can
catch that case.

## Normalisations

None.  The path is Lean source, Lean's C backend emission, `leanc`, Lake's
link; no IR text is parsed, stripped or rewritten, and no fixture normalisation
sits between the proved function and the linked code.  This is the difference
from the kernel units in `probes/install/ir/`: those compile a captured and
normalised IR fixture (`capture-s1-masks.sh` and its companions record the
removals), so their pin has a normalisation row to carry.  `normalisation` says
this in the pin.

## The trust this does not close

The pin is not the theorem.  It identifies the artifact for which the release
claim is made:

- **L2, compiler and FFI (native compilation).**  Lean's C backend, `leanc`,
  the assembler and linker preserve the function's meaning; the pin shows the
  object is the compilation of the pinned C, and the C is the backend's
  emission for the pinned module.  `docs/contract.md` rows 8 and 9 are the
  ledger entries; the Lean/C ABI and runtime are trusted.
- **L3, artifact correspondence.**  The proved function is the module's
  `parseBytes`; the running function is the symbol the caller's emitted C
  calls.  The pin ties the two through one source, one olean and one object,
  and names the symbol (`abi_parse_symbol`) and the call site (`abi_call`).

A caller that links this executable still relies on the toolchain's own
correctness, not on a theorem about machine code.

## The `CC` fix

Lake compiles the emitted C and links the executable with `$CC`.  The image
exports `CC=gcc`; the recorded failure is a gcc link of an artifact whose
closure pulls a `libLeanExport.a` member, which the link scans after its only
`-lLean` group and whose Lean runtime references then stay undefined.  The dev
shell exports `CC=leanc` (`flake.nix`), the toolchain's own driver, and
`AGENTS.md` "Toolchain" carries the symptom and the reason.  `build.sh` refuses
any other compiler before Lake runs, so a caller that has overridden `CC` gets
the reason instead of a link error.

The pin does not merely trust the shell: it records the compiler Lake says it
used.  `object_compiler` (from the three objects' traces) and `link_driver` and
`link_command` (from the executable's trace) are fields, and `verify.sh`
requires all four to match and the drivers to be `leanc`.  `build.sh` removes
the pinned objects and the executable with its trace before building, so the
provenance it records is this run's.  This matters even though the bytes
coincide on this image: a gcc-linked executable has the same digest as the
leanc-linked one here, and the link trace is what distinguishes them.  A
`CC=gcc` relink is refused by `link_driver`, and the shell's `CC=leanc`
relinks to the pinned bytes.

On an image whose gcc driver cannot link the object set at all, the failure is
an undefined-reference error at link; `check.sh` accepts either shape of the
defect and treats the relink under `leanc` as the positive control.

## Files

- `PinMain.lean` — the caller: reads one document, prints one line for all
  three outcome shapes (`ok`, `invalid`, `limit`).
- `PinCheck.lean` — the theorems' signatures and axiom footprint.
- `lib.sh` — the shared field list, digest, trace-replay, link-input and CC
  helpers.
- `inputs/` — one dense document, one invalid document and one beyond
  `Limits.default.maxDepth`.
