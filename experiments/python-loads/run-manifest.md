# Run manifest

Revision 1, 2026-11-29. This file is the single pin list for the experiment.
Changing any pinned value is a new revision with a new row; it is never a silent
substitution.

## 1. Upstream

| item | value |
|---|---|
| upstream commit | `fb9124eb915362a75183d57b22c6e8fdc4149ed2` |
| upstream subject | JSON: record why the nesting ticket stays open after a forward accumulator |
| derivative source | `kernel/json/stage2_noevent.c` |
| derivative source blob | `f69366061255b01f9072ea49f9ae584e1e174217` |
| derivative source bytes | 317 lines at the commit above |

The derivative is the copy that lives under `experiments/python-loads/walk/`
once the implementation lands; this commit pins the base it must start from. It
is a derivative of the blobs below and nothing under `kernel/` is edited. Its
diff from these blobs is the implementation change and is reviewed as such; a
changed unit records its new blob beside the pinned original.

## 2. Source closure at `fb9124e`

The blob a `git hash-object` of the copy must equal before its first edit.

```
f69366061255b01f9072ea49f9ae584e1e174217  kernel/json/stage2_noevent.c
16a6fa4aa0010b0bc068800f1f3c675c8455a851  kernel/json/stage2_noevent.h
9b7a446af870bd3daf590241b15a4d582091af19  kernel/json/stage2.c
c09b0e471bcdd6a6e41119ea7267f861164504bc  kernel/json/stage2.h
a5e1a541f6dad8d02b0efb922d82c1ec973b083d  kernel/json/pipeline_noevent.c
95696ec16b099e343208de9eca4dfb48394390cf  kernel/json/pipeline.c
e74b8dca6096dfef9bc10d25cc8350b1c23032e2  kernel/json/pipeline.h
654212854754a12937e5d2c77669416103b571fe  kernel/json/entry.c
674063ce9a31381ecd3391b7f191123939d90b7f  kernel/json/entry.h
879e0f34698193640329b1343f6747d07e706135  kernel/json/s1_block.c
0cff2e8938c898dd3d36aa1d2f3b2f08cf5b8b47  kernel/json/s1_block.h
62f2cce6679330b21ac1d7fc2f41728e19e7170f  kernel/json/s1_block_impl.h
d0f28a3009f6f9fab53059b59a755b3f8295ca5d  kernel/json/utf8.c
0ae4ff931d3d9c7f5d0afbde8679665638803c4b  kernel/json/utf8.h
c17e91bdef6e9b10f729343bc1b6e8e613af27b9  kernel/json/escape.c
d757f1b010c61c22277dd16e3d4b234e26d48adc  kernel/json/escape.h
```

`stage2_noevent.c` is the derivative base; the rest are its include closure.
The derivative must keep the reference language at the deltas named in
`README.md` §6. The blob list is provenance, not a build-time include from
`kernel/`: the experiment builds its own copies.

Pinned-unit finding: `entry.c`'s b8 emitter evaluates `ctz(0)` in unused tail
lanes. It is x86-defined, C-UB, and the pinned text is not edited; the
experiment's diagnostic build instruments pinned units with ASan only. This is
a pre-existing finding surfaced by this experiment, also recorded for the Lean
side.

## 3. Interpreter

| item | pin |
|---|---|
| implementation | CPython, `sys.implementation.name == "cpython"` |
| version | 3.12.3, `sys.version_info[:3] == (3, 12, 3)` |
| ABI tag | `cp312` |
| architecture | `platform.machine() == "x86_64"`, 64-bit little-endian |
| C library | glibc ≥ 2.35 (`yjson` wheel), validated on the target |

3.12.3 is the patch present on the development host on 2026-11-29. A timing
host on a different patch is a new manifest revision, not a silent run. Both
arms of a paired comparison execute in the same process, so the interpreter is
shared; the pin fixes what that process is.

The recorded baseline host is an Intel Core Ultra 7 268V (8 logical CPUs),
pinned to CPU 2, on the interpreter above. `baseline/incumbent-baseline.json`
carries the full environment: interpreter and installed-extension digests, CPU
model and flags, affinity, corpus manifest hash and harness source digests. A
candidate timing host is recorded per session and is not pinned here.

## 4. Incumbent decoders

Installed from [`requirements.txt`](requirements.txt), the uv-compiled pin that
carries hashes for every platform wheel. The cp312 x86-64 artifacts the recorded
baseline used are:

* stdlib `json` — the interpreter itself; `json.loads(data)`.
* `orjson` 3.13.0 — `orjson.loads(data)`.
  wheel `orjson-3.13.0-cp312-cp312-manylinux_2_17_x86_64.manylinux2014_x86_64.whl`
  sha256 `bceadfd314bd238f584fc229a4bbaf0e573597e7a026dec5429fbf29fd66c641`
* `msgspec` 0.23.0 — `msgspec.json.decode(data)`.
  wheel `msgspec-0.23.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl`
  sha256 `c08f294663135183bd633efd843645687285a445054a876c37506d4e9de7d80b`
* `yjson` 0.3.3 — `yjson.loads(data)`.
  wheel `yjson-0.3.3-cp312-cp312-manylinux_2_35_x86_64.whl`
  sha256 `a1b71b2eaddf7201a6cda256bab62a2e43ec17c0600f06434a6b887d946bf9df`

`msgspec` is used untyped: no type argument, no `strict=`/`dec_hook=`. Its base
install has no dependencies; its `toml`/`yaml` extras are not installed.

If the target image cannot load the `yjson` wheel (glibc below 2.35), the
recorded fallback is the sdist `yjson-0.3.3.tar.gz`, sha256
`df24a20646901351ac9d4c423b9cde3f720f103a690a1e7f9f3b083e754fd767`, built with
the pinned compiler below. "Not available" is also an admissible outcome for
this arm, recorded as such; the other two incumbents remain.

The corpus manifest is `manifest.tsv`, sha256
`768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae`.
`python -m bench.corpus verify` regenerates all 24 documents and checks every
manifest column.

## 5. Build

| item | pin |
|---|---|
| build backend | `setuptools==84.2.1`, `wheel==0.48.0`, no build isolation |
| compiler | the image's `clang` from the project's `nix develop` |
| C flags | `-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64` |
| wheel | `leanllvm_json_loads-0.0.1-cp312-cp312-linux_x86_64.whl`, 89 547 bytes |
| wheel sha256 | `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e` |

The digest identifies the retained artifact. The wheel is not byte-reproducible:
three builds of the same sources produced three digests because zip members carry
build times, so the built source commit `3405bd2…` identifies the source. The
recorded build used clang 21.1.8 and glibc 2.42 on a CPython 3.12.3 built from
the official tarball; `build-record.md` carries the tarball hash and the exact
compile and link lines.

The flags are the baseline kernel's (`tests/json-fair/run.sh`); the compiler's
version and the exact compile and link lines are in `build-record.md`. A
different compiler or flag set is a manifest revision.

A candidate timing also supplies a release-build attestation (`mode: release`,
`counters: disabled`, with compiler, flags and artifact sha256). The harness
records the file and its sha256; a run without it is
`candidate-build-not-attested`, never a pass.

The CPU must report the x86-64-v3 feature set and PCLMUL before the SIMD units
are run; the reporting host's flags are recorded, not pinned.

## 6. Integration state

| item | value |
|---|---|
| contract commit | `5fa466ab094011e5878ee495b47438f5ef993683` |
| harness commit | `25fca94b71fd8c4e1bc42178a27819cac96ae635` (`exp/python-bench`, parent `905b806`) |
| producer commit | `6799259d2633d22cd2e5b2899cc31b9729a7e7d0` (built source `3405bd2…`; later commits tests and records) |
| corpus manifest | `768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae` |
| predeclared threshold | `0.90` candidate/best-incumbent geomean, two sessions, in `decision-record.md` |
| measurement gates | two sessions required; sessions must agree on host, corpus and harness digests; 2% incumbent noise gate; release-build attestation |
| recorded baseline host | Intel Core Ultra 7 268V, CPU 2, CPython 3.12.3; `baseline/` |
| candidate wheel | `leanllvm_json_loads-0.0.1-cp312-cp312-linux_x86_64.whl`, 89 547 bytes |
| candidate wheel sha256 | `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e` |
| first candidate timing | `<open>` |

The contract, the harness and the producer are merged into `exp/python-loads`.
The exact integration SHA is the merge commit that contains these three tips; it
is published alongside this revision. A worker checks out that SHA detached and
asserts `git rev-parse HEAD` against it.

## 7. Provenance commands

```
git rev-parse fb9124e
git rev-parse fb9124e:kernel/json/stage2_noevent.c
git rev-parse 905b806
git rev-parse 905b806:experiments/python-loads/manifest.tsv
git hash-object experiments/python-loads/walk/stage2_noevent.c   # once the copy exists
```

The first two reproduce the upstream and derivative pins; the next two
reproduce the harness tip and its corpus manifest; the last must equal the
derivative blob before its first edit.
