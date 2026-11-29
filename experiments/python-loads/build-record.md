# Build record: experimental `loads()` wheel

This is the build-and-check evidence for the sink-driven producer. It records
one build; it is not a timing result and it changes none of the frozen policies
in [`README.md`](README.md).

## 1. Artifact

| item | value |
|---|---|
| source commit built | `3405bd21abc499bb181fb7c7b73a9ea5ec93c1c1` |
| later commits | tests and this record only; the extension sources are unchanged |
| wheel | `leanllvm_json_loads-0.0.1-cp312-cp312-linux_x86_64.whl` |
| wheel sha256 | `f3ea08a9175a0ef0ebfce85d0aa7f6b9986254876c22f4c466a1cf67647f7e9e` |
| wheel size | 89 547 bytes |
| wheel tag | `cp312-cp312-linux_x86_64` (`Root-Is-Purelib: false`) |
| distribution | `leanllvm-json-loads` 0.0.1 |
| runtime dependencies | none |
| build transcript | [`tests/check-transcript.log`](tests/check-transcript.log) |
| pydebug transcript | [`tests/check-pydebug.log`](tests/check-pydebug.log) |

`run-manifest.md` §5 spells the filename `leanllvm-json-loads-…`; PEP 427
normalizes the distribution component in a wheel's filename, so the artifact
is `leanllvm_json_loads-…`. The distribution name, version and tag are the
pinned ones.

The wheel is not byte-reproducible: three builds of the same walk and module
sources produced three digests (`60750e…`, `729ad3…`, `f3ea08…`), because the
wheel's zip members carry build-time timestamps. The digest above identifies
the retained artifact; the source commit identifies the source.

Host-specific paths in the committed transcripts are normalised to
`/…/<build-host>`, `/…/<build-work>` and `/…/<pip-tmp>` at commit time; they
are environment metadata, and the commands and results are otherwise verbatim.

## 2. Interpreter and host

The image carried no Python. The pinned interpreter was built on the build
host from the official CPython 3.12.3 source tarball with the image's clang:

| item | value |
|---|---|
| source tarball | `Python-3.12.3.tgz` sha256 `a6b9459f45a6ebbbc1af44f5762623fa355a0c87208ed417628b379d762dddb0` |
| version | CPython 3.12.3, `sys.version_info[:3] == (3, 12, 3)`, Clang 21.1.8 |
| ABI | `cp312`, `.cpython-312-x86_64-linux-gnu.so` |
| architecture | x86-64, little-endian |
| compiler | clang 21.1.8 (`clang-wrapper-21.1.8`) |
| C library | glibc 2.42 |
| kernel / CPU | 6.18.64, Intel Xeon Platinum 8581C, AVX2 and PCLMUL present |

`ssl` and `ctypes` were not available in this interpreter build; nothing in the
wheel or either check suite needs them.

## 3. Build dependency hashes

The three build wheels were installed into the pinned interpreter and the
build ran with `--no-build-isolation`. `wheel` 0.48.0 requires `packaging`.

```
ca140b45d5325a9478f880e351484f62fef15f336462e449ca0c03c873d589c2  setuptools-84.2.1-py3-none-any.whl
3217dcc807155e45db462d7ef2431f5ddda0d7273b700d05a67b271ceb1287ab  wheel-0.48.0-py3-none-any.whl
29572ef2b1f17581046b3a2227d5c611fb25ec70ca1ba8554b24b0e69331a484  packaging-25.0-py3-none-any.whl
```

The pinned incumbent decoders in `run-manifest.md` §4 were not installed in
this phase.

## 4. Source provenance

The first commit of this branch copies the pinned closure under `walk/`
unmodified; every copied blob matched `run-manifest.md` §2, including the
derivative base `kernel/json/stage2_noevent.c` at
`f69366061255b01f9072ea49f9ae584e1e174217`. The derivative edits only that
unit's output surface (see `walk/stage2_noevent.h`) and adds `walk/loads_run.c`.
Nothing under `kernel/` is edited.

## 5. Compile and link lines

The image's Python was configured with its own default `CFLAGS` (`-g -O3
-Wall`); the pinned `-O2` appears after it on every compile line and wins as
the last optimization option. `-fPIC` is the shared-object requirement; no
other flag differs from `run-manifest.md` §5.

```
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c src/module.c -o build/temp.linux-x86_64-cpython-312/src/module.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/entry.c -o build/temp.linux-x86_64-cpython-312/walk/entry.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/escape.c -o build/temp.linux-x86_64-cpython-312/walk/escape.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/loads_run.c -o build/temp.linux-x86_64-cpython-312/walk/loads_run.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/s1_block.c -o build/temp.linux-x86_64-cpython-312/walk/s1_block.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/stage2_noevent.c -o build/temp.linux-x86_64-cpython-312/walk/stage2_noevent.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -fno-strict-overflow -Wsign-compare -Wunreachable-code -DNDEBUG -g -O3 -Wall -fPIC -Iinclude -Iwalk -I<prefix>/include/python3.12 -c walk/utf8.c -o build/temp.linux-x86_64-cpython-312/walk/utf8.o -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -fPIC
clang -shared -L<zlib>/lib -Wl,-rpath,<zlib>/lib build/temp.linux-x86_64-cpython-312/src/module.o build/temp.linux-x86_64-cpython-312/walk/entry.o build/temp.linux-x86_64-cpython-312/walk/escape.o build/temp.linux-x86_64-cpython-312/walk/loads_run.o build/temp.linux-x86_64-cpython-312/walk/s1_block.o build/temp.linux-x86_64-cpython-312/walk/stage2_noevent.o build/temp.linux-x86_64-cpython-312/walk/utf8.o -o build/lib.linux-x86_64-cpython-312/leanllvm_json_loads/_loads.cpython-312-x86_64-linux-gnu.so
```

## 6. Check results

| check | result |
|---|---|
| wheel builds with the pinned backend and compiler | pass |
| installs into a fresh venv outside the source tree | pass |
| installed stub byte-identical to `loads.pyi`, `py.typed` present | pass |
| Python policy suite, `PYTHONMALLOC=debug -X dev` | 50 tests, OK (1 skipped) |
| C limits/transport suite | all checks pass |
| ASan + UBSan C suite | all checks pass |
| pydebug CPython 3.12.3 suite | 50 tests, OK (skipped=1); total refcount delta 1 over 3000 refusals and 1 over 3000 acceptances |

The Python suite's skipped test is the non-C-locale check: the host's glibc has
no `de_DE.UTF-8`, so the test skips rather than passing vacuously. Locale
independence is structural: numbers are converted with
`PyOS_string_to_double`, which uses the locale-independent correctly rounded
conversion, and no locale-dependent function is called.

The pydebug evidence was produced by a second CPython 3.12.3 build
(`--with-pydebug`, `sys.gettotalrefcount` present), its own
`cp312d` diagnostic wheel, and a fresh venv; the full output is
[`tests/check-pydebug.log`](tests/check-pydebug.log):

```
Ran 50 tests in 0.152s

OK (skipped=1)
[7014 refs, 4120 blocks]
refcount delta refusal 1 acceptance 1
refcount: stable
[12 refs, 10 blocks]
```

The diagnostic C build instruments the derivative units (`walk/loads_run.c`,
`walk/stage2_noevent.c`, and the harness) with ASan and UBSan and the pinned
units with ASan only. The pinned `b8` emitter (`walk/entry.c`) evaluates
`ctz(0)` in the unused slots past a block's count: the stores are slack and the
x86 instruction defines the result, but C does not, so UBSan would report it on
every block with fewer than eight entries. It predates this experiment and the
pinned text is not edited; the exclusion is stated here rather than hidden.

## 7. Policy coverage

| policy | evidence |
|---|---|
| §1 `bytes`-only, positional-only callable; exports | `Surface` tests |
| §1 `JSONDecodeError(ValueError)` with `msg`/`pos`/`reason` | `Surface.test_error_attributes` |
| §2 sink order, spans, offsets, failure channels | `check_walk.c` recorder; `walk/stage2_noevent.c` |
| §2 no close callback on a refusal | `check_walk.c` transport and grammar tests |
| §3.1 UTF-8/RFC 3629, overlong, surrogate bytes, >U+10FFFF | `UnicodePolicy.test_invalid_utf8_is_bad_utf8_at_the_end` |
| §3.1 escapes, surrogate pairs, lone-surrogate refusal | `UnicodePolicy.test_two_character_escapes`, `test_surrogate_pairs_join`, `test_lone_surrogates_are_refused` |
| §3.1 raw controls refused, escaped controls accepted | `UnicodePolicy.test_raw_control_bytes_are_refused` |
| §3.1 noncharacters accepted | `UnicodePolicy.test_noncharacters_are_accepted` |
| §3.1 BOM at offset 0 refused, U+FEFF elsewhere accepted | `UnicodePolicy.test_bom_only_at_offset_zero` |
| §3.2 duplicate keys: first position, last value | `DuplicateKeys` |
| §3.3 exact integers, `-0`, arbitrary length | `Integers`, `Large.test_huge_*`, `NumberGrammar` |
| §3.4 correctly rounded binary64, ties to even | `Floats.test_correct_rounding_ties_to_even` |
| §3.4 signed zero, subnormals, underflow | `Floats.test_negative_zero_keeps_sign`, `test_subnormal_*`, `test_underflow_*` |
| §3.4 overflow refused at the lexeme | `Floats.test_overflow_*` |
| §3.5 input limit before any byte; 2^32 unread | `Limits.test_input_too_long`, `check_walk.c` `limits_test` |
| §3.5 depth boundary and compiled clamp | `Limits.test_depth_boundary`, `check_walk.c` `depth_test`, `capacity_test` |
| §3.5 token limit is per callback | `check_walk.c` `limits_test` with custom limits |
| §3.6 trailing data, empty, whitespace, grammar edges | `Errors` |
| §3.6 partial containers released on every failure path | `Errors.test_partial_containers_then_malformed`, `ReferenceComparison.test_no_partial_release_loop` |
| §4 `walk/` and `src/` present | this tree |
| §6 value/acceptance alignment and named deltas | `ReferenceComparison`, `NumberGrammar`, `DuplicateKeys` |
| §7 GIL held for the whole call, declared | structural: `src/module.c` and the package docstring declare it; no GIL-release call exists on the path and the single-phase module declares no no-GIL slot. This is the declared obligation, not a timing claim. |

The token limit cannot be reached through `loads()` with the frozen limits: a
document of at most 2^20 bytes produces at most 2^20 events, which is the
default `max_tokens`, so exceeding it needs a C caller with a smaller limit.
That path is exercised by the C harness, which asserts the withheld event and
the absence of a close callback.

## 8. Notes and deltas

* An integer lexeme longer than CPython's decimal-string digit cap (4300 by
  default) is converted exactly by combining chunks with arbitrary-precision
  arithmetic; `PyLong_FromString` alone would raise `ValueError`. The stdlib
  decoder has that cap, so this is an integer-value delta from the stdlib for
  such lexemes (the README's "whatever its length" is the policy; `msgspec` is
  the reference that keeps large integers exact).

* `loads_run` stages a zero-padded copy of the document because the stage-1
  SIMD units and the escape expander read past the bytes they name. The copy is
  a validity/decoding window only: plain string, key and number spans borrow the
  caller's immutable `bytes`, and an escaped body is copied into the walk's
  scratch and then into a `str` before the callback returns.

* The UTF-8 stage's zero-padding rule cannot see a truncated final sequence
  when the document ends on a 64-byte boundary; `loads_run` applies the
  document-level finalisation rule, and the boundary case is tested.

* The transcript's two pip notices are environmental and not build failures:
  the interpreter has no `ssl` module, and pip's periodic version check cannot
  reach the index. The build reads only local paths and completed.
  The `initializer-overrides` warnings in the transcript are the pinned escape
  unit's designated-initializer table; they are pre-existing pinned text, not
  the derivative.

* Every policy in `README.md` §3 is implemented. No policy was found
  unimplementable.

* A differential run against the stdlib decoder covered 300 000 random byte
  strings and 120 000 generated-and-mutated documents. Every divergence was one
  of the named deltas (float overflow, lone surrogate escapes, exact integers
  beyond the stdlib's digit cap); no other acceptance, type or value difference
  was found. That run used a local build of the same source commit, not the
  wheel above.
