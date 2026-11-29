# An experimental `loads()` from the native JSON walk

Experimental branch material. It freezes one callable, one sink interface, and
the document language the callable accepts. It claims **no correctness**: the
verified parser at upstream `fb9124e` is the offline semantic reference where
the two languages agree, and every disagreement is named in §6.

This commit is the contract. The derivative walk and the CPython builder land
under `walk/` and `src/`; their upstream blobs are pinned in
[`run-manifest.md`](run-manifest.md).

## 1. The frozen callable

```python
import leanllvm_json_loads

value = leanllvm_json_loads.loads(data)   # data: bytes
```

* `loads(data: bytes, /) -> None | bool | int | float | str | list | dict`.
  One positional argument, no keyword arguments, no options, no hooks.
* `data` must be `bytes`. `bytearray`, `memoryview`, `str` and every other type
  raise `TypeError`; there is no implicit encode and no copy.
* The result contains only the seven types above. `dict` preserves
  first-insertion order.
* A refused document raises `leanllvm_json_loads.JSONDecodeError`, a
  `ValueError` subclass with `.msg: str`, `.pos: int` and `.reason: str`.
  Nothing else about the exception is promised (no `.doc`, no `.lineno`).
* Allocation failure raises `MemoryError`; it is not a `JSONDecodeError`.
* The GIL is held for the whole call (see §7).

Module and distribution names are part of the freeze:
`leanllvm_json_loads` and `leanllvm-json-loads`. The stub
[`loads.pyi`](loads.pyi) is the copy that ships as
`leanllvm_json_loads/__init__.pyi`.

## 2. The sink interface

The walk builds no value and allocates nothing. It delivers the document to one
sink, one callback per event:

```
value  := open_object member* close_object
        | open_array value* close_array
        | string | number | boolean | null
member := key value
```

The declaration is [`include/loads_sink.h`](include/loads_sink.h). The whole
interface, on one screen:

* **Order.** Synchronous, document order, GIL held; whitespace is never
  delivered.
* **Shape.** Exactly one value tree per successful call. On a refusal or a
  non-OK sink return no further callback is made, and open containers are not
  closed; the builder unwinds its own stack.
* **`LOADS_SPAN_INPUT`.** `p` borrows the caller's `data`: immutable for the
  call, valid until `loads_run()` returns. Copy what you keep.
* **`LOADS_SPAN_SCRATCH`.** `p` is an escape-decoded body in the walk's scratch:
  valid only until the callback returns; the next escaped body overwrites it.
  Copy what you keep.
* **Spans.** Length-delimited, may contain `0x00`, non-NULL `p` when `n == 0`.
  `key`/`string` bodies are decoded, valid UTF-8 and surrogate-free, because the
  walk refuses those before the callback. A `number` span is always
  `LOADS_SPAN_INPUT` and is the source lexeme, never a double.
* **`offset`.** The bracket byte for a container event; the first lexeme byte
  for number/boolean/null; the first body byte for key/string (after the opening
  quote; for an empty body, the closing quote's offset).
* **Failure.** A non-OK return stops the call. `LOADS_SINK_NO_MEMORY` becomes
  `MemoryError`; `LOADS_SINK_ABORT` becomes the builder's own error. The sink
  never decides document validity; the value-layer rules in §3.3–§3.4 run in the
  builder.

`boolean` passes `0` or `1` in an `int`, not a C `bool`.

## 3. Policies

### 3.1 Unicode

* The whole document must be valid UTF-8 per RFC 3629. Overlong encodings,
  encoded surrogate code points (`ED A0..BF`) and code points above U+10FFFF are
  refused as `bad_utf8`.
* String and key bodies accept the two-character escapes
  `\" \\ \/ \b \f \n \r \t` and `\uXXXX`. A high surrogate followed immediately
  by a low `\u` escape becomes one code point; a high surrogate without that
  companion, and a lone low surrogate, are refused as `unpaired_surrogate`.
* Every returned `str` is well-formed Unicode and contains no surrogate code
  point. There is no surrogate-escape representation in the result.
* **Noncharacters are accepted**: U+FDD0–U+FDEF and U+`xx`FFFE/U+`xx`FFFF. This
  is the one acceptance delta from the reference parser, whose `CharAllowed`
  excludes them. All four measured decoders accept them (Appendix A).
* Raw control bytes `0x00`–`0x1F` inside a string are refused as
  `control_character`; their escaped forms are accepted, including `\u0000`.
* A byte-order mark at offset 0 is refused as `byte_order_mark`; U+FEFF anywhere
  else, including inside a string, is an ordinary accepted scalar.

### 3.2 Duplicate keys

An object member repeated by decoded `str` equality keeps its **first insertion
position** and takes its **last value**. The rule is recursive. All four measured
decoders behave this way. The reference tape keeps an ordered member list, so
duplicates are adjudicated by these decoders, not by the reference parser.

### 3.3 Integer precision

An integer lexeme (`-?(0|[1-9][0-9]*)`, no `.`, `e` or `E`) becomes a Python
`int` of arbitrary precision, exactly, whatever its length. It is never routed
through a float. `-0` is the integer `0`.

Measured divergence (Appendix A): orjson 3.13.0 and yjson 0.3.3 decode a
30-digit integer as binary64; the stdlib decoder and msgspec keep it exact.
Integer values beyond 2⁵³ are therefore compared with the stdlib decoder and
msgspec, and the two demoting decoders are recorded as type-different, not as a
failure of `loads`.

The stdlib decoder itself refuses an integer lexeme longer than its
decimal-string digit cap (4300 by default). The prototype stays exact by
converting in chunks, so such a lexeme is a named value delta from the stdlib;
msgspec keeps it exact and is the reference alongside the contract.

### 3.4 Float precision and overflow

A lexeme containing `.`, `e` or `E` becomes a binary64 at the value layer,
correctly rounded with ties to even, independent of `LC_NUMERIC` (`.` is the only
decimal separator the grammar admits). Negative zero keeps its sign; subnormals
are rounded, not flushed; underflow yields ±`0.0`.

If correct rounding yields ±infinity, the call is refused as `float_overflow`
and produces no value. `loads` never returns an infinite or NaN float, and never
invents a value the lexeme does not denote.

Measured: the stdlib decoder returns `inf`; orjson, msgspec and yjson refuse.
This policy matches the three. `strtodSpec` in `LeanLLVM/JSON/Strtod.lean` states
±infinity for the value layer, so this is a value-layer delta from that
specification; it is not a delta from the tape-level reference, which keeps the
number lexeme and accepts the document.

### 3.5 Limits

| limit | default | refused as | counted |
|---|---:|---|---|
| `max_input_bytes` | 1 048 576 | `input_too_long` | `len(data)`, checked before any byte is read |
| `max_depth` | 128 | `depth_exceeded` | container nesting, root container at 1 |
| `max_tokens` | 1 048 576 | `token_limit` | one per sink callback, i.e. the no-event walk's `tokens` |

The container whose opening bracket would make the depth `max_depth + 1` is
refused. The event that would be number `max_tokens + 1` is not delivered; a
prefix may already have been delivered, so the builder must unwind on this path. A document
of 2³² bytes or more is `input_too_long` without being read.

`max_depth` is a request, and the walk's compiled container capacity (128 in
this revision) is an upper bound: a document deeper than
`min(max_depth, capacity)` is refused. `max_tokens` counts sink calls, which is
the no-event walk's own `tokens` count. It is **not** claimed equal to the
tape's `Value.tokenCount`, whose separator accounting may differ; comparisons
near the token limit are prototype-only.

At the frozen defaults it cannot bind through `loads()`: every sink call costs
at least one document byte, so an input of at most `max_input_bytes` produces at
most `max_input_bytes` events, equal to `max_tokens`. It is a guard for smaller
custom configurations at the C entry, which the C harness exercises; it is not a
bound the Python callable can reach. The input and depth limits are the
reference's own numbers, and inputs within all three are adjudicated by the
reference parser.

A limit outcome is not a validity verdict: it says the document may be valid but
exceeds a configured bound. This mirrors the reference's separation of `invalid`
from its limit outcomes.

### 3.6 Error behaviour

`loads` either returns a complete value or raises. A partially built container is
never observable and is released on every failure path: trailing data, a walk
refusal, a limit, a builder refusal, or allocation failure.

`.reason` is a stable tag, lowercase and without the C prefix. The exception's
contract set (the C transport tags `sink_abort` and `no_memory` never appear in
Python; allocation failure is `MemoryError`):

```
unexpected_end        unexpected_byte        bad_literal
bad_number            unterminated_string    bad_escape
bad_utf8              unpaired_surrogate     control_character
expected_colon        expected_comma         expected_close_bracket
expected_close_brace  trailing_data          byte_order_mark
input_too_long        depth_exceeded         token_limit
float_overflow
```

`float_overflow` is raised by the builder; the other tags are the walk's. A C
caller sees `LOADS_ABORTED` for a builder refusal and reads the builder's own
state for its cause.

`.pos` is a byte offset in `[0, len(data)]`. For a walk refusal it is the byte
the walk refused at; for `bad_utf8` it is `len(data)` (the stage reports the
document's end, not the offending byte); for `input_too_long` it is
`len(data)`; for `float_overflow` it is the number lexeme's first byte. The
exact position is diagnostic and no theorem backs it; only `.reason` and the
accept/refuse split are contractual.

Ground rules inherited from the grammar: whitespace is space, tab, LF and CR
only; a top-level scalar is a value; a second value after the root is
`trailing_data`; empty or whitespace-only input is `unexpected_end`; there are no
comments, no trailing commas, no `NaN`/`Infinity` literals, no leading zeros, and
no numeric `+` sign.

## 4. Files

```
experiments/python-loads/
  README.md                 this contract
  include/loads.h           C entry, limits, results and reason tags
  include/loads_sink.h      sink interface and span lifetimes
  loads.pyi                 the frozen Python module stub
  walk/                     pinned copies, the adapted no-event unit, the entry
  src/                      CPython builder and module surface
  tests/                    policy suite, C transport checks, build transcripts
  pyproject.toml, setup.py  pinned build backend and extension build
  build-record.md           built artifact, wheel digest, toolchain, checks
  run-manifest.md           upstream blobs, interpreter and dependency pins
  decision-record.md        predeclared threshold, corpus, gates and evidence
  BENCH.md                  the measurement harness guide
  requirements.txt          uv-compiled, hash-pinned incumbent wheels
  bench/                    harness, correctness suite and replay sink
  corpus/, manifest.tsv     committed corpus and its pinned manifest
  baseline/                 recorded incumbent sessions and raw rows
```

`walk/` is a derivative: eleven pinned units are byte-identical to the
manifest's closure, `stage2_noevent.c` and its header adapt the output surface,
and `loads_run.c` adds the entry that drives the stage-1 units in place of
`pipeline_noevent.c`. No file under `kernel/` is edited. The harness and
baseline measure the incumbents and the diagnostics; they say nothing about a
candidate until a timing exists.

## 5. What is not claimed

No correctness claim and no candidate result is claimed here. The measured
numbers under `baseline/` are the incumbents' and the replay diagnostic's; the
candidate has not been timed. The wheel has its own future certification
obligation. `experiments/python-loads/` is an isolated derivative: its walk is
not the production parser, and its language differs from the production
language at the noncharacter delta in §3.1.

## 6. Reference alignment

| facet | adjudicated by | delta from that reference |
|---|---|---|
| syntax and structure | `parseBytes` at `Limits.default` (`fb9124e`) | none, except noncharacters |
| decoded strings and keys | `ValidDocument`'s `CharAllowed` | noncharacters accepted |
| number lexeme | the tape, which keeps the lexeme | none |
| integer value | stdlib decoder; msgspec | orjson and yjson demote large integers |
| finite float value | `strtodSpec` | none |
| float overflow | the three fast decoders; `strtodSpec` gives ±inf at the value layer | refused, no value produced |
| duplicate keys | the stdlib decoder; orjson; msgspec; yjson | the tape keeps a member list |
| limits | `Limits.default` | token accounting is sink calls, not compared at the boundary |

## 7. Threading

The first implementation holds the GIL for the entire `loads()` call, including
every sink callback. No Python bytecode runs between callbacks, callbacks must
not release the GIL, and re-entry into `loads` is not permitted. Other Python
threads are blocked for the duration of a call, so a benchmark must time single
threads and must not infer throughput from a thread pool. A later revision may
release the GIL around a pure-C traversal, but that changes this contract.

## Appendix A: incumbent probes, 2026-11-29

CPython 3.12.3; orjson 3.13.0, msgspec 0.23.0, yjson 0.3.3 (untyped
`msgspec.json.decode`). Same bytes, `bytes`-valued input:

| input | stdlib | orjson | msgspec | yjson |
|---|---|---|---|---|
| `1e400` | `inf` | error | error | error |
| `1e-400` | `0.0` | `0.0` | `0.0` | `0.0` |
| `"\ud800"` (escape) | lone surrogate `str` | error | error | error |
| raw U+FFFF (`EF BF BF`) | `'\uffff'` | `'\uffff'` | `'\uffff'` | `'\uffff'` |
| 30-digit integer | exact `int` | binary64 | exact `int` | binary64 |
| `9223372036854775808` | exact `int` | exact `int` | exact `int` | exact `int` |
| `{"a":1,"a":2}` | `{'a': 2}` | `{'a': 2}` | `{'a': 2}` | `{'a': 2}` |
| `-0` / `-0.0` | `0` / `-0.0` | same | same | same |

The probes are inputs to a policy decision, not a benchmark. The measurement
harness re-runs the correctness comparison on the predeclared corpus.
