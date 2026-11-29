# Profile of the archived wheel: where the per-document time goes

This directory holds the decomposition behind the "about 2.1× slower" result.
It explains that result; it does not change it. `decision-record.md` keeps the
verdict, and `../README.md` names the one thing the profile supports and the
thing it refuses.

Host, interpreter, wheel digest and the perf limitations are in `host.txt`.
The command lines and event sources are in `perf-commands.txt`. The extension's
symbols are in `nm.txt` (unstripped: `on_*`, `leanllvm_json_walk`,
`leanllvm_json_s1_masks`, `leanllvm_json_utf8`, `leanllvm_json_entry_b8`,
`leanllvm_json_escape_list`). Raw outputs are under `raw/`.

## Method

The archived wheel (sha256 `f3ea08a9…47f7e9e`, verified before install) was
installed into a fresh CPython 3.12.16 venv and profiled on one pinned core.
Four instruments, in order of authority:

1. **`perf` on the real wheel.** This shape has no hardware PMU, so samples are
   software `cpu-clock:u` at 5 kHz with DWARF call graphs; `task-clock` does the
   accounting. Per document, samples are labelled by the innermost frame inside
   `_loads*.so`: a callback (`on_*`), `walk_body`, `leanllvm_json_walk`, or the
   pre-walk staging; deallocation, the interpreter loop and startup are outside.
   The percentages below are shares of each document's sampled call window.
2. **`stageprobe.c`** — a verbatim copy of `walk/loads_run.c`'s body with
   `rdtscp` brackets around setup, stage 1, UTF-8 and free, plus a counting
   no-op sink. It gives the staged-pass split and the event counts.
3. **`module_probe.c`** — the builder rebuilt with each callback body wrapped
   in a tick pair, in two configurations: `rdtscp` (default) and
   `-DPROBE_CLOCK` (vDSO `clock_gettime`). Both agree per callback (e.g. api
   string 52.4 vs 52.4 ns), but both overstate per-event cost against the real
   build by up to ~1.7×, so their numbers are used for counts and a coarse
   cross-check, not for the per-event figures.
4. **`micro.py`** — marginal cost per element on the real wheel, from flat
   20 000-element arrays of one type, construction plus traversal with the
   previous value's deallocation subtracted. **`presize.c`** measures the
   pre-sizing and string-copy deltas directly.

`timing.py` produced the wheel/yjson medians, `probe_run.py` drove the two tick
builds, `one_doc.py` + `collapse.py` produced the per-document perf labels, and
`build-instruments.sh` builds the diagnostic artifacts.

## Totals on this host, and yjson

`perf_counter_ns` around `v = loads(data)`, seven rounds, median of round
medians; the window includes refcount teardown of the previous result, as the
harness's timed block does.

| document | bytes | wheel µs | yjson µs | ratio |
|---|---:|---:|---:|---:|
| api-64k | 67 047 | 562.5 | 272.0 | 2.07 |
| config-16k | 17 302 | 113.6 | 45.5 | 2.50 |
| escaped-32k | 32 845 | 180.7 | 96.7 | 1.87 |
| geo-64k | 65 797 | 642.6 | 289.6 | 2.22 |
| log-64k | 65 618 | 412.6 | 192.8 | 2.14 |
| unicode-32k | 33 454 | 271.1 | 117.7 | 2.30 |
| **geomean** | | **306.6** | **141.0** | **2.17** |

The host is ~14% slower than the archive host for both arms (yjson 141 vs
123 µs), so the ratio reproduces the recorded 2.12–2.18×. Indicative only.

## The decomposition

Percentages are of each document's median call. The aggregate is time-weighted
over the six medians. The µs column applies the aggregate share to the archived
268 µs geomean as a scale; a geomean is not additive, so that column is
indicative.

| | api | config | escaped | geo | log | unicode | **agg %** | **µs @268** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **entry + staged passes** | 6.3 | 5.7 | 7.1 | 5.0 | 6.9 | 5.6 | **6.0%** | **16.1** |
| **walk** (core + scan) | 22.2 | 26.2 | 30.5 | 13.2 | 24.9 | 16.6 | **20.3%** | **54.4** |
| — walk core / dispatch | 12.0 | 16.4 | 6.3 | 13.2 | 10.3 | 6.7 | 11.1 | 29.7 |
| — lexeme / escape scan | 10.3 | 9.8 | 24.2 | 0.0 | 14.6 | 9.9 | 9.2 | 24.7 |
| **sink callbacks (construction)** | **49.9** | **51.5** | **49.7** | **58.7** | **48.8** | **65.7** | **54.3%** | **145.5** |
| — str | 11.5 | 6.6 | 21.9 | 0.0 | 8.1 | 40.5 | 11.7 | 31.4 |
| — key | 14.0 | 16.7 | 12.9 | 0.0 | 14.3 | 12.0 | 9.7 | 26.0 |
| — int | 13.8 | 15.8 | 12.0 | 0.0 | 14.5 | 10.6 | 9.4 | 25.2 |
| — float | 5.4 | 5.8 | 0.0 | 53.4 | 7.5 | 0.0 | 18.8 | 50.4 |
| — dict open+close | 3.5 | 4.3 | 2.9 | 0.0 | 4.2 | 2.5 | 2.5 | 6.6 |
| — list open+close | 1.6 | 2.1 | 0.0 | 5.4 | 0.1 | 0.1 | 2.1 | 5.7 |
| — bool/null | 0.2 | 0.1 | 0.0 | 0.0 | 0.0 | 0.0 | 0.1 | 0.1 |
| **GC triggered by container allocation** | 6.5 | 0.1 | 0.1 | 7.2 | 4.5 | 0.1 | **4.7%** | **12.6** |
| **deallocation of the previous value** | 14.5 | 16.1 | 12.3 | 15.7 | 14.6 | 11.6 | **14.4%** | **38.6** |
| interpreter loop floor | 0.5 | 0.5 | 0.4 | 0.3 | 0.3 | 0.4 | 0.4% | 1.0 |

The integer/float split inside the number bucket is pro-rata by measured event
counts (sampling cannot see the conversion inside an inlined `on_number`).
Construction + GC = 59.0%; folding deallocation into the product's own cost
gives 68.7%. Neither reaches 90%.

### Entry and staged passes

From `stageprobe.c`, per call. The staging allocation is one `malloc` of about
10× the input — `ep_words = nblk*64+8`, `xp_words = nblk*64+72`,
`(ep_words+xp_words)*4 + n+64 + n+131 + 32` (`walk/loads_run.c:114–118`), e.g.
671 KB for api-64k. After warm-up it is a recycled heap block (0.5 page faults
per call), so its cost is the padded copy and the entry-stream writes.

| | setup (malloc+pad+copy) | stage-1 masks/entries/escapes | UTF-8 pass | free | entries written | escape positions |
|---|---:|---:|---:|---:|---:|---:|
| api | 2.4 µs | 37.8 µs | 3.1 µs | 0.05 µs | 23 767 | 0 |
| config | 0.4 | 9.1 | 0.2 | 0.05 | 5 569 | 0 |
| escaped | 0.7 | 15.9 | 0.4 | 0.05 | 7 601 | 1 575 |
| geo | 2.3 | 31.8 | 1.0 | 0.05 | 15 617 | 0 |
| log | 2.4 | 34.6 | 1.2 | 0.05 | 19 137 | 1 664 |
| unicode | 0.8 | 17.3 | 2.1 | 0.05 | 10 401 | 0 |

Stage 1 is 5–38 µs. The walk then re-scans the same bytes off the entry stream
and dispatches about ten thousand callbacks per document.

## Counts per type and per-event nanoseconds

Counts are exact; the counting sink and the instrumented builder agree. The
per-event ns are the real-build category time divided by count, so they exclude
the ~2 ns indirect-call dispatch (inside the walk). A value callback also
performs the attach, so a dict member's cost includes the key hash and
`PyDict_SetItem`.

| document | dicts open/close | lists | keys | strings (input+scratch) | int | float | bool | null | events |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| api | 912 | 305 | 3 952 | 2 146 (all input) | 912 | 304 | 304 | 0 | 10 052 |
| config | 211 | 105 | 948 | 416 | 317 | 104 | 2 | 0 | 2 419 |
| escaped | 304 | 1 | 1 216 | 912 (304 + 608 scratch) | 304 | 0 | 0 | 0 | 3 042 |
| geo | 0 | 1 953 | 0 | 0 | 0 | 5 856 | 0 | 0 | 9 762 |
| log | 832 | 1 | 3 328 | 1 664 (1 248 + 416) | 832 | 416 | 0 | 0 | 7 906 |
| unicode | 416 | 1 | 1 664 | 1 248 (all input) | 416 | 0 | 0 | 0 | 4 162 |

| document | key | string | int | float | dict (per open/close) | list | bool |
|---|---:|---:|---:|---:|---:|---:|---:|
| api | 19.9 | 30.3 | 84.8 | 99.5 | 10.8 | 14.5 | 3.4 |
| config | 20.0 | 18.0 | 56.7 | 63.7 | 11.6 | 11.5 | – |
| escaped | 19.1 | 43.4 | 71.3 | – | 8.7 | – | – |
| geo | – | – | – | 58.6 | – | 8.8 | – |
| log | 17.7 | 20.2 | 72.1 | 74.8 | 10.4 | – | – |
| unicode | 19.6 | 88.1 | 69.0 | – | 8.1 | – | – |
| **aggregate** | **19.1** | **40.0** | **61.7** | **66.6** | 10.1 | 9.7 | 3.6 |

### Marginal real-build cost per element, against yjson

Flat 20 000-element arrays, construction plus traversal plus append,
deallocation subtracted. Same host, same `loads(bytes)` interface. Teardown is
identical for both arms (~4.8 ns per small string, ~4.6 ns per int), so the gap
is entirely on the build + walk side.

| element | wheel ns | yjson ns | ratio |
|---|---:|---:|---:|
| string, 8 chars | 24.9 | 9.8 | 2.5× |
| string, 32 chars | 33.1 | 10.6 | 3.1× |
| int, 7 digits | 41.7 | 11.0 | 3.8× |
| int, 19 digits | 65.2 | 18.6 | 3.5× |
| float `12345.678` | 52.2 | 14.7 | 3.6× |
| bool / null | 10.2 / 9.9 | 3.6 / 3.7 | 2.8× |
| 2-member object | 200.4 | 72.9 | 2.7× |
| 3-element array | 155.1 | 62.5 | 2.5× |

## Perf flat and caller-attributed view (mixed loop)

Flat self: `_PyObject_Malloc` 12.3%, `_PyObject_Free` 8.1%,
`leanllvm_json_walk` 7.9%, `unicode_decode_utf8` 4.6%, `ascii_decode` 3.4%,
`siphash13` 2.9%, `s1f_k_b8` 2.8%, `PyLong_FromString` 2.3%,
`PyDict_SetItem` + `insertdict` 3.4%, `PyOS_string_to_double` 2.1% with
`_Py_dg_strtod` 5.8% beneath it, `__tls_get_addr` 3.5%.
Caller-attributed: `py_loads` 77.4% inclusive → `leanllvm_json_walk` 71.1% →
`walk_body` 30.9% (`on_string` 12.8, `on_key` 9.4), `on_number` 25.4%,
`builder_attach` 15.2%; pre-walk staging is 6.3% of the process. Deallocation
sits outside `py_loads` (`list_dealloc` 11.7%, `dict_dealloc` 8.6%,
`free_keys_object` 7.8% inclusive). These agree with the per-document table.

## The three builder costs

**(1) Containers are not pre-sized — present.** `src/module.c:140`
`PyObject *o = PyDict_New();` and `:147` `PyObject *o = PyList_New(0);`;
members are added one at a time at `:114`
`rc = PyDict_SetItem(f->obj, f->key, v);` and `:118`
`rc = PyList_Append(f->obj, v);`. Replaying each document's own container-size
histogram through `PyDict_New`+N inserts vs `_PyDict_NewPresized(N)`, and
`PyList_New(0)`+N appends vs `PyList_New(N)`+`PyList_SET_ITEM`, saves:

| | dict | list | total as % of call |
|---|---:|---:|---:|
| api | 3.0 µs | 2.5 µs | 1.0% |
| config | 0.6 | 0.6 | 1.1% |
| escaped | 0.5 | 0.7 | 0.7% |
| geo | 0 | 15.5 | 2.4% |
| log | 2.0 | 0.9 | 0.7% |
| unicode | −0.2 (noise) | 0.9 | 0.3% |

The dicts are small (2–8 members; the only large ones are config's 110 and the
root containers), so a fresh `PyDict_New` already gets an 8-slot table on first
insert and presizing saves ~10 ns per 8-member dict. Lists save ~6 ns each,
except one 1952-element root list worth 2.8 µs. To remove it the builder needs
each container's member count at creation and the sink has none: the open
callbacks in `loads_sink.h` receive only `offset`. A count would be an interface
or walk change for a ≤2.4% return.

**(2) Strings and keys are copied from a borrowed span — present, and the copy
is mandatory.** `src/module.c:213`
`k = PyUnicode_DecodeUTF8((const char *)p, (Py_ssize_t)n, "strict");` and
`:225` `v = PyUnicode_DecodeUTF8((const char *)p, (Py_ssize_t)n, "strict");`,
with the comment above the key path: "The decode copies the bytes, which is
what makes the scratch lifetime safe: the span is not read again after this
callback." A `str` owns its bytes, so the copy cannot be removed. The
**re-validation** can: the walk already guarantees a valid, surrogate-free
body. Decode vs `PyUnicode_New`+`memcpy`, both allocating and freeing, costs
22–40 ns per body at 8–128 bytes in the microbench, but in the document profile
`ascii_decode` itself is 4.8 ns per string/key event, so the realistic removable
cost is a few ns per event, ≲1–2% of a call.

**(3) Dicts grow without capacity — present**, same lines as (1):
`PyDict_New` then `PyDict_SetItem`, never `_PyDict_NewPresized`. Measured growth
penalty 0.5–3.0 µs per call (≤0.5% of a call). Removing it has the same
size-hint requirement as (1).

## Caveats, as measured

- **No hardware PMU on this shape.** `/sys/bus/event_source/devices` has only
  breakpoint, kprobe, msr, power, software, tracepoint, uprobe, and
  `perf stat -e cycles true` says "No supported events found. The cycles:u
  event is not supported." Profiles are software `cpu-clock:u` at 5 kHz, not
  cycles.
- **`kernel.perf_event_paranoid` was lowered from 2 to 1** with `sudo sysctl`
  on this disposable spot worker; at 2 even user-only call graphs are refused.
- **Sampling shares are not additive.** Per-document percentages are shares of
  each sampled call window, not sums of independent timings; a geomean has no
  additive decomposition, so the µs column is the aggregate share applied to
  the archived 268 µs geomean as a scale.
- One host, shared cores, one session; archive-recorded per-document spread was
  up to 17%, so per-document percentages carry a few points of wobble. The
  aggregate ratio is far outside it.
- The tick-instrumented builds agree with each other but overstate per-event
  cost against the real build by up to ~1.7×; the per-event table uses the real
  binary (perf + microbench), which agree with each other.

## Files

| file | what it is |
|---|---|
| `stageprobe.c` | `loads_run`'s body with phase brackets and a counting sink |
| `module_probe.c` | the builder with per-callback tick pairs (rdtscp or `-DPROBE_CLOCK`) |
| `presize.c` | dict/list presize and string decode-vs-memcpy microbench |
| `build-instruments.sh` | builds the two tick configurations and the stage probe |
| `timing.py` | wheel vs yjson per-document medians |
| `probe_run.py` | drives a tick build; per-type ticks, counts, histograms, presize |
| `micro.py` | real-build marginal cost per element, wheel vs yjson |
| `one_doc.py`, `collapse.py` | per-document perf loop and stack classifier |
| `perf-commands.txt` | exact perf invocations and event sources |
| `nm.txt` | `nm` of the installed extension |
| `host.txt` | host, interpreter, wheel digest, PMU/paranoid record |
| `raw/` | timing, probe, micro, collapse, stage-probe and perf-report outputs |

The six per-document `perf-*.data` files (~60 MB each) and the mixed
`perf.data` stay on worker `pywheel-profile-01a21253` under
`/home/sa_109093299163291667573/pyprof/` until its lease expires; everything
derived from them is in `raw/`.
