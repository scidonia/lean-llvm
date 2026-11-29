/* module.c -- the CPython builder over the sink-driven walk.

   The module owns the frozen Python surface (`loads.h`, loads.pyi): one
   positional `bytes` argument, no options, ordinary Python values out, and
   `JSONDecodeError` for a refused document.  The walk is called on the
   caller's thread with the GIL held, it makes no Python call, and every sink
   callback below runs as C code with the GIL still held.  This module
   therefore declares no no-GIL support: in a free-threaded interpreter the
   single-phase initialisation below keeps the GIL for these calls, which is
   the contract (README.md §7).

   The builder is one stack of open containers.  A container is created when
   its opening bracket is delivered and is attached to its parent only when its
   closing bracket arrives; between those two events the frame owns the only
   reachable reference.  That is what makes every failure path a plain unwind:
   on a refusal, a limit, a builder error or an allocation failure the frames
   are released from the top down, so a partially built container is never
   observable and no close callback is needed to release anything.

   The value layer is here, not in the walk:

     - an integer lexeme is converted exactly and at any length, never through
       a binary64.  `PyLong_FromString` has a decimal-digit cap in CPython
       3.11+, so a lexeme longer than the cap is parsed in chunks that fit and
       combined with arbitrary-precision arithmetic (`decimal_to_long`);
     - a lexeme with `.`, `e` or `E` is converted with `PyOS_string_to_double`,
       which is locale-independent and correctly rounded, and a result of
       ±infinity is refused as `float_overflow` at the lexeme's first byte,
       before the walk is told to stop.  Negative zero keeps its sign because
       the conversion is the one named, not an `atof` of a normalized copy.

   `PyLong_FromString` and `PyOS_string_to_double` are prefix parsers whose
   documented `end`/`endptr` output stops at the first byte that is not part of
   the number; the lexeme is copied into a NUL-terminated buffer here, so
   neither reads past the caller's `bytes` at the end of the document.  The
   copy is bounded by the lexeme, is on the stack for the common short case,
   and is the price of a borrowed span that carries no terminator. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <stdint.h>
#include <string.h>
#include <time.h>
#include <x86intrin.h>

#include "loads.h"

static PyObject *JSONDecodeError;

/* ------------------------------------------------------------- builder -- */

typedef struct {
    PyObject *obj;  /* the open container; owned by this frame */
    PyObject *key;  /* pending object key; owned, NULL outside a key/value pair */
    int is_obj;
} Frame;

typedef struct {
    Frame *frames;
    size_t n, cap;
    PyObject *root; /* the completed root value, until the call returns */
} Builder;

/* The sink's failure channel is the transport's: report MemoryError as
   `LOADS_SINK_NO_MEMORY` and everything else as an abort with its Python
   exception already set. */
static loads_sink_status sink_status(void) {
    return PyErr_ExceptionMatches(PyExc_MemoryError) ? LOADS_SINK_NO_MEMORY
                                                     : LOADS_SINK_ABORT;
}

static loads_sink_status builder_push(Builder *b, PyObject *obj, int is_obj) {
    if (b->n == b->cap) {
        size_t cap = b->cap ? b->cap * 2 : 8;
        Frame *f = (Frame *)PyMem_Realloc(b->frames, cap * sizeof *f);
        if (!f) {
            /* The raw allocators do not set an exception of their own. */
            Py_DECREF(obj);
            PyErr_NoMemory();
            return LOADS_SINK_NO_MEMORY;
        }
        b->frames = f;
        b->cap = cap;
    }
    b->frames[b->n].obj = obj;
    b->frames[b->n].key = NULL;
    b->frames[b->n].is_obj = is_obj;
    b->n++;
    return LOADS_SINK_OK;
}

/* Attach a completed value to the innermost container, or make it the root.
   Steals `v`. */
static loads_sink_status builder_attach(Builder *b, PyObject *v) {
    Frame *f;
    int rc;

    if (b->n == 0) {
        if (b->root) {
            Py_DECREF(v);
            PyErr_SetString(PyExc_SystemError,
                            "walk delivered a second root value");
            return LOADS_SINK_ABORT;
        }
        b->root = v;
        return LOADS_SINK_OK;
    }
    f = &b->frames[b->n - 1];
    if (f->is_obj) {
        if (!f->key) {
            Py_DECREF(v);
            PyErr_SetString(PyExc_SystemError,
                            "walk delivered an object value without a key");
            return LOADS_SINK_ABORT;
        }
        rc = PyDict_SetItem(f->obj, f->key, v);
        Py_DECREF(v);
        Py_CLEAR(f->key);
    } else {
        rc = PyList_Append(f->obj, v);
        Py_DECREF(v);
    }
    if (rc < 0) return sink_status();
    return LOADS_SINK_OK;
}

static void builder_unwind(Builder *b) {
    while (b->n) {
        Frame *f = &b->frames[--b->n];
        Py_CLEAR(f->key);
        Py_CLEAR(f->obj);
    }
    Py_CLEAR(b->root);
    PyMem_Free(b->frames);
    b->frames = NULL;
    b->cap = 0;
}

/* ---------------------------------------------------------- sink calls -- */

static loads_sink_status on_open_object_impl(void *ctx, uint64_t offset) {
    PyObject *o = PyDict_New();
    (void)offset;
    if (!o) return sink_status();
    return builder_push((Builder *)ctx, o, 1);
}

static loads_sink_status on_open_array_impl(void *ctx, uint64_t offset) {
    PyObject *o = PyList_New(0);
    (void)offset;
    if (!o) return sink_status();
    return builder_push((Builder *)ctx, o, 0);
}

static loads_sink_status on_close_object_impl(void *ctx, uint64_t offset) {
    Builder *b = (Builder *)ctx;
    Frame *f;
    PyObject *o;
    (void)offset;
    if (b->n == 0 || !b->frames[b->n - 1].is_obj) {
        PyErr_SetString(PyExc_SystemError,
                        "walk closed an object that was not open");
        return LOADS_SINK_ABORT;
    }
    f = &b->frames[b->n - 1];
    if (f->key) {
        Py_CLEAR(f->key);
        PyErr_SetString(PyExc_SystemError, "object closed with a dangling key");
        return LOADS_SINK_ABORT;
    }
    o = f->obj;
    f->obj = NULL;
    b->n--;
    return builder_attach(b, o);
}

static loads_sink_status on_close_array_impl(void *ctx, uint64_t offset) {
    Builder *b = (Builder *)ctx;
    Frame *f;
    PyObject *o;
    (void)offset;
    if (b->n == 0 || b->frames[b->n - 1].is_obj) {
        PyErr_SetString(PyExc_SystemError,
                        "walk closed an array that was not open");
        return LOADS_SINK_ABORT;
    }
    f = &b->frames[b->n - 1];
    o = f->obj;
    f->obj = NULL;
    b->n--;
    return builder_attach(b, o);
}

static loads_sink_status on_key_impl(void *ctx, uint64_t offset,
                                     const uint8_t *p, size_t n,
                                     loads_span span) {
    Builder *b = (Builder *)ctx;
    Frame *f;
    PyObject *k;
    (void)offset;
    (void)span;
    if (b->n == 0 || !b->frames[b->n - 1].is_obj) {
        PyErr_SetString(PyExc_SystemError,
                        "walk delivered a key outside an object");
        return LOADS_SINK_ABORT;
    }
    f = &b->frames[b->n - 1];
    if (f->key) {
        Py_CLEAR(f->key);
        PyErr_SetString(PyExc_SystemError, "walk delivered two keys in a row");
        return LOADS_SINK_ABORT;
    }
    /* The walk guarantees the body is valid UTF-8 and surrogate-free.  The
       decode copies the bytes, which is what makes the scratch lifetime safe:
       the span is not read again after this callback. */
    k = PyUnicode_DecodeUTF8((const char *)p, (Py_ssize_t)n, "strict");
    if (!k) return sink_status();
    f->key = k;
    return LOADS_SINK_OK;
}

static loads_sink_status on_string_impl(void *ctx, uint64_t offset,
                                        const uint8_t *p, size_t n,
                                        loads_span span) {
    PyObject *v;
    (void)offset;
    (void)span;
    v = PyUnicode_DecodeUTF8((const char *)p, (Py_ssize_t)n, "strict");
    if (!v) return sink_status();
    return builder_attach((Builder *)ctx, v);
}

/* ---------------------------------------------------- diagnostic probe ---- */
/* Present only in this diagnostic build.  Each callback is a wrapper around
   the unmodified body, so a tick pair measures the body and none of the
   walk's dispatch; the reader subtracts the measured pair cost. */

enum {
    P_OPEN_OBJECT, P_CLOSE_OBJECT, P_OPEN_ARRAY, P_CLOSE_ARRAY,
    P_KEY_INPUT, P_KEY_SCRATCH, P_STRING_INPUT, P_STRING_SCRATCH,
    P_INT, P_FLOAT, P_BOOLEAN, P_NULL, P_NTYPES
};

static const char *const probe_names[P_NTYPES] = {
    "open_object",   "close_object",   "open_array",    "close_array",
    "key_input",     "key_scratch",    "string_input",  "string_scratch",
    "int",           "float",          "boolean",       "null",
};

typedef struct { uint64_t count, ticks; } PSlot;
static PSlot probe_slots[P_NTYPES];

static loads_sink_status on_open_object_impl(void *, uint64_t);
static loads_sink_status on_close_object_impl(void *, uint64_t);
static loads_sink_status on_open_array_impl(void *, uint64_t);
static loads_sink_status on_close_array_impl(void *, uint64_t);
static loads_sink_status on_key_impl(void *, uint64_t, const uint8_t *, size_t,
                                     loads_span);
static loads_sink_status on_string_impl(void *, uint64_t, const uint8_t *,
                                        size_t, loads_span);
static loads_sink_status on_number_impl(void *, uint64_t, const uint8_t *,
                                        size_t);
static loads_sink_status on_boolean_impl(void *, uint64_t, int);
static loads_sink_status on_null_impl(void *, uint64_t);

#ifdef PROBE_CLOCK
/* Nanoseconds from the vDSO clock: coarser per event, no serialisation. */
static inline uint64_t ptick(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
#else
static inline uint64_t ptick(void) {
    unsigned aux;
    return __rdtscp(&aux);
}
#endif

static void probe_reset(void) { memset(probe_slots, 0, sizeof probe_slots); }

static loads_sink_status on_open_object(void *ctx, uint64_t offset) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_open_object_impl(ctx, offset);
    uint64_t dt = ptick() - t0;
    probe_slots[P_OPEN_OBJECT].count++;
    probe_slots[P_OPEN_OBJECT].ticks += dt;
    return st;
}

static loads_sink_status on_close_object(void *ctx, uint64_t offset) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_close_object_impl(ctx, offset);
    uint64_t dt = ptick() - t0;
    probe_slots[P_CLOSE_OBJECT].count++;
    probe_slots[P_CLOSE_OBJECT].ticks += dt;
    return st;
}

static loads_sink_status on_open_array(void *ctx, uint64_t offset) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_open_array_impl(ctx, offset);
    uint64_t dt = ptick() - t0;
    probe_slots[P_OPEN_ARRAY].count++;
    probe_slots[P_OPEN_ARRAY].ticks += dt;
    return st;
}

static loads_sink_status on_close_array(void *ctx, uint64_t offset) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_close_array_impl(ctx, offset);
    uint64_t dt = ptick() - t0;
    probe_slots[P_CLOSE_ARRAY].count++;
    probe_slots[P_CLOSE_ARRAY].ticks += dt;
    return st;
}

static loads_sink_status on_key(void *ctx, uint64_t offset, const uint8_t *p,
                                size_t n, loads_span span) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_key_impl(ctx, offset, p, n, span);
    uint64_t dt = ptick() - t0;
    size_t slot = span == LOADS_SPAN_INPUT ? P_KEY_INPUT : P_KEY_SCRATCH;
    probe_slots[slot].count++;
    probe_slots[slot].ticks += dt;
    return st;
}

static loads_sink_status on_string(void *ctx, uint64_t offset,
                                   const uint8_t *p, size_t n,
                                   loads_span span) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_string_impl(ctx, offset, p, n, span);
    uint64_t dt = ptick() - t0;
    size_t slot = span == LOADS_SPAN_INPUT ? P_STRING_INPUT : P_STRING_SCRATCH;
    probe_slots[slot].count++;
    probe_slots[slot].ticks += dt;
    return st;
}

static loads_sink_status on_number(void *ctx, uint64_t offset,
                                   const uint8_t *p, size_t n) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_number_impl(ctx, offset, p, n);
    uint64_t dt = ptick() - t0;
    size_t i, slot = P_INT;
    for (i = 0; i < n; i++)
        if (p[i] == '.' || p[i] == 'e' || p[i] == 'E') { slot = P_FLOAT; break; }
    probe_slots[slot].count++;
    probe_slots[slot].ticks += dt;
    return st;
}

static loads_sink_status on_boolean(void *ctx, uint64_t offset, int value) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_boolean_impl(ctx, offset, value);
    uint64_t dt = ptick() - t0;
    probe_slots[P_BOOLEAN].count++;
    probe_slots[P_BOOLEAN].ticks += dt;
    return st;
}

static loads_sink_status on_null(void *ctx, uint64_t offset) {
    uint64_t t0 = ptick();
    loads_sink_status st = on_null_impl(ctx, offset);
    uint64_t dt = ptick() - t0;
    probe_slots[P_NULL].count++;
    probe_slots[P_NULL].ticks += dt;
    return st;
}

static PyObject *py_probe_reset(PyObject *self, PyObject *args) {
    (void)self;
    (void)args;
    probe_reset();
    Py_RETURN_NONE;
}

static PyObject *py_probe_stats(PyObject *self, PyObject *args) {
    PyObject *d = PyDict_New();
    int i;
    (void)self;
    (void)args;
    if (!d) return NULL;
    for (i = 0; i < P_NTYPES; i++) {
        PyObject *t = Py_BuildValue("(KK)",
                                    (unsigned long long)probe_slots[i].count,
                                    (unsigned long long)probe_slots[i].ticks);
        if (!t || PyDict_SetItemString(d, probe_names[i], t) < 0) {
            Py_XDECREF(t);
            Py_DECREF(d);
            return NULL;
        }
        Py_DECREF(t);
    }
    return d;
}

/* Mean ticks of one back-to-back rdtscp pair, the per-callback overhead. */
static PyObject *py_probe_overhead(PyObject *self, PyObject *args) {
    const int N = 200000;
    uint64_t s = 0;
    int i;
    (void)self;
    (void)args;
    for (i = 0; i < N; i++) {
        uint64_t a = ptick();
        s += ptick() - a;
    }
    return PyLong_FromUnsignedLongLong(s / (uint64_t)N);
}

static PyObject *py_probe_tsc(PyObject *self, PyObject *args) {
    (void)self;
    (void)args;
    return PyLong_FromUnsignedLongLong(ptick());
}

/* The tags for the two errors this module raises by itself. */
static PyObject *raise_tag(const char *tag, const char *msg, uint64_t pos);

/* -------------------------------------------------- decimal integers ----- */

/* CPython 3.11+ caps the digits `PyLong_FromString` will read from a base-10
   string (`sys.get_int_max_str_digits`, 4300 by default), which would refuse a
   valid integer lexeme the frozen policy says must become an exact `int`
   whatever its length.  The cap is read once per long conversion; a lexeme
   within it goes straight through, and a longer one is parsed in chunks that
   fit and combined with arbitrary-precision arithmetic, which has no
   string-conversion bound. */

static Py_ssize_t decimal_cap(void) {
    PyObject *f = PySys_GetObject("get_int_max_str_digits");
    if (f && PyCallable_Check(f)) {
        PyObject *r = PyObject_CallNoArgs(f);
        if (r) {
            long v = PyLong_AsLong(r);
            Py_DECREF(r);
            if (!PyErr_Occurred() && v >= 0) return (Py_ssize_t)v;
            PyErr_Clear();
        } else {
            PyErr_Clear();
        }
    }
    return 4000;
}

static PyObject *pow10_py(size_t k) {
    PyObject *ten = PyLong_FromLong(10);
    PyObject *e = PyLong_FromSize_t(k);
    PyObject *r;
    if (!ten || !e) {
        Py_XDECREF(ten);
        Py_XDECREF(e);
        return NULL;
    }
    r = PyNumber_Power(ten, e, Py_None);
    Py_DECREF(ten);
    Py_DECREF(e);
    return r;
}

/* `s` is the private, NUL-terminated copy of a grammar-valid integer lexeme;
   it may be written to and restored while a chunk is terminated in place. */
static PyObject *decimal_to_long(char *s, size_t n) {
    int neg = n > 0 && s[0] == '-';
    size_t start = neg ? 1 : 0;
    size_t digits = n - start;
    Py_ssize_t cap;
    size_t chunk, first, i;
    int first_done = 0;
    PyObject *acc = NULL, *pmul = NULL, *ppre = NULL;

    /* `sys.set_int_max_str_digits` admits no positive limit below 640, so a
       shorter lexeme needs no query and no chunking. */
    if (digits <= 640) return PyLong_FromString(s, NULL, 10);
    cap = decimal_cap();
    if (cap <= 0 || (size_t)cap >= digits)
        return PyLong_FromString(s, NULL, 10);

    chunk = (size_t)cap;
    first = digits % chunk;
    if (first == 0) first = chunk;
    if (first != chunk) {
        ppre = pow10_py(first);
        if (!ppre) return NULL;
    }
    pmul = pow10_py(chunk);
    if (!pmul) {
        Py_XDECREF(ppre);
        return NULL;
    }

    i = start;
    while (i < n) {
        size_t len;
        char save;
        PyObject *c, *t, *powr;

        if (!first_done) {
            len = first;
            first_done = 1;
        } else {
            len = chunk;
        }
        save = s[i + len];
        s[i + len] = '\0';
        c = PyLong_FromString(s + i, NULL, 10);
        s[i + len] = save;
        if (!c) goto fail;

        if (!acc) {
            acc = c;
        } else {
            powr = (len == first && ppre) ? ppre : pmul;
            t = PyNumber_Multiply(acc, powr);
            Py_DECREF(acc);
            if (!t) {
                Py_DECREF(c);
                goto fail;
            }
            acc = PyNumber_Add(t, c);
            Py_DECREF(t);
            Py_DECREF(c);
            if (!acc) goto fail;
        }
        i += len;
    }

    Py_DECREF(pmul);
    Py_XDECREF(ppre);
    if (neg) {
        PyObject *t = PyNumber_Negative(acc);
        Py_DECREF(acc);
        return t;
    }
    return acc;

fail:
    Py_XDECREF(acc);
    Py_DECREF(pmul);
    Py_XDECREF(ppre);
    return NULL;
}

static loads_sink_status on_number_impl(void *ctx, uint64_t offset,
                                        const uint8_t *p, size_t n) {
    Builder *b = (Builder *)ctx;
    char stackbuf[64];
    char *buf = stackbuf;
    size_t i;
    int is_int = 1;
    PyObject *v = NULL;

    for (i = 0; i < n; i++)
        if (p[i] == '.' || p[i] == 'e' || p[i] == 'E') {
            is_int = 0;
            break;
        }

    if (n + 1 > sizeof stackbuf) {
        buf = (char *)PyMem_Malloc(n + 1);
        if (!buf) {
            PyErr_NoMemory();
            return LOADS_SINK_NO_MEMORY;
        }
    }
    memcpy(buf, p, n);
    buf[n] = '\0';

    if (is_int) {
        v = decimal_to_long(buf, n);
    } else {
        char *end = NULL;
        double d = PyOS_string_to_double(buf, &end, NULL);
        if (end != buf + n) {
            PyErr_SetString(PyExc_SystemError,
                            "float lexeme was not fully consumed");
        } else if (Py_IS_INFINITY(d)) {
            /* Refused here, before the walk returns: loads_run then reports
               LOADS_ABORTED and the Python tag is this one. */
            raise_tag("float_overflow", "number overflows binary64", offset);
        } else {
            v = PyFloat_FromDouble(d);
        }
    }

    if (buf != stackbuf) PyMem_Free(buf);
    if (PyErr_Occurred()) {
        Py_XDECREF(v);
        return sink_status();
    }
    return builder_attach(b, v);
}

static loads_sink_status on_boolean_impl(void *ctx, uint64_t offset, int value) {
    (void)offset;
    return builder_attach((Builder *)ctx, PyBool_FromLong(value ? 1 : 0));
}

static loads_sink_status on_null_impl(void *ctx, uint64_t offset) {
    (void)offset;
    Py_INCREF(Py_None);
    return builder_attach((Builder *)ctx, Py_None);
}

/* ------------------------------------------------------------- errors ---- */

struct tag_msg {
    loads_reason reason;
    const char *tag;
    const char *msg;
};

static const struct tag_msg TAGS[] = {
    {LOADS_REASON_UNEXPECTED_END, "unexpected_end",
     "unexpected end of document"},
    {LOADS_REASON_UNEXPECTED_BYTE, "unexpected_byte",
     "unexpected byte at this position"},
    {LOADS_REASON_BAD_LITERAL, "bad_literal", "malformed literal"},
    {LOADS_REASON_BAD_NUMBER, "bad_number", "malformed number"},
    {LOADS_REASON_UNTERMINATED_STRING, "unterminated_string",
     "unterminated string"},
    {LOADS_REASON_BAD_ESCAPE, "bad_escape", "malformed escape"},
    {LOADS_REASON_BAD_UTF8, "bad_utf8", "document is not valid UTF-8"},
    {LOADS_REASON_UNPAIRED_SURROGATE, "unpaired_surrogate",
     "unpaired surrogate escape"},
    {LOADS_REASON_CONTROL_CHARACTER, "control_character",
     "raw control byte in string"},
    {LOADS_REASON_EXPECTED_COLON, "expected_colon", "expected ':'"},
    {LOADS_REASON_EXPECTED_COMMA, "expected_comma", "expected ','"},
    {LOADS_REASON_EXPECTED_CLOSE_BRACKET, "expected_close_bracket",
     "expected ']'"},
    {LOADS_REASON_EXPECTED_CLOSE_BRACE, "expected_close_brace", "expected '}'"},
    {LOADS_REASON_TRAILING_DATA, "trailing_data",
     "trailing data after the root value"},
    {LOADS_REASON_BYTE_ORDER_MARK, "byte_order_mark",
     "byte-order mark at offset 0"},
    {LOADS_REASON_INPUT_TOO_LONG, "input_too_long",
     "document exceeds the input limit"},
    {LOADS_REASON_DEPTH_EXCEEDED, "depth_exceeded",
     "container nesting exceeds the depth limit"},
    {LOADS_REASON_TOKEN_LIMIT, "token_limit",
     "document exceeds the token limit"},
    {LOADS_REASON_SINK_ABORT, "sink_abort", "builder aborted"},
    {LOADS_REASON_NO_MEMORY, "no_memory", "allocation failed"},
};

static const struct tag_msg *tag_for(loads_reason r) {
    size_t i;
    for (i = 0; i < sizeof TAGS / sizeof TAGS[0]; i++)
        if (TAGS[i].reason == r) return &TAGS[i];
    return NULL;
}

static PyObject *raise_tag(const char *tag, const char *msg, uint64_t pos) {
    PyObject *e = PyObject_CallFunction(JSONDecodeError, "s", msg);
    PyObject *v;
    if (!e) return NULL;
    v = PyLong_FromUnsignedLongLong((unsigned long long)pos);
    if (!v) goto fail;
    if (PyObject_SetAttrString(e, "pos", v) < 0) goto fail;
    Py_DECREF(v);
    v = PyUnicode_FromString(tag);
    if (!v) goto fail;
    if (PyObject_SetAttrString(e, "reason", v) < 0) goto fail;
    Py_DECREF(v);
    v = PyUnicode_FromString(msg);
    if (!v) goto fail;
    if (PyObject_SetAttrString(e, "msg", v) < 0) goto fail;
    Py_DECREF(v);
    PyErr_SetObject(JSONDecodeError, e);
    Py_DECREF(e);
    return NULL;
fail:
    Py_XDECREF(v);
    Py_DECREF(e);
    return NULL;
}

/* ------------------------------------------------------------- module ---- */

PyDoc_STRVAR(module_doc,
             "Experimental JSON decoder built on the native walk.\n"
             "\n"
             "loads(data, /) -> None | bool | int | float | str | list | dict\n"
             "Raises JSONDecodeError for a refused document and MemoryError\n"
             "when the value cannot be built.  The GIL is held for the whole\n"
             "call: no Python bytecode runs between walk callbacks and other\n"
             "threads are blocked for its duration.");

PyDoc_STRVAR(loads_doc,
             "loads($module, data, /)\n"
             "--\n"
             "\n"
             "Decode one JSON document from bytes to an ordinary Python value.\n"
             "\n"
             "Returns None, bool, int, float, str, list or dict; dicts keep\n"
             "first-insertion order and a repeated key takes its last value.\n"
             "Raises JSONDecodeError for a refused document, MemoryError if\n"
             "the build runs out of memory, and TypeError if data is not\n"
             "bytes.  The GIL is held for the whole call.");

static PyObject *py_loads(PyObject *self, PyObject *arg) {
    Builder b;
    loads_sink sink;
    loads_error err;
    loads_result r;
    (void)self;

    probe_reset();

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError,
                     "loads() argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }

    memset(&b, 0, sizeof b);
    sink.ctx = &b;
    sink.open_object = on_open_object;
    sink.close_object = on_close_object;
    sink.open_array = on_open_array;
    sink.close_array = on_close_array;
    sink.key = on_key;
    sink.string = on_string;
    sink.number = on_number;
    sink.boolean = on_boolean;
    sink.null = on_null;

    r = loads_run((const uint8_t *)PyBytes_AS_STRING(arg),
                  (size_t)PyBytes_GET_SIZE(arg), NULL, &sink, &err);

    if (r == LOADS_OK && !PyErr_Occurred()) {
        PyObject *out = b.root;
        if (!out || b.n != 0) {
            builder_unwind(&b);
            PyErr_SetString(PyExc_SystemError,
                            "walk accepted without one complete root value");
            return NULL;
        }
        b.root = NULL;
        builder_unwind(&b);
        return out;
    }

    builder_unwind(&b);

    if (PyErr_Occurred()) return NULL;
    if (r == LOADS_NO_MEMORY) return PyErr_NoMemory();
    if (r == LOADS_INVALID || r == LOADS_LIMIT) {
        const struct tag_msg *t = tag_for(err.reason);
        if (t) return raise_tag(t->tag, t->msg, err.offset);
    }
    if (r == LOADS_ABORTED) {
        PyErr_SetString(PyExc_SystemError,
                        "builder aborted without setting an exception");
        return NULL;
    }
    PyErr_SetString(PyExc_SystemError, "walk returned an unknown result");
    return NULL;
}

static PyMethodDef methods[] = {
    {"loads", py_loads, METH_O, loads_doc},
    {"probe_reset", py_probe_reset, METH_NOARGS, "reset the diagnostic probe"},
    {"probe_stats", py_probe_stats, METH_NOARGS, "per-type callback ticks"},
    {"probe_overhead", py_probe_overhead, METH_NOARGS, "pair cost in ticks"},
    {"probe_tsc", py_probe_tsc, METH_NOARGS, "raw rdtscp value"},
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "leanllvm_json_loads._loads",
    module_doc,
    -1,
    methods,
    NULL,
    NULL,
    NULL,
    NULL,
};

PyMODINIT_FUNC PyInit__loads(void) {
    PyObject *m = PyModule_Create(&moduledef);
    if (!m) return NULL;
    JSONDecodeError = PyErr_NewExceptionWithDoc(
        "leanllvm_json_loads.JSONDecodeError",
        "A refused document: msg is prose, pos a byte offset, reason one of "
        "the stable tags in README.md.",
        PyExc_ValueError, NULL);
    if (!JSONDecodeError) {
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(JSONDecodeError);
    if (PyModule_AddObject(m, "JSONDecodeError", JSONDecodeError) < 0) {
        Py_DECREF(JSONDecodeError);
        Py_DECREF(m);
        return NULL;
    }
    return m;
}
