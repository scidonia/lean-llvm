/* module_tape.c -- a CPython value builder over the packed native tape.

   The native producer (`kernel/json/tape_native.c`, called here through
   `leanllvm_json_tape`) validates one document and writes one 64-bit record per
   token, in document order:

     bits  0..3   kind: 0 '[', 1 ']', 2 '{', 3 '}', 4 ',', 5 ':', 6 null,
                  7 true, 8 false, 9 number, 10 string
     bits  4..33  start
     bits 34..63  stop

   This module is the Python side of that pipeline and nothing else:

     parse(data)      -> bytes   the 16-byte header plus the records
     build(data, tape) -> value  constructs Python objects from prepared records
     loads(data)      -> value   parse followed by build
     stats(tape)      -> (total, structural)

   The bytes layout of `parse` is `kernel/json/tape_abi.c`'s, without the Lean
   runtime around it: bytes 0..7 are `status | reason << 8 | found << 16 |
   lit << 24`, bytes 8..15 the refusal offset, and the records follow.  A
   successful tape has status 0 and its size is `16 + 8 * count`, so `build`
   reads exactly the records the Lean adapter would return.

   Values are ordinary Python objects.  The parser has already validated the
   grammar, UTF-8, escapes, surrogate pairing and the policy limits, so the
   builder's job is conversion, not checking; the bounds tests that remain are
   there so a malformed tape is a SystemError rather than a read past the
   document.

   Strings in the record carry their source span *with* the quotes.  A body
   with no backslash is bytes the parser already decoded, so `memchr` skips
   straight to `PyUnicode_DecodeUTF8`; a body with one is expanded here, which
   is the same work a stage-2 decoder does and the only part of this builder
   that is not a Python C-API wrapper.

   The GIL is held for the whole call.  Nothing here releases it, enters Python
   bytecode or keeps state between calls. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <limits.h>
#include <stdint.h>
#include <string.h>

#include "tape_native.h"

/* `loads_limits_default` from the walk's contract; the reference configuration
   the gate and the incumbent baseline were measured under. */
#define TAPE_MAX_INPUT  1048576ULL
#define TAPE_MAX_DEPTH  128ULL
#define TAPE_MAX_TOKENS 1048576ULL

#define TAPE_HDR 16
#define TAPE_WORD 8

/* `TapePacked.enc`'s three fields. */
#define REC_KIND(w)  ((unsigned)((w) & 0xFULL))
#define REC_START(w) ((uint64_t)(((w) >> 4) & 0x3FFFFFFFULL))
#define REC_STOP(w)  ((uint64_t)(((w) >> 34) & 0x3FFFFFFFULL))

static uint64_t rd64(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static void wr64(uint8_t *p, uint64_t v) {
    memcpy(p, &v, sizeof v);
}

/* ------------------------------------------------------------ errors ----- */

static PyObject *JSONDecodeError;

struct tag_msg {
    uint64_t reason;
    const char *tag;
    const char *msg;
};

static const struct tag_msg REASONS[] = {
    {TAPE_REJECT_UNEXPECTED_END, "unexpected_end", "unexpected end of document"},
    {TAPE_REJECT_UNEXPECTED_BYTE, "unexpected_byte",
     "unexpected byte at this position"},
    {TAPE_REJECT_BAD_LITERAL, "bad_literal", "malformed literal"},
    {TAPE_REJECT_BAD_NUMBER, "bad_number", "malformed number"},
    {TAPE_REJECT_UNTERMINATED_STRING, "unterminated_string",
     "unterminated string"},
    {TAPE_REJECT_BAD_ESCAPE, "bad_escape", "malformed escape"},
    {TAPE_REJECT_BAD_UTF8, "bad_utf8", "document is not valid UTF-8"},
    {TAPE_REJECT_UNPAIRED_SURROGATE, "unpaired_surrogate",
     "unpaired surrogate escape"},
    {TAPE_REJECT_NONCHARACTER, "noncharacter", "noncharacter code point"},
    {TAPE_REJECT_CONTROL_CHARACTER, "control_character",
     "raw control byte in string"},
    {TAPE_REJECT_EXPECTED_COLON, "expected_colon", "expected ':'"},
    {TAPE_REJECT_EXPECTED_COMMA, "expected_comma", "expected ','"},
    {TAPE_REJECT_EXPECTED_CLOSE_BRACKET, "expected_close_bracket",
     "expected ']'"},
    {TAPE_REJECT_EXPECTED_CLOSE_BRACE, "expected_close_brace", "expected '}'"},
    {TAPE_REJECT_TRAILING_DATA, "trailing_data",
     "trailing data after the root value"},
    {TAPE_REJECT_BYTE_ORDER_MARK, "byte_order_mark",
     "byte-order mark at offset 0"},
};

static const struct tag_msg *tag_for(uint64_t reason) {
    size_t i;
    for (i = 0; i < sizeof REASONS / sizeof REASONS[0]; i++)
        if (REASONS[i].reason == reason) return &REASONS[i];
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

/* Translate one `tape_outcome` into a Python exception, or MemoryError.  The
   header's words are the whole refusal: `found` is the offending byte of an
   `unexpectedByte` and `lit` the keyword of a `badLiteral` (0 null, 1 true,
   2 false), so the message can name what the parser named. */
static PyObject *raise_outcome(const tape_outcome *o) {
    const struct tag_msg *t;
    char msg[128];
    switch (o->status) {
    case TAPE_STATUS_INPUT_TOO_LONG:
        return raise_tag("input_too_long", "document exceeds the input limit",
                         o->offset);
    case TAPE_STATUS_DEPTH_EXCEEDED:
        return raise_tag("depth_exceeded",
                         "container nesting exceeds the depth limit", o->offset);
    case TAPE_STATUS_OUT_OF_CAPACITY:
        return raise_tag("token_limit", "document exceeds the token limit",
                         o->offset);
    case TAPE_STATUS_NO_MEMORY:
        return PyErr_NoMemory();
    case TAPE_STATUS_INVALID:
        break;
    default:
        PyErr_Format(PyExc_SystemError, "tape status %llu is not an outcome",
                     (unsigned long long)o->status);
        return NULL;
    }
    t = tag_for(o->reason);
    if (!t)
        return raise_tag("unknown", "document was refused", o->offset);
    if (o->reason == TAPE_REJECT_UNEXPECTED_BYTE) {
        PyOS_snprintf(msg, sizeof msg, "%s (byte 0x%02llx)", t->msg,
                      (unsigned long long)(o->found & 0xFF));
        return raise_tag(t->tag, msg, o->offset);
    }
    if (o->reason == TAPE_REJECT_BAD_LITERAL) {
        static const char *const LIT[] = {"null", "true", "false"};
        unsigned which = (unsigned)(o->lit & 3);
        PyOS_snprintf(msg, sizeof msg, "%s (in %.5s)", t->msg,
                      which < 3 ? LIT[which] : "?");
        return raise_tag(t->tag, msg, o->offset);
    }
    return raise_tag(t->tag, t->msg, o->offset);
}

/* ----------------------------------------------------- value conversion -- */

/* A hex escape's four digits.  The parser has already refused a short escape,
   so reaching past the body here is a malformed tape. */
static int hex4(const uint8_t *p, const uint8_t *end, uint32_t *out) {
    uint32_t v = 0;
    int i;
    if ((size_t)(end - p) < 4) return -1;
    for (i = 0; i < 4; i++) {
        uint8_t c = p[i];
        uint32_t d;
        if (c >= '0' && c <= '9') d = (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') d = (uint32_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') d = (uint32_t)(c - 'A' + 10);
        else return -1;
        v = (v << 4) | d;
    }
    *out = v;
    return 0;
}

static size_t utf8_put(uint8_t *o, uint32_t cp) {
    if (cp < 0x80) {
        o[0] = (uint8_t)cp;
        return 1;
    }
    if (cp < 0x800) {
        o[0] = (uint8_t)(0xC0 | (cp >> 6));
        o[1] = (uint8_t)(0x80 | (cp & 0x3F));
        return 2;
    }
    if (cp < 0x10000) {
        o[0] = (uint8_t)(0xE0 | (cp >> 12));
        o[1] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F));
        o[2] = (uint8_t)(0x80 | (cp & 0x3F));
        return 3;
    }
    o[0] = (uint8_t)(0xF0 | (cp >> 18));
    o[1] = (uint8_t)(0x80 | ((cp >> 12) & 0x3F));
    o[2] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F));
    o[3] = (uint8_t)(0x80 | (cp & 0x3F));
    return 4;
}

/* Decode one string record's body.  `start` is the opening quote's source
   offset and `stop` one past the closing quote, so the body is
   `doc[start + 1 .. stop - 1)`. */
static PyObject *decode_string(const uint8_t *doc, uint64_t start,
                               uint64_t stop, uint64_t n) {
    const uint8_t *body;
    size_t blen;
    uint8_t stack[256];
    uint8_t *buf;
    size_t i, o;
    PyObject *v;

    if (stop < start + 2 || stop > n) {
        PyErr_SetString(PyExc_SystemError, "string record has an invalid span");
        return NULL;
    }
    body = doc + start + 1;
    blen = (size_t)(stop - start - 2);

    if (memchr(body, '\\', blen) == NULL)
        return PyUnicode_DecodeUTF8((const char *)body, (Py_ssize_t)blen,
                                    "strict");

    buf = stack;
    if (blen > sizeof stack) {
        buf = (uint8_t *)PyMem_Malloc(blen ? blen : 1);
        if (!buf) return PyErr_NoMemory();
    }
    i = 0;
    o = 0;
    while (i < blen) {
        uint8_t c = body[i];
        if (c != '\\') {
            buf[o++] = c;
            i++;
            continue;
        }
        if (i + 1 >= blen) goto bad_escape;
        switch (body[i + 1]) {
        case '"': buf[o++] = '"'; i += 2; break;
        case '\\': buf[o++] = '\\'; i += 2; break;
        case '/': buf[o++] = '/'; i += 2; break;
        case 'b': buf[o++] = '\b'; i += 2; break;
        case 'f': buf[o++] = '\f'; i += 2; break;
        case 'n': buf[o++] = '\n'; i += 2; break;
        case 'r': buf[o++] = '\r'; i += 2; break;
        case 't': buf[o++] = '\t'; i += 2; break;
        case 'u': {
            uint32_t cp;
            if (hex4(body + i + 2, body + blen, &cp) < 0) goto bad_escape;
            i += 6;
            if (cp >= 0xD800 && cp <= 0xDBFF) {
                uint32_t lo;
                if (i + 6 > blen || body[i] != '\\' || body[i + 1] != 'u' ||
                    hex4(body + i + 2, body + blen, &lo) < 0 ||
                    lo < 0xDC00 || lo > 0xDFFF)
                    goto bad_surrogate;
                cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                i += 6;
            } else if (cp >= 0xDC00 && cp <= 0xDFFF) {
                goto bad_surrogate;
            }
            o += utf8_put(buf + o, cp);
            break;
        }
        default:
            goto bad_escape;
        }
    }
    v = PyUnicode_DecodeUTF8((const char *)buf, (Py_ssize_t)o, "strict");
    if (buf != stack) PyMem_Free(buf);
    return v;

bad_escape:
    if (buf != stack) PyMem_Free(buf);
    return raise_tag("bad_escape", "malformed escape", start + 1 + i);
bad_surrogate:
    if (buf != stack) PyMem_Free(buf);
    return raise_tag("unpaired_surrogate", "unpaired surrogate escape",
                     start + 1 + i);
}

/* CPython 3.11+ caps the decimal digits `PyLong_FromString` reads from one
   string; a longer integral lexeme is converted in chunks that fit, exactly as
   the frozen policy requires.  `s` is a private NUL-terminated copy. */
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

static PyObject *decimal_to_long(char *s, size_t n) {
    int neg = n > 0 && s[0] == '-';
    size_t start = neg ? 1 : 0;
    size_t digits = n - start;
    Py_ssize_t cap;
    size_t chunk, first, i;
    int first_done = 0;
    PyObject *acc = NULL, *pmul = NULL, *ppre = NULL;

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

static int is_float_lexeme(const uint8_t *p, size_t n) {
    size_t i;
    for (i = 0; i < n; i++)
        if (p[i] == '.' || p[i] == 'e' || p[i] == 'E') return 1;
    return 0;
}

static PyObject *int_from_lexeme(const uint8_t *p, size_t n, uint64_t pos) {
    size_t i = 0;
    int neg = 0, overflow = 0;
    uint64_t mag = 0;

    if (n == 0) {
        PyErr_SetString(PyExc_SystemError, "number record has an empty span");
        return NULL;
    }
    if (p[0] == '-') {
        neg = 1;
        i = 1;
    }
    for (; i < n; i++) {
        unsigned d;
        if (p[i] < '0' || p[i] > '9') {
            PyErr_SetString(PyExc_SystemError,
                            "number record is not a decimal lexeme");
            return NULL;
        }
        d = (unsigned)(p[i] - '0');
        if (mag > (UINT64_MAX - d) / 10) {
            overflow = 1;
            break;
        }
        mag = mag * 10 + d;
    }
    if (!overflow) {
        if (!neg && mag <= (uint64_t)LLONG_MAX)
            return PyLong_FromLongLong((long long)mag);
        if (neg && mag <= (uint64_t)LLONG_MAX + 1) {
            if (mag == (uint64_t)LLONG_MAX + 1)
                return PyLong_FromLongLong(LLONG_MIN);
            return PyLong_FromLongLong(-(long long)mag);
        }
    }
    {
        char stack[64];
        char *buf = stack;
        PyObject *v;
        if (n + 1 > sizeof stack) {
            buf = (char *)PyMem_Malloc(n + 1);
            if (!buf) return PyErr_NoMemory();
        }
        memcpy(buf, p, n);
        buf[n] = '\0';
        v = decimal_to_long(buf, n);
        if (buf != stack) PyMem_Free(buf);
        (void)pos;
        return v;
    }
}

static PyObject *float_from_lexeme(const uint8_t *p, size_t n, uint64_t pos) {
    char stack[64];
    char *buf = stack;
    char *end = NULL;
    double d;
    PyObject *v;

    if (n + 1 > sizeof stack) {
        buf = (char *)PyMem_Malloc(n + 1);
        if (!buf) return PyErr_NoMemory();
    }
    memcpy(buf, p, n);
    buf[n] = '\0';
    d = PyOS_string_to_double(buf, &end, NULL);
    if (end != buf + n) {
        PyErr_SetString(PyExc_SystemError,
                        "float lexeme was not fully consumed");
        v = NULL;
    } else if (Py_IS_INFINITY(d)) {
        v = raise_tag("float_overflow", "number overflows binary64", pos);
    } else {
        v = PyFloat_FromDouble(d);
    }
    if (buf != stack) PyMem_Free(buf);
    return v;
}

static PyObject *number_to_py(const uint8_t *doc, uint64_t start, uint64_t stop,
                              uint64_t n) {
    const uint8_t *p;
    size_t len;
    if (stop < start || stop > n) {
        PyErr_SetString(PyExc_SystemError, "number record has an invalid span");
        return NULL;
    }
    p = doc + start;
    len = (size_t)(stop - start);
    if (is_float_lexeme(p, len)) return float_from_lexeme(p, len, start);
    return int_from_lexeme(p, len, start);
}

/* ------------------------------------------------------------ builder ---- */

typedef struct {
    PyObject *obj; /* the open container; owned by this frame */
    PyObject *key; /* pending object key; owned, NULL outside a key/value pair */
    int is_obj;
} Frame;

typedef struct {
    Frame *f;
    size_t n, cap;
    Frame inline_f[160]; /* the reference depth limit is 128 */
    PyObject *root;
} Builder;

static void builder_init(Builder *b) {
    b->f = b->inline_f;
    b->n = 0;
    b->cap = sizeof b->inline_f / sizeof b->inline_f[0];
    b->root = NULL;
}

static void builder_unwind(Builder *b) {
    while (b->n) {
        Frame *f = &b->f[--b->n];
        Py_CLEAR(f->key);
        Py_CLEAR(f->obj);
    }
    Py_CLEAR(b->root);
    if (b->f != b->inline_f) PyMem_Free(b->f);
    b->f = b->inline_f;
    b->cap = sizeof b->inline_f / sizeof b->inline_f[0];
}

static int builder_push(Builder *b, PyObject *obj, int is_obj) {
    if (b->n == b->cap) {
        size_t cap = b->cap * 2;
        Frame *f;
        if (b->f == b->inline_f) {
            f = (Frame *)PyMem_Malloc(cap * sizeof *f);
            if (f) memcpy(f, b->inline_f, b->n * sizeof *f);
        } else {
            f = (Frame *)PyMem_Realloc(b->f, cap * sizeof *f);
        }
        if (!f) {
            Py_DECREF(obj);
            PyErr_NoMemory();
            return -1;
        }
        b->f = f;
        b->cap = cap;
    }
    b->f[b->n].obj = obj;
    b->f[b->n].key = NULL;
    b->f[b->n].is_obj = is_obj;
    b->n++;
    return 0;
}

/* Attach a completed value to the innermost container, or make it the root.
   Steals `v`. */
static int builder_attach(Builder *b, PyObject *v) {
    Frame *f;
    int rc;

    if (b->n == 0) {
        if (b->root) {
            Py_DECREF(v);
            PyErr_SetString(PyExc_SystemError,
                            "tape delivered a second root value");
            return -1;
        }
        b->root = v;
        return 0;
    }
    f = &b->f[b->n - 1];
    if (f->is_obj) {
        if (!f->key) {
            Py_DECREF(v);
            PyErr_SetString(PyExc_SystemError,
                            "tape delivered an object value without a key");
            return -1;
        }
        rc = PyDict_SetItem(f->obj, f->key, v);
        Py_DECREF(v);
        Py_CLEAR(f->key);
    } else {
        rc = PyList_Append(f->obj, v);
        Py_DECREF(v);
    }
    return rc;
}

static int builder_open(Builder *b, int is_obj) {
    PyObject *o = is_obj ? PyDict_New() : PyList_New(0);
    if (!o) return -1;
    return builder_push(b, o, is_obj);
}

static int builder_close(Builder *b, int is_obj) {
    Frame *f;
    PyObject *o;
    if (b->n == 0 || b->f[b->n - 1].is_obj != is_obj) {
        PyErr_SetString(PyExc_SystemError,
                        is_obj ? "tape closed an object that was not open"
                               : "tape closed an array that was not open");
        return -1;
    }
    f = &b->f[b->n - 1];
    if (f->key) {
        Py_CLEAR(f->key);
        PyErr_SetString(PyExc_SystemError, "object closed with a dangling key");
        return -1;
    }
    o = f->obj;
    f->obj = NULL;
    b->n--;
    return builder_attach(b, o);
}

static int builder_key(Builder *b, PyObject *k) {
    Frame *f;
    if (b->n == 0 || !b->f[b->n - 1].is_obj) {
        Py_DECREF(k);
        PyErr_SetString(PyExc_SystemError, "tape delivered a key outside an object");
        return -1;
    }
    f = &b->f[b->n - 1];
    if (f->key) {
        Py_DECREF(k);
        PyErr_SetString(PyExc_SystemError, "tape delivered two keys in a row");
        return -1;
    }
    f->key = k;
    return 0;
}

/* Construct the value tree from `count` records.  Returns a new reference or
   NULL with an exception set; every frame is released on either path. */
static PyObject *build_records(const uint8_t *doc, uint64_t n,
                               const uint8_t *taperec, uint64_t count) {
    Builder b;
    uint64_t i;
    PyObject *out;

    builder_init(&b);
    for (i = 0; i < count; i++) {
        uint64_t w = rd64(taperec + i * TAPE_WORD);
        unsigned kind = REC_KIND(w);
        uint64_t start = REC_START(w), stop = REC_STOP(w);
        PyObject *v;

        if (start > stop || stop > n) {
            PyErr_Format(PyExc_SystemError,
                         "record %llu has an invalid span",
                         (unsigned long long)i);
            goto fail;
        }
        switch (kind) {
        case 0:
            if (builder_open(&b, 0) < 0) goto fail;
            break;
        case 1:
            if (builder_close(&b, 0) < 0) goto fail;
            break;
        case 2:
            if (builder_open(&b, 1) < 0) goto fail;
            break;
        case 3:
            if (builder_close(&b, 1) < 0) goto fail;
            break;
        case 4: /* ',' */
        case 5: /* ':' */
            break;
        case 6:
            Py_INCREF(Py_None);
            if (builder_attach(&b, Py_None) < 0) goto fail;
            break;
        case 7:
            if (builder_attach(&b, Py_NewRef(Py_True)) < 0) goto fail;
            break;
        case 8:
            if (builder_attach(&b, Py_NewRef(Py_False)) < 0) goto fail;
            break;
        case 9:
            v = number_to_py(doc, start, stop, n);
            if (!v) goto fail;
            if (builder_attach(&b, v) < 0) goto fail;
            break;
        case 10:
            v = decode_string(doc, start, stop, n);
            if (!v) goto fail;
            if (b.n && b.f[b.n - 1].is_obj && !b.f[b.n - 1].key) {
                if (builder_key(&b, v) < 0) goto fail;
            } else if (builder_attach(&b, v) < 0) {
                goto fail;
            }
            break;
        default:
            PyErr_Format(PyExc_SystemError, "record %llu has unknown kind %u",
                         (unsigned long long)i, kind);
            goto fail;
        }
    }
    if (b.n != 0 || !b.root) {
        PyErr_SetString(PyExc_SystemError,
                        "tape ended without one complete root value");
        goto fail;
    }
    out = b.root;
    b.root = NULL;
    builder_unwind(&b);
    return out;

fail:
    builder_unwind(&b);
    return NULL;
}

/* -------------------------------------------------------------- entries -- */

/* Parse `arg` into a fresh bytes object: the 16-byte outcome header followed by
   `count` records.  The staging is `16 + 8 * n` bytes, the Lean adapter's own
   capacity rule (`tape_abi.c`), and the object is shrunk to its used size. */
static PyObject *make_tape(PyObject *arg, tape_outcome *o) {
    Py_ssize_t n;
    PyObject *out;
    uint8_t *base;
    PyObject *res;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    if ((uint64_t)n >= TAPE_INPUT_BOUND) {
        /* The entry refuses this before writing, but the staging size would be
           pointless to allocate first. */
        o->status = TAPE_STATUS_INPUT_TOO_LONG;
        o->reason = TAPE_REJECT_NONE;
        o->found = 0;
        o->lit = 0;
        o->offset = (uint64_t)n;
        o->count = 0;
        raise_outcome(o);
        return NULL;
    }
    out = PyBytes_FromStringAndSize(NULL, TAPE_HDR + (Py_ssize_t)n * TAPE_WORD);
    if (!out) return NULL;
    base = (uint8_t *)PyBytes_AS_STRING(out);
    leanllvm_json_tape((const uint8_t *)PyBytes_AS_STRING(arg), (uint64_t)n,
                       TAPE_MAX_INPUT, TAPE_MAX_DEPTH, TAPE_MAX_TOKENS,
                       (uint64_t *)(void *)(base + TAPE_HDR), (uint64_t)n, o);
    wr64(base, o->status | (o->reason << 8) | (o->found << 16) |
                   (o->lit << 24));
    wr64(base + 8, o->offset);
    if (o->status == TAPE_STATUS_OK) {
        res = out;
        if (_PyBytes_Resize(&res, TAPE_HDR + (Py_ssize_t)o->count * TAPE_WORD) <
            0)
            return NULL;
        return res;
    }
    /* A refusal still fills the header so a caller can inspect it, but `parse`
       raises rather than returning a tape that cannot be built. */
    Py_DECREF(out);
    raise_outcome(o);
    return NULL;
}

PyDoc_STRVAR(parse_doc,
             "parse($module, data, /)\n--\n\n"
             "Validate one JSON document and return its packed tape.\n\n"
             "The result is 16 bytes of outcome header followed by one\n"
             "little-endian 64-bit record per token: kind | start << 4 |\n"
             "stop << 34.  Raises JSONDecodeError if the document is refused.");

static PyObject *py_parse(PyObject *self, PyObject *arg) {
    tape_outcome o;
    (void)self;
    return make_tape(arg, &o);
}

PyDoc_STRVAR(build_doc,
             "build($module, data, tape, /)\n--\n\n"
             "Construct the Python value for `data` from a packed tape.\n\n"
             "`data` is the bytes the tape was parsed from and `tape` is\n"
             "what parse() returned for them.");

static PyObject *py_build(PyObject *self, PyObject *args) {
    PyObject *doc, *tape;
    const uint8_t *db;
    Py_ssize_t dn, tn;
    tape_outcome o;
    (void)self;

    if (!PyArg_ParseTuple(args, "OO:build", &doc, &tape)) return NULL;
    if (!PyBytes_Check(doc) || !PyBytes_Check(tape)) {
        PyErr_SetString(PyExc_TypeError, "build() takes two bytes objects");
        return NULL;
    }
    db = (const uint8_t *)PyBytes_AS_STRING(doc);
    dn = PyBytes_GET_SIZE(doc);
    tn = PyBytes_GET_SIZE(tape);
    if (tn < TAPE_HDR || (tn - TAPE_HDR) % TAPE_WORD != 0) {
        PyErr_SetString(PyExc_ValueError, "not a packed tape");
        return NULL;
    }
    {
        const uint8_t *tb = (const uint8_t *)PyBytes_AS_STRING(tape);
        uint64_t w0 = rd64(tb);
        o.status = w0 & 0xFF;
        o.reason = (w0 >> 8) & 0xFF;
        o.found = (w0 >> 16) & 0xFF;
        o.lit = (w0 >> 24) & 0xFF;
        o.offset = rd64(tb + 8);
        o.count = (uint64_t)((tn - TAPE_HDR) / TAPE_WORD);
        if (o.status != TAPE_STATUS_OK) return raise_outcome(&o);
        return build_records(db, (uint64_t)dn, tb + TAPE_HDR, o.count);
    }
}

PyDoc_STRVAR(loads_doc,
             "loads($module, data, /)\n--\n\n"
             "Decode one JSON document from bytes to an ordinary Python value.\n\n"
             "Parses to the packed tape, then constructs the value from its\n"
             "records.  Returns None, bool, int, float, str, list or dict;\n"
             "dicts keep first-insertion order and a repeated key takes its\n"
             "last value.  Raises JSONDecodeError for a refused document.");

static PyObject *py_loads(PyObject *self, PyObject *arg) {
    tape_outcome o;
    PyObject *tape, *v;
    (void)self;

    tape = make_tape(arg, &o);
    if (!tape) return NULL;
    v = build_records((const uint8_t *)PyBytes_AS_STRING(arg),
                      (uint64_t)PyBytes_GET_SIZE(arg),
                      (const uint8_t *)PyBytes_AS_STRING(tape) + TAPE_HDR,
                      (uint64_t)(PyBytes_GET_SIZE(tape) - TAPE_HDR) / TAPE_WORD);
    Py_DECREF(tape);
    return v;
}

PyDoc_STRVAR(stats_doc,
             "stats($module, tape, /)\n--\n\n"
             "Return (total, structural) record counts for a packed tape.\n\n"
             "`structural` counts the records that are not a ',' or ':'\n"
             "separator, which is the event count the gate's structural\n"
             "consumer reports.");

static PyObject *py_stats(PyObject *self, PyObject *arg) {
    Py_ssize_t tn;
    const uint8_t *tb;
    uint64_t total, structural, i;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "stats() takes a bytes tape");
        return NULL;
    }
    tn = PyBytes_GET_SIZE(arg);
    if (tn < TAPE_HDR || (tn - TAPE_HDR) % TAPE_WORD != 0) {
        PyErr_SetString(PyExc_ValueError, "not a packed tape");
        return NULL;
    }
    tb = (const uint8_t *)PyBytes_AS_STRING(arg);
    total = (uint64_t)((tn - TAPE_HDR) / TAPE_WORD);
    structural = 0;
    for (i = 0; i < total; i++) {
        unsigned k = REC_KIND(rd64(tb + TAPE_HDR + i * TAPE_WORD));
        if (k != 4 && k != 5) structural++;
    }
    return Py_BuildValue("(KK)", (unsigned long long)total,
                         (unsigned long long)structural);
}

/* --------------------------------------------------------------- module -- */

PyDoc_STRVAR(module_doc,
             "Experimental JSON decoder over the native tape.\n\n"
             "parse(data) validates a document and returns its packed records;\n"
             "build(data, tape) constructs ordinary Python values from them;\n"
             "loads(data) does both.  The GIL is held for the whole call.");

static PyMethodDef methods[] = {
    {"loads", py_loads, METH_O, loads_doc},
    {"parse", py_parse, METH_O, parse_doc},
    {"build", py_build, METH_VARARGS, build_doc},
    {"stats", py_stats, METH_O, stats_doc},
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "tape_native",
    module_doc,
    -1,
    methods,
    NULL,
    NULL,
    NULL,
    NULL,
};

PyMODINIT_FUNC PyInit_tape_native(void) {
    PyObject *m = PyModule_Create(&moduledef);
    if (!m) return NULL;
    JSONDecodeError = PyErr_NewExceptionWithDoc(
        "tape_native.JSONDecodeError",
        "A refused document: msg is prose, pos a byte offset, reason a tag.",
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
    if (PyModule_AddStringConstant(m, "RECORD_FORMAT", "kind|start<<4|stop<<34") <
        0) {
        Py_DECREF(m);
        return NULL;
    }
    return m;
}
