/* pdjson.c -- bytes to ordinary Python objects, three arms in one CPython
   extension.

   The question this module exists to answer is delivery: at equal input, how
   long does it take to hand back the same ordinary Python value an incumbent
   hands back, and how much of that is the parse and how much the object
   construction?

   All three arms are the same binding technology -- the CPython C API, one
   shared object, one GIL.  The certified tape arm and the yyjson arm build
   with `PyList_New(0)` + `PyList_Append`, `PyDict_New` + `PyDict_SetItem`,
   `PyUnicode_FromStringAndSize` and the scalar constructors.  The delivery
   arm has two builders in the binary: the original (``set_deliver_builder(1)``
   selects it) and the default, which collects a container's members in a
   scratch vector, sizes the list or dict from that count, and stores with
   `PyList_SET_ITEM` / `_PyDict_NewPresized`, and which takes an ASCII path
   through `PyUnicode_New` for validated string bodies.  The delivered object
   graph is the same in both shapes, so a run can price the construction
   change in one process and one yyjson arm.

   Ours (``loads_ours``): `leanllvm_json_tape_flat` validates the document to
   one 64-bit record per token; a recursive descent over the records builds
   dict/list/int/float/str/None.  Strings arrive as source spans, so the build
   decodes JSON escapes there (the producer validates them but does not keep
   the decoded body).

   Delivery (``loads_deliver``): `leanllvm_json_tape_deliver` has the same
   staging, grammar and verdicts but writes the records a builder wants -- no
   comma/colon records, a number's converted int64 or binary64 value, and an
   escaped string's decoded bytes in a scratch arena.  The builder constructs
   `PyLong_FromLongLong`, `PyFloat_FromDouble` or
   `PyUnicode_FromStringAndSize` from those bits and never reparses a lexeme.

   This delivery entry gives up lexeme fidelity by design: the Python `int`
   and `float` it returns are the values yyjson's DOM returns, not the source
   spelling, exponent, or the sign of a zero.  The certified tape arm and the
   Lean paths keep the source spans; nothing in this file changes them.  An
   integer wider than int64 has no carried value and takes the one text
   fallback, `PyLong_FromString`, so acceptance stays the certified entry's;
   no corpus document reaches it.

   yyjson (``loads_yyjson``): `yyjson_read_opts(..., YYJSON_READ_NOFLAG, ...)`
   builds yyjson's immutable DOM; the same helpers walk it and build the same
   Python objects.  yyjson has already decoded escapes, so its build does not.

   Number rule, stated once: a lexeme containing '.', 'e' or 'E' is a Python
   float (correctly rounded binary64); every other lexeme is a Python int of
   arbitrary precision.  Ours decides from the lexeme.  yyjson's DOM has
   already classed the token, so the yyjson arm maps its DOM type: uint/sint ->
   int, real -> float.  The two agree on a document exactly when no integral
   lexeme overflowed the DOM's integer range; the harness's type-strict digest
   is what proves they agree, and a disagreement stops the run.

   The GIL is held throughout.  Nothing here enters Python bytecode, releases
   the GIL, or keeps state between calls beyond the module's error type.
*/
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#include "yyjson.h"
#include "tape_deliver.h"
#include "tape_flat.h"

#define TAPE_MAX_INPUT  1048576ULL
#define TAPE_MAX_DEPTH  128ULL
#define TAPE_MAX_TOKENS 1048576ULL

#define REC_KIND(w)  ((unsigned)((w) & 0xFULL))
#define REC_START(w) ((uint64_t)(((w) >> 4) & 0x3FFFFFFFULL))
#define REC_STOP(w)  ((uint64_t)(((w) >> 34) & 0x3FFFFFFFULL))

static PyObject *DecodeError;

/* Diagnostic knobs for pricing the builder's string path.  The ablated
   builds deliver different objects, so only a labelled timing run may use
   them; the product build leaves both at their default. */
#ifndef PD_ABLATE_STR
#define PD_ABLATE_STR 0
#endif
#ifndef PD_ABLATE_ASCAN
#define PD_ABLATE_ASCAN 0
#endif

#ifdef PDJSON_STATS
static unsigned long long pd_stat_fast_int, pd_stat_slow_int;
static unsigned long long pd_stat_fast_float, pd_stat_slow_float;
static unsigned long long pd_stat_word;

/* Construction counts, one set per builder, so the bracket can say how many
   calls of each kind a document makes in each arm.  They are diagnostic-only:
   the delivery build compiles the macros below to nothing. */
typedef struct {
    unsigned long long lists, list_items, dicts, dict_items;
    unsigned long long strings, str_bytes, ints, floats, bools;
} PdCounts;
static PdCounts pd_c_deliver, pd_c_legacy, pd_c_yy;
#define PD_F(f) (pd_c_deliver.f++)
#define PD_F_ADD(f, v) (pd_c_deliver.f += (v))
#define PD_L(f) (pd_c_legacy.f++)
#define PD_L_ADD(f, v) (pd_c_legacy.f += (v))
#define PD_Y(f) (pd_c_yy.f++)
#define PD_Y_ADD(f, v) (pd_c_yy.f += (v))
#else
#define PD_F(f) ((void)0)
#define PD_F_ADD(f, v) ((void)(v))
#define PD_L(f) ((void)0)
#define PD_L_ADD(f, v) ((void)(v))
#define PD_Y(f) ((void)0)
#define PD_Y_ADD(f, v) ((void)(v))
#endif

#define CAP_TAPE "pdjson.tape"
#define CAP_TAPE_DELIVER "pdjson.tape.deliver"
#define CAP_YYDOC "pdjson.yydoc"

/* ------------------------------------------------------------- helpers --- */

static PyObject *new_unicode(const uint8_t *s, Py_ssize_t n) {
    return PyUnicode_FromStringAndSize((const char *)s, n);
}

static PyObject *new_list(void) { return PyList_New(0); }
static PyObject *new_dict(void) { return PyDict_New(); }
static int list_add(PyObject *list, PyObject *v) {
    return PyList_Append(list, v);
}
static int dict_add(PyObject *d, PyObject *k, PyObject *v) {
    return PyDict_SetItem(d, k, v);
}

/* ----------------------------------------- pre-sized construction ------- */

/* The delivery builder sizes a container before it creates it: a pass over
   the records counts each container's members, so a list is allocated at its
   final length and filled with PyList_SET_ITEM, and a dict is created at its
   final size.  Strings the tape delivers unescaped take an ASCII test instead
   of an escape scan. */

#define PD_HI8 0x8080808080808080ULL

/* A container's members are collected in a scratch vector that starts on the
   stack -- the small containers that dominate a nested document never reach
   the heap -- and the container is created at its final count only when the
   last member has been built.  Lists are then filled with PyList_SET_ITEM
   (one store, no per-member incref/decref) and dicts are created at their
   final size, so no insertion resizes the table. */
#define PD_SMALL_PTRS 32u
#define PD_SMALL_KVS 8u

/* Whether every byte is ASCII.  A string the tape delivers unescaped was
   validated, so no decoding is needed; only the kind has to be chosen. */
static int pd_ascii(const uint8_t *p, size_t n) {
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t w;
        memcpy(&w, p + i, 8);
        if (w & PD_HI8) return 0;
    }
    for (; i < n; i++)
        if (p[i] & 0x80) return 0;
    return 1;
}

/* A non-ASCII body the producer validated as UTF-8: decode it once into a
   small stack buffer while the maximum scalar is tracked, then allocate the
   string at its final kind and widen from the buffer.  CPython's generic
   constructor repeats the whole validation and can widen as it goes; here the
   kind is known before the object exists.  A malformed sequence, or a body
   longer than the buffer, falls back to the generic constructor, so the
   refusal is still CPython's. */
#define PD_UTF8_STACK 256

static PyObject *pd_unicode_from_utf8(const uint8_t *s, Py_ssize_t n) {
    Py_UCS4 buf[PD_UTF8_STACK];
    Py_UCS4 max = 0;
    Py_ssize_t i = 0, chars = 0;
    PyObject *u;
    void *data;
    int kind;

    if (n > PD_UTF8_STACK)
        return PyUnicode_FromStringAndSize((const char *)s, n);
    while (i < n) {
        uint8_t c = s[i];
        Py_UCS4 cp;
        if (c < 0x80) {
            cp = c;
            i += 1;
        } else if ((c & 0xE0) == 0xC0) {
            if (i + 1 >= n || (s[i + 1] & 0xC0) != 0x80) goto generic;
            cp = ((Py_UCS4)(c & 0x1F) << 6) | (Py_UCS4)(s[i + 1] & 0x3F);
            if (cp < 0x80) goto generic;
            i += 2;
        } else if ((c & 0xF0) == 0xE0) {
            if (i + 2 >= n || (s[i + 1] & 0xC0) != 0x80 ||
                (s[i + 2] & 0xC0) != 0x80)
                goto generic;
            cp = ((Py_UCS4)(c & 0x0F) << 12) |
                 ((Py_UCS4)(s[i + 1] & 0x3F) << 6) | (Py_UCS4)(s[i + 2] & 0x3F);
            if (cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF)) goto generic;
            i += 3;
        } else if ((c & 0xF8) == 0xF0) {
            if (i + 3 >= n || (s[i + 1] & 0xC0) != 0x80 ||
                (s[i + 2] & 0xC0) != 0x80 || (s[i + 3] & 0xC0) != 0x80)
                goto generic;
            cp = ((Py_UCS4)(c & 0x07) << 18) |
                 ((Py_UCS4)(s[i + 1] & 0x3F) << 12) |
                 ((Py_UCS4)(s[i + 2] & 0x3F) << 6) |
                 (Py_UCS4)(s[i + 3] & 0x3F);
            if (cp < 0x10000 || cp > 0x10FFFF) goto generic;
            i += 4;
        } else {
            goto generic;
        }
        buf[chars++] = cp;
        if (cp > max) max = cp;
    }
    u = PyUnicode_New(chars, max);
    if (!u) return NULL;
    kind = PyUnicode_KIND(u);
    data = PyUnicode_DATA(u);
    if (kind == PyUnicode_1BYTE_KIND) {
        Py_UCS1 *d = (Py_UCS1 *)data;
        Py_ssize_t k;
        for (k = 0; k < chars; k++) d[k] = (Py_UCS1)buf[k];
    } else if (kind == PyUnicode_2BYTE_KIND) {
        Py_UCS2 *d = (Py_UCS2 *)data;
        Py_ssize_t k;
        for (k = 0; k < chars; k++) d[k] = (Py_UCS2)buf[k];
    } else {
        memcpy(data, buf, (size_t)chars * sizeof(Py_UCS4));
    }
    return u;
generic:
    return PyUnicode_FromStringAndSize((const char *)s, n);
}

/* A validated UTF-8 body as a Python string.  A one-character body is a
   cached object in CPython, so the generic constructor returns it without
   allocating; that is the common case for the dense comparison's `n` key.
   Longer ASCII bodies become a one-byte string with one copy, and a
   non-ASCII body is decoded from bytes the producer already validated,
   without CPython's second validation pass. */
static PyObject *new_unicode_utf8(const uint8_t *s, Py_ssize_t n) {
    PyObject *u;
#if PD_ABLATE_STR
    /* Diagnostic: every string is CPython's cached one-character object, so
       no string is allocated, scanned or decoded. */
    (void)s;
    (void)n;
    return PyUnicode_FromStringAndSize("x", 1);
#endif
    if (n == 1)
        return PyUnicode_FromStringAndSize((const char *)s, 1);
#if PD_ABLATE_ASCAN
    u = PyUnicode_New(n, 127);
    if (!u) return NULL;
    if (n) memcpy(PyUnicode_1BYTE_DATA(u), s, (size_t)n);
    return u;
#endif
    if (n >= 0 && pd_ascii(s, (size_t)n)) {
        u = PyUnicode_New(n, 127);
        if (!u) return NULL;
        if (n) memcpy(PyUnicode_1BYTE_DATA(u), s, (size_t)n);
        return u;
    }
    return pd_unicode_from_utf8(s, n);
}

/* The source span of a delivery string that the producer proved had no
   stage-1 special byte: the body needs no escape scan and no decode decision
   beyond the ASCII test. */
static PyObject *deliver_source_string(const uint8_t *doc, uint64_t n,
                                       uint64_t start, uint64_t stop) {
    if (stop < start + 2 || stop > n) {
        PyErr_SetString(PyExc_SystemError, "string record has an invalid span");
        return NULL;
    }
    return new_unicode_utf8(doc + start + 1, (Py_ssize_t)(stop - start - 2));
}

static PyObject *raise_at(const char *reason, const char *msg, uint64_t pos) {
    PyObject *e = PyObject_CallFunction(DecodeError, "s", msg);
    PyObject *v;
    if (!e) return NULL;
    v = PyLong_FromUnsignedLongLong((unsigned long long)pos);
    if (!v) goto fail;
    if (PyObject_SetAttrString(e, "pos", v) < 0) goto fail;
    Py_DECREF(v);
    v = PyUnicode_FromString(reason);
    if (!v) goto fail;
    if (PyObject_SetAttrString(e, "reason", v) < 0) goto fail;
    Py_DECREF(v);
    PyErr_SetObject(DecodeError, e);
    Py_DECREF(e);
    return NULL;
fail:
    Py_XDECREF(v);
    Py_DECREF(e);
    return NULL;
}

/* -------------------------------------------------------- tape outcomes -- */

static PyObject *raise_tape(const tape_outcome *o) {
    switch (o->status) {
    case TAPE_STATUS_INPUT_TOO_LONG:
        return raise_at("input_too_long",
                        "document exceeds the input limit", o->offset);
    case TAPE_STATUS_DEPTH_EXCEEDED:
        return raise_at("depth_exceeded",
                        "container nesting exceeds the depth limit", o->offset);
    case TAPE_STATUS_OUT_OF_CAPACITY:
        return raise_at("token_limit",
                        "document exceeds the token limit", o->offset);
    case TAPE_STATUS_NO_MEMORY:
        return PyErr_NoMemory();
    case TAPE_STATUS_INVALID:
        break;
    default:
        PyErr_Format(PyExc_SystemError, "tape status %llu is not an outcome",
                     (unsigned long long)o->status);
        return NULL;
    }
    switch (o->reason) {
    case TAPE_REJECT_UNEXPECTED_END:
        return raise_at("unexpected_end", "unexpected end of document",
                        o->offset);
    case TAPE_REJECT_UNEXPECTED_BYTE:
        return raise_at("unexpected_byte", "unexpected byte at this position",
                        o->offset);
    case TAPE_REJECT_BAD_LITERAL:
        return raise_at("bad_literal", "malformed literal", o->offset);
    case TAPE_REJECT_BAD_NUMBER:
        return raise_at("bad_number", "malformed number", o->offset);
    case TAPE_REJECT_UNTERMINATED_STRING:
        return raise_at("unterminated_string", "unterminated string",
                        o->offset);
    case TAPE_REJECT_BAD_ESCAPE:
        return raise_at("bad_escape", "malformed escape", o->offset);
    case TAPE_REJECT_BAD_UTF8:
        return raise_at("bad_utf8", "document is not valid UTF-8", o->offset);
    case TAPE_REJECT_UNPAIRED_SURROGATE:
        return raise_at("unpaired_surrogate",
                        "unpaired surrogate escape", o->offset);
    case TAPE_REJECT_NONCHARACTER:
        return raise_at("noncharacter", "noncharacter code point", o->offset);
    case TAPE_REJECT_CONTROL_CHARACTER:
        return raise_at("control_character", "raw control byte in string",
                        o->offset);
    case TAPE_REJECT_EXPECTED_COLON:
        return raise_at("expected_colon", "expected ':'", o->offset);
    case TAPE_REJECT_EXPECTED_COMMA:
        return raise_at("expected_comma", "expected ','", o->offset);
    case TAPE_REJECT_EXPECTED_CLOSE_BRACKET:
        return raise_at("expected_close_bracket", "expected ']'", o->offset);
    case TAPE_REJECT_EXPECTED_CLOSE_BRACE:
        return raise_at("expected_close_brace", "expected '}'", o->offset);
    case TAPE_REJECT_TRAILING_DATA:
        return raise_at("trailing_data", "trailing data after the root value",
                        o->offset);
    case TAPE_REJECT_BYTE_ORDER_MARK:
        return raise_at("byte_order_mark", "byte-order mark at offset 0",
                        o->offset);
    default:
        return raise_at("unknown", "document was refused", o->offset);
    }
}

/* ---------------------------------------------------------- conversion --- */

/* A hex escape's four digits. */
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

/* Word-at-a-time backslash search: eight source bytes per iteration, and the
   word's literal prefix is stored with one eight-byte move that the escape's
   decoded bytes then overwrite.  Backslash-dense bodies -- the ones that pay
   the expansion at all -- therefore cost a word test per eight bytes and a
   switch per escape, not a branch per byte. */
#define PD_BS8 0x5C5C5C5C5C5C5C5CULL
#define PD_ONES 0x0101010101010101ULL
#define PD_HIGHS 0x8080808080808080ULL

static int has_backslash(const uint8_t *p, size_t n) {
    size_t i = 0;
    /* Keys and short values are common, and a call to memchr costs more than
       the few byte comparisons they need. */
    if (n <= 16) {
        for (; i < n; i++)
            if (p[i] == '\\') return 1;
        return 0;
    }
    return memchr(p, '\\', n) != NULL;
}

/* Decode a string record's body.  `start` is the opening quote's source
   offset, `stop` one past the closing quote. */
static PyObject *tape_string(const uint8_t *doc, uint64_t start, uint64_t stop,
                             uint64_t n) {
    const uint8_t *body;
    size_t blen;
    uint8_t stack[512 + 8];
    uint8_t *buf;
    size_t i, o;
    PyObject *v;

    if (stop < start + 2 || stop > n) {
        PyErr_SetString(PyExc_SystemError, "string record has an invalid span");
        return NULL;
    }
    body = doc + start + 1;
    blen = (size_t)(stop - start - 2);

    if (!has_backslash(body, blen))
        return new_unicode(body, (Py_ssize_t)blen);

    buf = stack;
    if (blen + 8 > sizeof stack) {
        buf = (uint8_t *)PyMem_Malloc((blen ? blen : 1) + 8);
        if (!buf) return PyErr_NoMemory();
    }
    i = 0;
    o = 0;
    for (;;) {
        size_t j = i;
        int found = 0;

        while (j + 8 <= blen) {
            uint64_t w, x, m;
            unsigned k;
            memcpy(&w, body + j, 8);
            x = w ^ PD_BS8;
            m = (x - PD_ONES) & ~x & PD_HIGHS;
            memcpy(buf + o, &w, 8);
            if (m) {
                k = (unsigned)(__builtin_ctzll(m) >> 3);
                o += k;
                j += k;
                found = 1;
                break;
            }
            o += 8;
            j += 8;
        }
        if (!found) {
            while (j < blen) {
                if (body[j] == '\\') {
                    found = 1;
                    break;
                }
                buf[o++] = body[j++];
            }
        }
        i = j;
        if (!found) break;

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
    v = new_unicode(buf, (Py_ssize_t)o);
    if (buf != stack) PyMem_Free(buf);
    return v;

bad_escape:
    if (buf != stack) PyMem_Free(buf);
    return raise_at("bad_escape", "malformed escape", start + 1 + i);
bad_surrogate:
    if (buf != stack) PyMem_Free(buf);
    return raise_at("unpaired_surrogate", "unpaired surrogate escape",
                    start + 1 + i);
}

/* Powers of ten that binary64 holds exactly.  A dividend and divisor drawn
   from this table let one correctly rounded multiply or divide deliver the
   decimal's value, so a decimal with at most 53 significant bits and a
   decimal exponent in [-22, 22] needs no general parser. */
static const double pd_pow10[23] = {
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,  1e8,
    1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17,
    1e18, 1e19, 1e20, 1e21, 1e22,
};

/* The general parser, for a lexeme the fast path will not take: more
   significant digits than binary64 admits exactly, an exponent outside the
   exact-power range, or an integer wider than u64. */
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
        v = raise_at("float_overflow", "number overflows binary64", pos);
    } else {
        v = PyFloat_FromDouble(d);
    }
    if (buf != stack) PyMem_Free(buf);
    return v;
}

/* ---- word-at-a-time number lexeme parsing ------------------------------ */

static const uint64_t pd_pow10u[17] = {
    1ULL, 10ULL, 100ULL, 1000ULL, 10000ULL, 100000ULL, 1000000ULL,
    10000000ULL, 100000000ULL, 1000000000ULL, 10000000000ULL,
    100000000000ULL, 1000000000000ULL, 10000000000000ULL,
    100000000000000ULL, 1000000000000000ULL, 10000000000000000ULL,
};

static inline uint64_t pd_load8(const uint8_t *p) {
    uint64_t w;
    memcpy(&w, p, 8);
    return w;
}

/* One high bit per byte that is an ASCII digit.  Bytes at or above 0x80 are
   excluded before the range test so a UTF-8 continuation byte in the
   document cannot carry into a neighbour's test. */
static inline uint64_t pd_digit_high(uint64_t w) {
    uint64_t lo = w & 0x7F7F7F7F7F7F7F7FULL;
    uint64_t ge = lo + 0x5050505050505050ULL;
    uint64_t lt = lo + 0x4646464646464646ULL;
    return ge & ~lt & 0x8080808080808080ULL &
           ~(w & 0x8080808080808080ULL);
}

static inline unsigned pd_leading_digits(uint64_t w) {
    uint64_t dh = pd_digit_high(w);
    if (dh == 0x8080808080808080ULL) return 8;
    return (unsigned)(__builtin_ctzll(~dh & 0x8080808080808080ULL) >> 3);
}

/* The value of the eight bytes as decimal digits, byte 0 most significant.
   Bytes that are not digits may be anything; lanes are masked so they cannot
   carry into a neighbour on the way. */
static inline uint64_t pd_digits8(uint64_t w) {
    uint64_t x = w & 0x0F0F0F0F0F0F0F0FULL;
    uint64_t t = (x * 10 + (x >> 8)) & 0x00FF00FF00FF00FFULL;
    uint64_t a = (t & 0xFFULL) * 100ULL + ((t >> 16) & 0xFFULL);
    uint64_t b = ((t >> 32) & 0xFFULL) * 100ULL + ((t >> 48) & 0xFFULL);
    return a * 10000ULL + b;
}

/* Parse `-?digits(.digits)?`, no exponent, no more than 16 digits on either
   side.  Returns 1 and sets *out when the whole lexeme was consumed; 0 sends
   the lexeme to the general one-pass parser. */
static int number_fast(const uint8_t *p, size_t len, const uint8_t *end,
                       PyObject **out) {
    size_t i = 0;
    int neg = 0, is_float = 0;
    unsigned n1, n2, nf;
    uint64_t mant, w1, w2, wf;
    long frac = 0;

    if (len == 0) return 0;
    if (p[0] == '-') {
        neg = 1;
        i = 1;
    }
    if ((size_t)(end - (p + i)) < 8) return 0;
    w1 = pd_load8(p + i);
    n1 = pd_leading_digits(w1);
    if (n1 == 0) return 0;
    if (n1 < 8) {
        mant = pd_digits8(w1 << (8 * (8 - n1)));
        i += n1;
    } else {
        if ((size_t)(end - (p + i + 8)) < 8) return 0;
        w2 = pd_load8(p + i + 8);
        n2 = pd_leading_digits(w2);
        if (n2 == 8) {
            /* Exactly sixteen digits, and only as an integer. */
            if (i + 16 != len) return 0;
            mant = pd_digits8(w1) * 100000000ULL + pd_digits8(w2);
            i += 16;
            goto have_digits;
        }
        mant = pd_digits8(w1) * pd_pow10u[n2];
        if (n2) mant += pd_digits8(w2 << (8 * (8 - n2)));
        i += 8 + n2;
    }

have_digits:
    if (i < len && p[i] == '.') {
        i++;
        is_float = 1;
        if ((size_t)(end - (p + i)) < 8) return 0;
        wf = pd_load8(p + i);
        nf = pd_leading_digits(wf);
        if (nf == 0 || nf == 8) return 0;
        if (mant > UINT64_MAX / pd_pow10u[nf]) return 0;
        mant = mant * pd_pow10u[nf] + pd_digits8(wf << (8 * (8 - nf)));
        frac = (long)nf;
        i += nf;
    }
    if (i != len) return 0;

    if (!is_float) {
        if (!neg && mant <= (uint64_t)LLONG_MAX) {
#ifdef PDJSON_STATS
            pd_stat_fast_int++;
            pd_stat_word++;
#endif
            *out = PyLong_FromLongLong((long long)mant);
            return 1;
        }
        if (neg && mant <= (uint64_t)LLONG_MAX + 1) {
#ifdef PDJSON_STATS
            pd_stat_fast_int++;
            pd_stat_word++;
#endif
            *out = (mant == (uint64_t)LLONG_MAX + 1)
                       ? PyLong_FromLongLong(LLONG_MIN)
                       : PyLong_FromLongLong(-(long long)mant);
            return 1;
        }
        return 0;
    }
    if (mant <= (1ULL << 53)) {
        double d = (double)mant / pd_pow10[frac];
#ifdef PDJSON_STATS
        pd_stat_fast_float++;
        pd_stat_word++;
#endif
        *out = PyFloat_FromDouble(neg ? -d : d);
        return 1;
    }
    return 0;
}

/* An integer wider than u64 (or with more digits than one accumulates):
   copy the lexeme and let Python parse arbitrary precision. */
static PyObject *int_from_lexeme_slow(const uint8_t *p, size_t n) {
    char stack[64];
    char *buf = stack;
    PyObject *v;
    if (n + 1 > sizeof stack) {
        buf = (char *)PyMem_Malloc(n + 1);
        if (!buf) return PyErr_NoMemory();
    }
    memcpy(buf, p, n);
    buf[n] = '\0';
    v = PyLong_FromString(buf, NULL, 10);
    if (buf != stack) PyMem_Free(buf);
    return v;
}

/* A number record: the word-at-a-time parser for the shapes that dominate
   documents, then, for a lexeme it will not take (an exponent, more than
   sixteen digits, a fraction wider than eight), one pass that classifies the
   lexeme, accumulates its significant digits into a u64, and counts the
   digits after the radix point.  An integer needs only a sign test, and a
   decimal whose mantissa fits binary64 exactly needs one exact power-of-ten
   divide. */
static PyObject *tape_number(const uint8_t *doc, uint64_t start, uint64_t stop,
                             uint64_t n) {
    const uint8_t *p;
    size_t len, i;
    int neg = 0, is_float = 0, mant_ok = 1, after_point = 0, exp_sat = 0;
    uint64_t mant = 0;
    long frac = 0, exp10 = 0;
    PyObject *v;

    if (stop < start || stop > n) {
        PyErr_SetString(PyExc_SystemError, "number record has an invalid span");
        return NULL;
    }
    p = doc + start;
    len = (size_t)(stop - start);
    if (len == 0) {
        PyErr_SetString(PyExc_SystemError, "number record has an empty span");
        return NULL;
    }

    if (number_fast(p, len, doc + n, &v)) return v;

    i = 0;
    if (p[0] == '-') {
        neg = 1;
        i = 1;
    }
    for (; i < len; i++) {
        uint8_t c = p[i];
        if (c >= '0' && c <= '9') {
            unsigned dig = (unsigned)(c - '0');
            if (mant_ok) {
                if (mant > (UINT64_MAX - dig) / 10) mant_ok = 0;
                else mant = mant * 10 + dig;
            }
            if (after_point) frac++;
        } else if (c == '.') {
            is_float = 1;
            after_point = 1;
        } else if (c == 'e' || c == 'E') {
            int eneg = 0;
            long ev = 0;
            is_float = 1;
            i++;
            if (i < len && (p[i] == '+' || p[i] == '-')) {
                eneg = p[i] == '-';
                i++;
            }
            for (; i < len; i++) {
                uint8_t e = p[i];
                if (e < '0' || e > '9') {
                    PyErr_SetString(PyExc_SystemError,
                                    "number record is not a decimal lexeme");
                    return NULL;
                }
                if (ev < 1000000L)
                    ev = ev * 10 + (long)(e - '0');
                else
                    exp_sat = 1;
            }
            exp10 = eneg ? -ev : ev;
            break;
        } else {
            PyErr_SetString(PyExc_SystemError,
                            "number record is not a decimal lexeme");
            return NULL;
        }
    }

    if (!is_float) {
        if (mant_ok) {
            if (!neg && mant <= (uint64_t)LLONG_MAX) {
#ifdef PDJSON_STATS
                pd_stat_fast_int++;
#endif
                return PyLong_FromLongLong((long long)mant);
            }
            if (neg && mant <= (uint64_t)LLONG_MAX + 1) {
#ifdef PDJSON_STATS
                pd_stat_fast_int++;
#endif
                if (mant == (uint64_t)LLONG_MAX + 1)
                    return PyLong_FromLongLong(LLONG_MIN);
                return PyLong_FromLongLong(-(long long)mant);
            }
        }
#ifdef PDJSON_STATS
        pd_stat_slow_int++;
#endif
        return int_from_lexeme_slow(p, len);
    }

    if (mant_ok && !exp_sat) {
        long e = exp10 - frac;
        if (mant <= (1ULL << 53) && e >= -22 && e <= 22) {
            double d;
            if (e >= 0) d = (double)mant * pd_pow10[e];
            else d = (double)mant / pd_pow10[-e];
#ifdef PDJSON_STATS
            pd_stat_fast_float++;
#endif
            return PyFloat_FromDouble(neg ? -d : d);
        }
        if (mant == 0) {
            /* A zero mantissa is zero however large the exponent; the
               general parser would only spend time discovering that. */
#ifdef PDJSON_STATS
            pd_stat_fast_float++;
#endif
            return PyFloat_FromDouble(neg ? -0.0 : 0.0);
        }
    }
#ifdef PDJSON_STATS
    pd_stat_slow_float++;
#endif
    v = float_from_lexeme(p, len, start);
    return v;
}

/* ------------------------------------------------- delivery conversion -- */

/* A delivery integer record.  The producer's tag already says the lexeme has
   no '.', 'e' or 'E', so this accumulates digits; it never asks what type the
   text looks like. */
static PyObject *deliver_int(const uint8_t *p, size_t len, const uint8_t *end) {
    PyObject *v;
    size_t i = 0;
    int neg = 0, mant_ok = 1;
    uint64_t mant = 0;

    if (len == 0) {
        PyErr_SetString(PyExc_SystemError, "integer record has an empty span");
        return NULL;
    }
    if (number_fast(p, len, end, &v)) return v;
    if (p[0] == '-') {
        neg = 1;
        i = 1;
    }
    for (; i < len; i++) {
        uint8_t c = p[i];
        unsigned dig;
        if (c < '0' || c > '9') {
            PyErr_SetString(PyExc_SystemError,
                            "integer record is not a decimal lexeme");
            return NULL;
        }
        dig = (unsigned)(c - '0');
        if (mant_ok) {
            if (mant > (UINT64_MAX - dig) / 10) mant_ok = 0;
            else mant = mant * 10 + dig;
        }
    }
    if (mant_ok) {
        if (!neg && mant <= (uint64_t)LLONG_MAX)
            return PyLong_FromLongLong((long long)mant);
        if (neg && mant <= (uint64_t)LLONG_MAX + 1)
            return (mant == (uint64_t)LLONG_MAX + 1)
                       ? PyLong_FromLongLong(LLONG_MIN)
                       : PyLong_FromLongLong(-(long long)mant);
    }
    return int_from_lexeme_slow(p, len);
}

/* ------------------------------------------------------------- tape build - */

/* Object member names repeat heavily: the corpus's dense document has three
   distinct keys behind 97,815 members.  The builder memoises a key by its
   bytes and reuses the object, which is what CPython's own `_json` scanner
   does with `scanner->memo`; a memoised key is ordinary and immutable, and
   only its identity is shared.  The table lives for one build call. */
#define PD_KEY_MEMO 64

typedef struct {
    PyObject *obj;
    const uint8_t *p;
    uint32_t len;
    uint32_t hash;
} PdKeyMemo;

typedef struct {
    const uint8_t *doc;
    uint64_t n;
    const uint64_t *rec;
    uint64_t count;
    uint64_t ip;
    const uint8_t *arena;
    uint64_t arena_used;
    PdKeyMemo *memo;
} TapeCursor;

static uint32_t pd_key_hash(const uint8_t *p, size_t n) {
    uint32_t h = 2166136261u;
    size_t i;
    for (i = 0; i < n; i++) h = (h ^ p[i]) * 16777619u;
    return h;
}

/* The memoised object for a member name, or a newly built one that is then
   held by the table.  A one-character body is CPython's cached object and
   needs no table. */
static PyObject *pd_memo_key(TapeCursor *c, const uint8_t *p, size_t n) {
    PdKeyMemo *m = c->memo;
    uint32_t h, i, probes = 0;
    if (!m || n <= 1) return new_unicode_utf8(p, (Py_ssize_t)n);
    h = pd_key_hash(p, n);
    i = h & (PD_KEY_MEMO - 1);
    for (;;) {
        if (!m[i].obj) {
            PyObject *u = new_unicode_utf8(p, (Py_ssize_t)n);
            if (!u) return NULL;
            m[i].obj = u;
            m[i].p = p;
            m[i].len = (uint32_t)n;
            m[i].hash = h;
            Py_INCREF(u);
            return u;
        }
        if (m[i].hash == h && m[i].len == (uint32_t)n &&
            memcmp(m[i].p, p, n) == 0) {
            Py_INCREF(m[i].obj);
            return m[i].obj;
        }
        i = (i + 1) & (PD_KEY_MEMO - 1);
        if (++probes == PD_KEY_MEMO)
            /* The table is full of other names: build this one without
               memoising it, so a document with many distinct keys still
               terminates and only loses the sharing. */
            return new_unicode_utf8(p, (Py_ssize_t)n);
    }
}

static PyObject *tape_value(TapeCursor *c, unsigned depth);

static PyObject *tape_value(TapeCursor *c, unsigned depth) {
    uint64_t w, start, stop;

    if (c->ip >= c->count) {
        PyErr_SetString(PyExc_SystemError, "tape ended before a value");
        return NULL;
    }
    w = c->rec[c->ip++];
    start = REC_START(w);
    stop = REC_STOP(w);
    if (start > stop || stop > c->n) {
        PyErr_SetString(PyExc_SystemError, "record has an invalid span");
        return NULL;
    }
    switch (REC_KIND(w)) {
    case 0: { /* '[' */
        PyObject *list;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError, "tape nests past the depth limit");
            return NULL;
        }
        list = new_list();
        if (!list) return NULL;
        for (;;) {
            uint64_t w2;
            unsigned k;
            PyObject *v;
            if (c->ip >= c->count) goto short_array;
            w2 = c->rec[c->ip];
            k = REC_KIND(w2);
            if (k == 4) { c->ip++; continue; }   /* ',' */
            if (k == 1) { c->ip++; return list; } /* ']' */
            v = tape_value(c, depth + 1);
            if (!v) goto fail_list;
            if (list_add(list, v) < 0) {
                Py_DECREF(v);
                goto fail_list;
            }
            Py_DECREF(v);
        }
    short_array:
        PyErr_SetString(PyExc_SystemError, "tape array has no closing record");
    fail_list:
        Py_DECREF(list);
        return NULL;
    }
    case 2: { /* '{' */
        PyObject *dict;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError, "tape nests past the depth limit");
            return NULL;
        }
        dict = new_dict();
        if (!dict) return NULL;
        for (;;) {
            uint64_t wk;
            unsigned k;
            PyObject *key, *v;
            int rc;
            if (c->ip >= c->count) goto short_object;
            wk = c->rec[c->ip];
            k = REC_KIND(wk);
            if (k == 4) { c->ip++; continue; }   /* ',' */
            if (k == 3) { c->ip++; return dict; } /* '}' */
            if (k != 10) {
                PyErr_SetString(PyExc_SystemError,
                                "tape object member has no string key");
                goto fail_dict;
            }
            c->ip++;
            key = tape_string(c->doc, REC_START(wk), REC_STOP(wk), c->n);
            if (!key) goto fail_dict;
            while (c->ip < c->count && REC_KIND(c->rec[c->ip]) == 5) c->ip++;
            v = tape_value(c, depth + 1);
            if (!v) {
                Py_DECREF(key);
                goto fail_dict;
            }
            rc = dict_add(dict, key, v);
            Py_DECREF(key);
            Py_DECREF(v);
            if (rc < 0) goto fail_dict;
        }
    short_object:
        PyErr_SetString(PyExc_SystemError, "tape object has no closing record");
    fail_dict:
        Py_DECREF(dict);
        return NULL;
    }
    case 6:
        Py_RETURN_NONE;
    case 7:
        Py_RETURN_TRUE;
    case 8:
        Py_RETURN_FALSE;
    case 9:
        return tape_number(c->doc, start, stop, c->n);
    case 10:
        return tape_string(c->doc, start, stop, c->n);
    default:
        PyErr_Format(PyExc_SystemError, "record kind %u is not a value",
                     REC_KIND(w));
        return NULL;
    }
}

/* --------------------------------------------------- delivery tape build - */

/* A delivery tape has no separator records: an array's members follow one
   another until `]`, and an object's members are a string key immediately
   followed by its value until `}`.  Numbers carry their value, and an escaped
   string names arena bytes, so the builder never reparses text. */
static PyObject *deliver_value(TapeCursor *c, unsigned depth) {
    uint64_t w, start, stop;
    unsigned kind;

    if (c->ip >= c->count) {
        PyErr_SetString(PyExc_SystemError, "delivery tape ended before a value");
        return NULL;
    }
    w = c->rec[c->ip++];
    kind = REC_KIND(w);
    start = REC_START(w);
    stop = REC_STOP(w);
    if (kind != TAPE_DELIVER_NUMBER_INT && kind != TAPE_DELIVER_NUMBER_FLOAT &&
        kind != TAPE_DELIVER_NUMBER_BIGINT &&
        (start > stop || stop > c->n)) {
        PyErr_SetString(PyExc_SystemError, "record has an invalid span");
        return NULL;
    }
    switch (kind) {
    case 0: { /* '[' */
        PyObject *list;
        uint64_t nitems = 0;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery tape nests past the depth limit");
            return NULL;
        }
        list = new_list();
        if (!list) return NULL;
        for (;;) {
            PyObject *v;
            if (c->ip >= c->count) goto short_array;
            if (REC_KIND(c->rec[c->ip]) == 1) { /* ']' */
                c->ip++;
                PD_L(lists);
                PD_L_ADD(list_items, nitems);
                return list;
            }
            v = deliver_value(c, depth + 1);
            if (!v) goto fail_list;
            if (list_add(list, v) < 0) {
                Py_DECREF(v);
                goto fail_list;
            }
            Py_DECREF(v);
            nitems++;
        }
    short_array:
        PyErr_SetString(PyExc_SystemError,
                        "delivery array has no closing record");
    fail_list:
        Py_DECREF(list);
        return NULL;
    }
    case 2: { /* '{' */
        PyObject *dict;
        uint64_t nitems = 0;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery tape nests past the depth limit");
            return NULL;
        }
        dict = new_dict();
        if (!dict) return NULL;
        for (;;) {
            uint64_t wk;
            PyObject *key, *v;
            int rc;
            if (c->ip >= c->count) goto short_object;
            wk = c->rec[c->ip];
            if (REC_KIND(wk) == 3) { /* '}' */
                c->ip++;
                PD_L(dicts);
                PD_L_ADD(dict_items, nitems);
                return dict;
            }
            if (REC_KIND(wk) != 10 && REC_KIND(wk) != 12) {
                PyErr_SetString(PyExc_SystemError,
                                "delivery object member has no string key");
                goto fail_dict;
            }
            c->ip++;
            if (REC_KIND(wk) == 12) {
                uint64_t ks = REC_START(wk), ke = REC_STOP(wk);
                if (ks > ke || ke > c->arena_used) {
                    PyErr_SetString(PyExc_SystemError,
                                    "arena key has an invalid span");
                    goto fail_dict;
                }
                key = new_unicode(c->arena + ks, (Py_ssize_t)(ke - ks));
            } else {
                key = tape_string(c->doc, REC_START(wk), REC_STOP(wk), c->n);
            }
            if (!key) goto fail_dict;
            v = deliver_value(c, depth + 1);
            if (!v) {
                Py_DECREF(key);
                goto fail_dict;
            }
            rc = dict_add(dict, key, v);
            Py_DECREF(key);
            Py_DECREF(v);
            if (rc < 0) goto fail_dict;
            nitems++;
        }
    short_object:
        PyErr_SetString(PyExc_SystemError,
                        "delivery object has no closing record");
    fail_dict:
        Py_DECREF(dict);
        return NULL;
    }
    case 6:
        PD_L(bools);
        Py_RETURN_NONE;
    case 7:
        PD_L(bools);
        Py_RETURN_TRUE;
    case 8:
        PD_L(bools);
        Py_RETURN_FALSE;
    case TAPE_DELIVER_NUMBER_INT:
    case TAPE_DELIVER_NUMBER_FLOAT: {
        uint64_t lo, hi, payload, src;
        if (c->ip >= c->count) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery number record is truncated");
            return NULL;
        }
        hi = c->rec[c->ip++];
        lo = w >> 4;
        payload = lo | ((hi & 0xFu) << 60);
        src = hi >> 4;
        if (kind == TAPE_DELIVER_NUMBER_INT) {
            int64_t v;
            memcpy(&v, &payload, sizeof v);
            PD_L(ints);
            return PyLong_FromLongLong((long long)v);
        } else {
            double d;
            memcpy(&d, &payload, sizeof d);
            if (!Py_IS_FINITE(d))
                return raise_at("float_overflow",
                                "number overflows binary64", src);
            PD_L(floats);
            return PyFloat_FromDouble(d);
        }
    }
    case TAPE_DELIVER_NUMBER_BIGINT:
        PD_L(ints);
        return deliver_int(c->doc + start, (size_t)(stop - start),
                           c->doc + c->n);
    case TAPE_DELIVER_STRING: {
        PyObject *s = tape_string(c->doc, start, stop, c->n);
        if (s) {
            PD_L(strings);
            if (stop >= start + 2) PD_L_ADD(str_bytes, stop - start - 2);
        }
        return s;
    }
    case TAPE_DELIVER_STRING_ARENA:
        if (start > stop || stop > c->arena_used) {
            PyErr_SetString(PyExc_SystemError,
                            "arena string has an invalid span");
            return NULL;
        }
        PD_L(strings);
        PD_L_ADD(str_bytes, stop - start);
        return new_unicode(c->arena + start, (Py_ssize_t)(stop - start));
    default:
        PyErr_Format(PyExc_SystemError,
                     "record kind %u is not a delivery value", kind);
        return NULL;
    }
}

/* The same delivery tape, built into pre-sized containers.  Small containers
   are collected in a stack scratch vector and handed to PyList_SET_ITEM /
   _PyDict_NewPresized in one store; a container that outgrows the vector is
   counted from the remaining records and filled in place.  The delivered
   object graph is identical to deliver_value's. */

typedef struct {
    PyObject *key, *value;
} PdKV;

static PyObject *deliver_value_fast(TapeCursor *c, unsigned depth);

static PyObject *deliver_value_fast(TapeCursor *c, unsigned depth) {
    uint64_t w, start, stop;
    unsigned kind;

    if (c->ip >= c->count) {
        PyErr_SetString(PyExc_SystemError, "delivery tape ended before a value");
        return NULL;
    }
    w = c->rec[c->ip++];
    kind = REC_KIND(w);
    start = REC_START(w);
    stop = REC_STOP(w);
    if (kind != TAPE_DELIVER_NUMBER_INT && kind != TAPE_DELIVER_NUMBER_FLOAT &&
        kind != TAPE_DELIVER_NUMBER_BIGINT &&
        (start > stop || stop > c->n)) {
        PyErr_SetString(PyExc_SystemError, "record has an invalid span");
        return NULL;
    }
    switch (kind) {
    case 0: { /* '[' */
        PyObject *small[PD_SMALL_PTRS];
        PyObject **vec = small;
        uint64_t n = 0, cap = PD_SMALL_PTRS, i;
        PyObject *list;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery tape nests past the depth limit");
            return NULL;
        }
        for (;;) {
            PyObject *v;
            if (c->ip >= c->count) goto short_array;
            if (REC_KIND(c->rec[c->ip]) == 1) { /* ']' */
                c->ip++;
                break;
            }
            v = deliver_value_fast(c, depth + 1);
            if (!v) goto fail_vec;
            if (n == cap) {
                uint64_t ncap = cap * 2;
                PyObject **nv = (PyObject **)PyMem_Realloc(
                    vec == small ? NULL : vec, (size_t)ncap * sizeof *nv);
                if (!nv) {
                    Py_DECREF(v);
                    PyErr_NoMemory();
                    goto fail_vec;
                }
                if (vec == small)
                    memcpy(nv, small, (size_t)n * sizeof *nv);
                vec = nv;
                cap = ncap;
            }
            vec[n++] = v;
        }
        PD_F(lists);
        PD_F_ADD(list_items, n);
        list = PyList_New((Py_ssize_t)n);
        if (!list) goto fail_vec;
        for (i = 0; i < n; i++)
            PyList_SET_ITEM(list, (Py_ssize_t)i, vec[i]);
        if (vec != small) PyMem_Free(vec);
        return list;
    short_array:
        PyErr_SetString(PyExc_SystemError,
                        "delivery array has no closing record");
    fail_vec:
        for (i = 0; i < n; i++) Py_DECREF(vec[i]);
        if (vec != small) PyMem_Free(vec);
        return NULL;
    }
    case 2: { /* '{' */
        PdKV small[PD_SMALL_KVS];
        PdKV *vec = small;
        uint64_t n = 0, cap = PD_SMALL_KVS, i;
        PyObject *dict;
        if (depth >= TAPE_MAX_DEPTH) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery tape nests past the depth limit");
            return NULL;
        }
        for (;;) {
            uint64_t wk;
            PyObject *key, *v;
            if (c->ip >= c->count) goto short_object;
            wk = c->rec[c->ip];
            if (REC_KIND(wk) == 3) { /* '}' */
                c->ip++;
                break;
            }
            if (REC_KIND(wk) != 10 && REC_KIND(wk) != 12) goto no_key;
            c->ip++;
            if (REC_KIND(wk) == 12) {
                uint64_t ks = REC_START(wk), ke = REC_STOP(wk);
                if (ks > ke || ke > c->arena_used) goto bad_arena_key;
                key = pd_memo_key(c, c->arena + ks, (size_t)(ke - ks));
            } else {
                uint64_t ks = REC_START(wk), ke = REC_STOP(wk);
                if (ke < ks + 2 || ke > c->n) {
                    PyErr_SetString(PyExc_SystemError,
                                    "string record has an invalid span");
                    goto fail_kv;
                }
                key = pd_memo_key(c, c->doc + ks + 1,
                                  (size_t)(ke - ks - 2));
            }
            if (!key) goto fail_kv;
            v = deliver_value_fast(c, depth + 1);
            if (!v) {
                Py_DECREF(key);
                goto fail_kv;
            }
            if (n == cap) {
                uint64_t ncap = cap * 2;
                PdKV *nv = (PdKV *)PyMem_Realloc(
                    vec == small ? NULL : vec, (size_t)ncap * sizeof *nv);
                if (!nv) {
                    Py_DECREF(key);
                    Py_DECREF(v);
                    PyErr_NoMemory();
                    goto fail_kv;
                }
                if (vec == small)
                    memcpy(nv, small, (size_t)n * sizeof *nv);
                vec = nv;
                cap = ncap;
            }
            vec[n].key = key;
            vec[n].value = v;
            n++;
        }
        PD_F(dicts);
        PD_F_ADD(dict_items, n);
        dict = n ? _PyDict_NewPresized((Py_ssize_t)n) : PyDict_New();
        if (!dict) goto fail_kv;
        for (i = 0; i < n; i++) {
            int rc = PyDict_SetItem(dict, vec[i].key, vec[i].value);
            Py_DECREF(vec[i].key);
            Py_DECREF(vec[i].value);
            if (rc < 0) {
                uint64_t j;
                for (j = i + 1; j < n; j++) {
                    Py_DECREF(vec[j].key);
                    Py_DECREF(vec[j].value);
                }
                Py_DECREF(dict);
                if (vec != small) PyMem_Free(vec);
                return NULL;
            }
        }
        if (vec != small) PyMem_Free(vec);
        return dict;
    short_object:
        PyErr_SetString(PyExc_SystemError,
                        "delivery object has no closing record");
        goto fail_kv;
    no_key:
        PyErr_SetString(PyExc_SystemError,
                        "delivery object member has no string key");
        goto fail_kv;
    bad_arena_key:
        PyErr_SetString(PyExc_SystemError, "arena key has an invalid span");
    fail_kv:
        for (i = 0; i < n; i++) {
            Py_DECREF(vec[i].key);
            Py_DECREF(vec[i].value);
        }
        if (vec != small) PyMem_Free(vec);
        return NULL;
    }
    case 6:
        PD_F(bools);
        Py_RETURN_NONE;
    case 7:
        PD_F(bools);
        Py_RETURN_TRUE;
    case 8:
        PD_F(bools);
        Py_RETURN_FALSE;
    case TAPE_DELIVER_NUMBER_INT:
    case TAPE_DELIVER_NUMBER_FLOAT: {
        uint64_t lo, hi, payload, src;
        if (c->ip >= c->count) {
            PyErr_SetString(PyExc_SystemError,
                            "delivery number record is truncated");
            return NULL;
        }
        hi = c->rec[c->ip++];
        lo = w >> 4;
        payload = lo | ((hi & 0xFu) << 60);
        src = hi >> 4;
        if (kind == TAPE_DELIVER_NUMBER_INT) {
            int64_t v;
            memcpy(&v, &payload, sizeof v);
            PD_F(ints);
            return PyLong_FromLongLong((long long)v);
        } else {
            double d;
            memcpy(&d, &payload, sizeof d);
            if (!Py_IS_FINITE(d))
                return raise_at("float_overflow",
                                "number overflows binary64", src);
            PD_F(floats);
            return PyFloat_FromDouble(d);
        }
    }
    case TAPE_DELIVER_NUMBER_BIGINT:
        PD_F(ints);
        return deliver_int(c->doc + start, (size_t)(stop - start),
                           c->doc + c->n);
    case TAPE_DELIVER_STRING: {
        PyObject *s = deliver_source_string(c->doc, c->n, start, stop);
        if (s) {
            PD_F(strings);
            PD_F_ADD(str_bytes, stop - start - 2);
        }
        return s;
    }
    case TAPE_DELIVER_STRING_ARENA:
        if (start > stop || stop > c->arena_used) {
            PyErr_SetString(PyExc_SystemError,
                            "arena string has an invalid span");
            return NULL;
        }
        PD_F(strings);
        PD_F_ADD(str_bytes, stop - start);
        return new_unicode_utf8(c->arena + start, (Py_ssize_t)(stop - start));
    default:
        PyErr_Format(PyExc_SystemError,
                     "record kind %u is not a delivery value", kind);
        return NULL;
    }
}

/* Which delivery builder an entry uses.  The default is the pre-sized one;
   the selector exists so a run can price the old shape in the same binary. */
static int pd_deliver_legacy;

static PyObject *deliver_build(TapeCursor *c) {
    PdKeyMemo memo[PD_KEY_MEMO];
    PyObject *v;
    unsigned i;
    if (pd_deliver_legacy) return deliver_value(c, 0);
    memset(memo, 0, sizeof memo);
    c->memo = memo;
    v = deliver_value_fast(c, 0);
    c->memo = NULL;
    for (i = 0; i < PD_KEY_MEMO; i++) Py_CLEAR(memo[i].obj);
    return v;
}

/* ----------------------------------------------------------- yyjson build - */

static PyObject *yy_value(const yyjson_val *v) {
    if (yyjson_is_null(v)) {
        PD_Y(bools);
        Py_RETURN_NONE;
    }
    if (yyjson_is_true(v)) {
        PD_Y(bools);
        Py_RETURN_TRUE;
    }
    if (yyjson_is_false(v)) {
        PD_Y(bools);
        Py_RETURN_FALSE;
    }
    if (yyjson_is_str(v)) {
        PD_Y(strings);
        PD_Y_ADD(str_bytes, yyjson_get_len(v));
        return new_unicode((const uint8_t *)yyjson_get_str(v),
                           (Py_ssize_t)yyjson_get_len(v));
    }
    if (yyjson_is_uint(v)) {
        PD_Y(ints);
        return PyLong_FromUnsignedLongLong(yyjson_get_uint(v));
    }
    if (yyjson_is_sint(v)) {
        PD_Y(ints);
        return PyLong_FromLongLong(yyjson_get_sint(v));
    }
    if (yyjson_is_real(v)) {
        PD_Y(floats);
        return PyFloat_FromDouble(yyjson_get_real(v));
    }
    if (yyjson_is_arr(v)) {
        PyObject *list = new_list();
        yyjson_arr_iter iter;
        yyjson_val *item;
        if (!list) return NULL;
        PD_Y(lists);
        PD_Y_ADD(list_items, yyjson_arr_size(v));
        yyjson_arr_iter_init(v, &iter);
        while ((item = yyjson_arr_iter_next(&iter))) {
            PyObject *e = yy_value(item);
            if (!e) goto fail;
            if (list_add(list, e) < 0) {
                Py_DECREF(e);
                goto fail;
            }
            Py_DECREF(e);
        }
        return list;
    fail:
        Py_DECREF(list);
        return NULL;
    }
    if (yyjson_is_obj(v)) {
        PyObject *dict = new_dict();
        yyjson_obj_iter iter;
        yyjson_val *key;
        if (!dict) return NULL;
        PD_Y(dicts);
        PD_Y_ADD(dict_items, yyjson_obj_size(v));
        yyjson_obj_iter_init(v, &iter);
        while ((key = yyjson_obj_iter_next(&iter))) {
            PyObject *k, *e;
            int rc;
            yyjson_val *val = yyjson_obj_iter_get_val(key);
            k = new_unicode((const uint8_t *)yyjson_get_str(key),
                            (Py_ssize_t)yyjson_get_len(key));
            if (!k) goto fail_obj;
            e = yy_value(val);
            if (!e) {
                Py_DECREF(k);
                goto fail_obj;
            }
            rc = dict_add(dict, k, e);
            Py_DECREF(k);
            Py_DECREF(e);
            if (rc < 0) goto fail_obj;
        }
        return dict;
    fail_obj:
        Py_DECREF(dict);
        return NULL;
    }
    PyErr_Format(PyExc_SystemError, "yyjson value type %u is not mapped",
                 (unsigned)yyjson_get_type(v));
    return NULL;
}

/* -------------------------------------------------------------- records -- */

static int tape_records(const uint8_t *doc, size_t n, uint64_t **out,
                        uint64_t *count, uint8_t **arena_out,
                        uint64_t *arena_used, int delivery) {
    tape_outcome o;
    uint64_t *rec;
    uint8_t *arena = NULL;
    uint64_t arena_cap = 0;

    if ((uint64_t)n > TAPE_INPUT_BOUND) {
        PyErr_SetString(DecodeError, "document exceeds the tape's input bound");
        return -1;
    }
    /* A delivery number is two words, so its worst-case record count is below
       2n; the certified tape stays one word per token. */
    rec = (uint64_t *)PyMem_Malloc((n ? (delivery ? 2 * (uint64_t)n
                                                  : (uint64_t)n)
                                        : 1) * sizeof(uint64_t));
    if (!rec) {
        PyErr_NoMemory();
        return -1;
    }
    if (delivery) {
        arena_cap = (uint64_t)n + 64;
        arena = (uint8_t *)PyMem_Malloc(arena_cap ? (size_t)arena_cap : 1);
        if (!arena) {
            PyMem_Free(rec);
            PyErr_NoMemory();
            return -1;
        }
        leanllvm_json_tape_deliver(doc, (uint64_t)n, TAPE_MAX_INPUT,
                                   TAPE_MAX_DEPTH, TAPE_MAX_TOKENS, rec,
                                   2 * (uint64_t)n, arena, arena_cap,
                                   arena_used, &o);
    } else {
        leanllvm_json_tape_flat(doc, (uint64_t)n, TAPE_MAX_INPUT,
                                TAPE_MAX_DEPTH, TAPE_MAX_TOKENS, rec,
                                (uint64_t)n, &o);
    }
    if (o.status != TAPE_STATUS_OK) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        raise_tape(&o);
        return -1;
    }
    *out = rec;
    *count = o.count;
    if (arena_out) *arena_out = arena;
    return 0;
}

typedef struct {
    uint64_t *rec;
    uint64_t count;
    uint8_t *arena;
    uint64_t arena_used;
} TapeCap;

static void tape_cap_free(PyObject *caps) {
    TapeCap *t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE);
    if (t) {
        PyMem_Free(t->rec);
        PyMem_Free(t->arena);
        PyMem_Free(t);
    } else {
        PyErr_Clear();
    }
}

static void tape_deliver_cap_free(PyObject *caps) {
    TapeCap *t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE_DELIVER);
    if (t) {
        PyMem_Free(t->rec);
        PyMem_Free(t->arena);
        PyMem_Free(t);
    } else {
        PyErr_Clear();
    }
}

typedef struct {
    yyjson_doc *doc;
} YyCap;

static void yy_cap_free(PyObject *caps) {
    YyCap *y = (YyCap *)PyCapsule_GetPointer(caps, CAP_YYDOC);
    if (y) {
        yyjson_doc_free(y->doc);
        PyMem_Free(y);
    } else {
        PyErr_Clear();
    }
}

static PyObject *make_yy_doc(PyObject *arg, yyjson_doc **out) {
    Py_ssize_t n;
    yyjson_read_err err;
    yyjson_doc *doc;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    memset(&err, 0, sizeof err);
    doc = yyjson_read_opts(PyBytes_AS_STRING(arg), (size_t)n,
                           YYJSON_READ_NOFLAG, NULL, &err);
    if (!doc) {
        PyErr_Format(DecodeError, "yyjson: %s at byte %zu",
                     err.msg ? err.msg : "parse error", (size_t)err.pos);
        return NULL;
    }
    *out = doc;
    return Py_None;
}

/* -------------------------------------------------------------- entries -- */

static PyObject *py_loads_ours(PyObject *self, PyObject *arg) {
    Py_ssize_t n;
    const uint8_t *doc;
    uint64_t *rec, count;
    TapeCursor c;
    PyObject *v;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    doc = (const uint8_t *)PyBytes_AS_STRING(arg);
    if (tape_records(doc, (size_t)n, &rec, &count, NULL, NULL, 0) < 0)
        return NULL;
    c.doc = doc;
    c.n = (uint64_t)n;
    c.rec = rec;
    c.count = count;
    c.ip = 0;
    c.arena = NULL;
    c.arena_used = 0;
    v = tape_value(&c, 0);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError, "tape has records past the root");
    }
    PyMem_Free(rec);
    return v;
}

static PyObject *py_parse_ours(PyObject *self, PyObject *arg) {
    Py_ssize_t n;
    uint64_t *rec, count;
    TapeCap *t;
    PyObject *caps;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    if (tape_records((const uint8_t *)PyBytes_AS_STRING(arg), (size_t)n, &rec,
                     &count, NULL, NULL, 0) < 0)
        return NULL;
    t = (TapeCap *)PyMem_Malloc(sizeof *t);
    if (!t) {
        PyMem_Free(rec);
        return PyErr_NoMemory();
    }
    t->rec = rec;
    t->count = count;
    t->arena = NULL;
    t->arena_used = 0;
    caps = PyCapsule_New(t, CAP_TAPE, tape_cap_free);
    if (!caps) {
        PyMem_Free(rec);
        PyMem_Free(t);
        return NULL;
    }
    return caps;
}

static PyObject *py_build_ours(PyObject *self, PyObject *args) {
    PyObject *data, *caps;
    TapeCap *t;
    TapeCursor c;
    PyObject *v;
    (void)self;

    if (!PyArg_ParseTuple(args, "OO:build_ours", &data, &caps)) return NULL;
    if (!PyBytes_Check(data)) {
        PyErr_SetString(PyExc_TypeError, "build_ours() takes bytes as data");
        return NULL;
    }
    t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE);
    if (!t) return NULL;
    c.doc = (const uint8_t *)PyBytes_AS_STRING(data);
    c.n = (uint64_t)PyBytes_GET_SIZE(data);
    c.rec = t->rec;
    c.count = t->count;
    c.ip = 0;
    c.arena = NULL;
    c.arena_used = 0;
    v = tape_value(&c, 0);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError, "tape has records past the root");
    }
    return v;
}

/* The delivery arm: the same builder surface over the delivery-shaped
   records, so parse, build and full are measurable as separate terms. */
static PyObject *py_loads_deliver(PyObject *self, PyObject *arg) {
    Py_ssize_t n;
    const uint8_t *doc;
    uint64_t *rec, count, arena_used = 0;
    uint8_t *arena = NULL;
    TapeCursor c;
    PyObject *v;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    doc = (const uint8_t *)PyBytes_AS_STRING(arg);
    if (tape_records(doc, (size_t)n, &rec, &count, &arena, &arena_used, 1) < 0)
        return NULL;
    c.doc = doc;
    c.n = (uint64_t)n;
    c.rec = rec;
    c.count = count;
    c.ip = 0;
    c.arena = arena;
    c.arena_used = arena_used;
    v = deliver_build(&c);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError,
                        "delivery tape has records past the root");
    }
    PyMem_Free(rec);
    PyMem_Free(arena);
    return v;
}

static PyObject *py_parse_deliver(PyObject *self, PyObject *arg) {
    Py_ssize_t n;
    uint64_t *rec, count, arena_used = 0;
    uint8_t *arena = NULL;
    TapeCap *t;
    PyObject *caps;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    if (tape_records((const uint8_t *)PyBytes_AS_STRING(arg), (size_t)n, &rec,
                     &count, &arena, &arena_used, 1) < 0)
        return NULL;
    t = (TapeCap *)PyMem_Malloc(sizeof *t);
    if (!t) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        return PyErr_NoMemory();
    }
    t->rec = rec;
    t->count = count;
    t->arena = arena;
    t->arena_used = arena_used;
    caps = PyCapsule_New(t, CAP_TAPE_DELIVER, tape_deliver_cap_free);
    if (!caps) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        PyMem_Free(t);
        return NULL;
    }
    return caps;
}

static PyObject *py_build_deliver(PyObject *self, PyObject *args) {
    PyObject *data, *caps;
    TapeCap *t;
    TapeCursor c;
    PyObject *v;
    (void)self;

    if (!PyArg_ParseTuple(args, "OO:build_deliver", &data, &caps)) return NULL;
    if (!PyBytes_Check(data)) {
        PyErr_SetString(PyExc_TypeError,
                        "build_deliver() takes bytes as data");
        return NULL;
    }
    t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE_DELIVER);
    if (!t) return NULL;
    c.doc = (const uint8_t *)PyBytes_AS_STRING(data);
    c.n = (uint64_t)PyBytes_GET_SIZE(data);
    c.rec = t->rec;
    c.count = t->count;
    c.ip = 0;
    c.arena = t->arena;
    c.arena_used = t->arena_used;
    v = deliver_build(&c);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError,
                        "delivery tape has records past the root");
    }
    return v;
}

/* Choose the delivery builder: 0 is the pre-sized builder, 1 the original
   append shape.  Both live in this binary, so a paired run prices the change
   with the same module, process and yyjson arm. */
static PyObject *py_set_deliver_builder(PyObject *self, PyObject *arg) {
    int legacy = PyObject_IsTrue(arg);
    (void)self;
    if (legacy < 0) return NULL;
    pd_deliver_legacy = legacy;
    Py_RETURN_NONE;
}

#ifdef PDJSON_STATS
/* The original append builder as its own entry, whatever the selector. */
static PyObject *py_build_deliver_legacy(PyObject *self, PyObject *args) {
    PyObject *data, *caps;
    TapeCap *t;
    TapeCursor c;
    PyObject *v;
    (void)self;

    if (!PyArg_ParseTuple(args, "OO:build_deliver_legacy", &data, &caps))
        return NULL;
    if (!PyBytes_Check(data)) {
        PyErr_SetString(PyExc_TypeError,
                        "build_deliver_legacy() takes bytes as data");
        return NULL;
    }
    t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE_DELIVER);
    if (!t) return NULL;
    c.doc = (const uint8_t *)PyBytes_AS_STRING(data);
    c.n = (uint64_t)PyBytes_GET_SIZE(data);
    c.rec = t->rec;
    c.count = t->count;
    c.ip = 0;
    c.arena = t->arena;
    c.arena_used = t->arena_used;
    v = deliver_value(&c, 0);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError,
                        "delivery tape has records past the root");
    }
    return v;
}
#endif

#ifdef PDJSON_DUMP_DELIVER
/* A capture hook that exists only in a diagnostic build: no normal object of
   this module defines or exports it.  It prints the delivery entry's own record
   words, the arena bytes it wrote, and a canonical rendering of the object
   `deliver_value_fast` built from them.  The rendering is ASCII and
   unambiguous -- an int is its decimal digits, a float its IEEE bit pattern, a
   str its code points, a dict its members in insertion order -- so the Lean
   model's fixture can be pinned against the producer and the builder rather
   than against the model's own output. */

typedef struct {
    char *p;
    size_t n, cap;
    int failed;
} PdDumpBuf;

static void pd_dump_put(PdDumpBuf *b, const char *s, size_t n) {
    if (b->failed) return;
    if (b->n + n > b->cap) {
        size_t cap = b->cap ? b->cap : 256;
        char *np;
        while (cap < b->n + n) cap *= 2;
        np = (char *)PyMem_Realloc(b->p, cap);
        if (!np) {
            b->failed = 1;
            return;
        }
        b->p = np;
        b->cap = cap;
    }
    memcpy(b->p + b->n, s, n);
    b->n += n;
}

static void pd_dump_lit(PdDumpBuf *b, const char *s) {
    pd_dump_put(b, s, strlen(s));
}

static void pd_dump_hex(PdDumpBuf *b, uint64_t v) {
    char s[17];
    int i;
    for (i = 15; i >= 0; i--) {
        s[i] = "0123456789abcdef"[v & 0xFu];
        v >>= 4;
    }
    s[16] = '\0';
    pd_dump_put(b, s, 16);
}

static void pd_dump_num(PdDumpBuf *b, uint64_t v) {
    char s[24];
    int n = snprintf(s, sizeof s, "%llu", (unsigned long long)v);
    if (n > 0) pd_dump_put(b, s, (size_t)n);
}

static int pd_dump_cps(PdDumpBuf *b, PyObject *s) {
    Py_ssize_t i, len = PyUnicode_GET_LENGTH(s);
    Py_UCS4 *cps = PyUnicode_AsUCS4Copy(s);
    if (!cps) return -1;
    for (i = 0; i < len; i++) {
        if (i) pd_dump_lit(b, ",");
        pd_dump_num(b, (uint64_t)cps[i]);
    }
    PyMem_Free(cps);
    return b->failed ? -1 : 0;
}

static int pd_dump_value(PdDumpBuf *b, PyObject *v) {
    if (v == Py_None) {
        pd_dump_lit(b, "n");
        return 0;
    }
    if (v == Py_True) {
        pd_dump_lit(b, "t");
        return 0;
    }
    if (v == Py_False) {
        pd_dump_lit(b, "f");
        return 0;
    }
    if (PyLong_Check(v)) {
        PyObject *s = PyObject_Str(v);
        const char *t;
        if (!s) return -1;
        t = PyUnicode_AsUTF8(s);
        if (!t) {
            Py_DECREF(s);
            return -1;
        }
        pd_dump_lit(b, "i");
        pd_dump_lit(b, t);
        Py_DECREF(s);
        return b->failed ? -1 : 0;
    }
    if (PyFloat_Check(v)) {
        double x = PyFloat_AS_DOUBLE(v);
        uint64_t bits;
        memcpy(&bits, &x, sizeof bits);
        pd_dump_lit(b, "d");
        pd_dump_hex(b, bits);
        return b->failed ? -1 : 0;
    }
    if (PyUnicode_Check(v)) {
        pd_dump_lit(b, "s");
        return pd_dump_cps(b, v);
    }
    if (PyList_Check(v)) {
        Py_ssize_t i, len = PyList_GET_SIZE(v);
        pd_dump_lit(b, "[");
        for (i = 0; i < len; i++) {
            if (i) pd_dump_lit(b, ",");
            if (pd_dump_value(b, PyList_GET_ITEM(v, i)) < 0) return -1;
        }
        pd_dump_lit(b, "]");
        return b->failed ? -1 : 0;
    }
    if (PyDict_Check(v)) {
        Py_ssize_t pos = 0, i = 0;
        PyObject *k, *val;
        pd_dump_lit(b, "{");
        while (PyDict_Next(v, &pos, &k, &val)) {
            if (i++ != 0) pd_dump_lit(b, ",");
            pd_dump_lit(b, "k");
            if (pd_dump_cps(b, k) < 0) return -1;
            pd_dump_lit(b, ":");
            if (pd_dump_value(b, val) < 0) return -1;
        }
        pd_dump_lit(b, "}");
        return b->failed ? -1 : 0;
    }
    pd_dump_lit(b, "?");
    return 0;
}

static PyObject *py_dump_deliver(PyObject *self, PyObject *arg) {
    Py_ssize_t n;
    uint64_t *rec, count, arena_used = 0, i;
    uint8_t *arena = NULL;
    TapeCursor c;
    PyObject *v, *out;
    PdDumpBuf b = {NULL, 0, 0, 0};
    char head[64];
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_Format(PyExc_TypeError, "argument must be bytes, not %.200s",
                     Py_TYPE(arg)->tp_name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    if (tape_records((const uint8_t *)PyBytes_AS_STRING(arg), (size_t)n, &rec,
                     &count, &arena, &arena_used, 1) < 0)
        return NULL;
    c.doc = (const uint8_t *)PyBytes_AS_STRING(arg);
    c.n = (uint64_t)n;
    c.rec = rec;
    c.count = count;
    c.ip = 0;
    c.arena = arena;
    c.arena_used = arena_used;
    v = deliver_build(&c);
    if (!v) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        return NULL;
    }
    snprintf(head, sizeof head, "ok %llu %llu\n",
             (unsigned long long)count, (unsigned long long)arena_used);
    pd_dump_lit(&b, head);
    for (i = 0; i < count; i++) {
        char line[40];
        snprintf(line, sizeof line, "w %016llx\n",
                 (unsigned long long)rec[i]);
        pd_dump_lit(&b, line);
    }
    pd_dump_lit(&b, "a ");
    for (i = 0; i < arena_used; i++) {
        char hx[3];
        snprintf(hx, sizeof hx, "%02x", arena[i]);
        pd_dump_lit(&b, hx);
    }
    pd_dump_lit(&b, "\n");
    pd_dump_lit(&b, "v ");
    /* A failed render must not leave a truncated "v" line as the capture:
       mark the buffer failed so the function returns NULL, and keep the
       renderer's own exception rather than replacing it with memory's. */
    if (!b.failed && pd_dump_value(&b, v) < 0) b.failed = 1;
    pd_dump_lit(&b, "\n");
    Py_DECREF(v);
    PyMem_Free(rec);
    PyMem_Free(arena);
    if (b.failed) {
        PyMem_Free(b.p);
        if (PyErr_Occurred()) return NULL;
        return PyErr_NoMemory();
    }
    out = PyBytes_FromStringAndSize(b.p ? b.p : "", (Py_ssize_t)b.n);
    PyMem_Free(b.p);
    return out;
}
#endif /* PDJSON_DUMP_DELIVER */

static PyObject *py_loads_yyjson(PyObject *self, PyObject *arg) {
    yyjson_doc *doc;
    PyObject *v;
    (void)self;

    if (!make_yy_doc(arg, &doc)) return NULL;
    v = yy_value(yyjson_doc_get_root(doc));
    yyjson_doc_free(doc);
    return v;
}

static PyObject *py_parse_yyjson(PyObject *self, PyObject *arg) {
    yyjson_doc *doc;
    YyCap *y;
    PyObject *caps;
    (void)self;

    if (!make_yy_doc(arg, &doc)) return NULL;
    y = (YyCap *)PyMem_Malloc(sizeof *y);
    if (!y) {
        yyjson_doc_free(doc);
        return PyErr_NoMemory();
    }
    y->doc = doc;
    caps = PyCapsule_New(y, CAP_YYDOC, yy_cap_free);
    if (!caps) {
        yyjson_doc_free(doc);
        PyMem_Free(y);
        return NULL;
    }
    return caps;
}

static PyObject *py_build_yyjson(PyObject *self, PyObject *arg) {
    YyCap *y;
    yyjson_doc *doc;
    (void)self;

    y = (YyCap *)PyCapsule_GetPointer(arg, CAP_YYDOC);
    if (!y) return NULL;
    doc = y->doc;
    return yy_value(yyjson_doc_get_root(doc));
}

#ifdef PDJSON_STATS
/* ---- construction bracket ---------------------------------------------- */

static PyObject *pd_counts_as_tuple(const PdCounts *c) {
    return Py_BuildValue("(KKKKKKKKK)", c->lists, c->list_items, c->dicts,
                         c->dict_items, c->strings, c->str_bytes, c->ints,
                         c->floats, c->bools);
}

static PyObject *py_arm_counts(PyObject *self, PyObject *arg) {
    const char *which;
    (void)self;
    if (!PyUnicode_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "arm name must be a string");
        return NULL;
    }
    which = PyUnicode_AsUTF8(arg);
    if (!which) return NULL;
    if (strcmp(which, "deliver") == 0)
        return pd_counts_as_tuple(&pd_c_deliver);
    if (strcmp(which, "legacy") == 0) return pd_counts_as_tuple(&pd_c_legacy);
    if (strcmp(which, "yyjson") == 0) return pd_counts_as_tuple(&pd_c_yy);
    PyErr_SetString(PyExc_ValueError, "arm is deliver, legacy or yyjson");
    return NULL;
}

static PyObject *py_counts_reset(PyObject *self, PyObject *ignored) {
    (void)self;
    (void)ignored;
    memset(&pd_c_deliver, 0, sizeof pd_c_deliver);
    memset(&pd_c_legacy, 0, sizeof pd_c_legacy);
    memset(&pd_c_yy, 0, sizeof pd_c_yy);
    Py_RETURN_NONE;
}

/* Isolated cost of each CPython call the builders make, at the shapes this
   harness uses: appending into a growing list, filling a pre-sized list,
   inserting into an empty and a pre-sized dict, building an ASCII and a
   non-ASCII string, and allocating the scalars. */
static double pd_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static void pd_micro_add(PyObject *d, const char *name, double total,
                         double per) {
    PyObject *v = PyFloat_FromDouble(total / per);
    if (!v) return;
    if (PyDict_SetItemString(d, name, v) < 0) PyErr_Clear();
    Py_DECREF(v);
}

static PyObject *py_micro(PyObject *self, PyObject *ignored) {
    PyObject *d = PyDict_New();
    PyObject *keys[8];
    static const char ascii8[] = "abcdefgh";
    static const char ascii32[] = "abcdefghijklmnopqrstuvwxyz012345";
    static const char utf8_32[] = "abcdefghijklmnopqrstuvwxyzab\xe2\x82\xac";
    static const char *key_text[8] = {"key0", "key1", "key2", "key3",
                                      "key4", "key5", "key6", "key7"};
    const int reps = 20000;
    int i, r;
    (void)self;
    (void)ignored;
    if (!d) return NULL;
    for (i = 0; i < 8; i++) {
        keys[i] = PyUnicode_FromString(key_text[i]);
        if (!keys[i]) {
            while (i > 0) Py_DECREF(keys[--i]);
            Py_DECREF(d);
            return NULL;
        }
    }

    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *l = PyList_New(0);
            if (!l) goto fail;
            for (i = 0; i < 8; i++) PyList_Append(l, Py_None);
            Py_DECREF(l);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "list_append_8", t1 - t0, (double)reps * 8);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *l = PyList_New(8);
            if (!l) goto fail;
            for (i = 0; i < 8; i++) PyList_SET_ITEM(l, i, Py_None);
            Py_DECREF(l);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "list_presized_8", t1 - t0, (double)reps * 8);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = PyDict_New();
            if (!x) goto fail;
            for (i = 0; i < 8; i++) PyDict_SetItem(x, keys[i], Py_None);
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "dict_new_set_8", t1 - t0, (double)reps * 8);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = _PyDict_NewPresized(8);
            if (!x) goto fail;
            for (i = 0; i < 8; i++) PyDict_SetItem(x, keys[i], Py_None);
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "dict_presized_set_8", t1 - t0, (double)reps * 8);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_FromString("abcdefgh");
            if (!u) goto fail;
            (void)PyObject_Hash(u);
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "string_new_hash_8", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_FromStringAndSize(ascii8, 8);
            if (!u) goto fail;
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "unicode_from_ascii_8", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_FromStringAndSize(ascii32, 32);
            if (!u) goto fail;
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "unicode_from_ascii_32", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_FromStringAndSize(utf8_32, 32);
            if (!u) goto fail;
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "unicode_from_utf8_32", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_New(8, 127);
            if (!u) goto fail;
            memcpy(PyUnicode_1BYTE_DATA(u), ascii8, 8);
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "unicode_new_ascii_8", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *u = PyUnicode_New(32, 127);
            if (!u) goto fail;
            memcpy(PyUnicode_1BYTE_DATA(u), ascii32, 32);
            Py_DECREF(u);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "unicode_new_ascii_32", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = PyLong_FromLongLong(123456789);
            if (!x) goto fail;
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "long_from_longlong", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = PyFloat_FromDouble(1.5);
            if (!x) goto fail;
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "float_from_double", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = Py_NewRef(Py_None);
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "none_newref", t1 - t0, (double)reps);
    }
    {
        double t0 = pd_now_ns(), t1;
        for (r = 0; r < reps; r++) {
            PyObject *x = _PyDict_NewPresized(8);
            if (!x) goto fail;
            Py_DECREF(x);
        }
        t1 = pd_now_ns();
        pd_micro_add(d, "dict_presize_only_8", t1 - t0, (double)reps);
    }
    for (i = 0; i < 8; i++) Py_DECREF(keys[i]);
    return d;
fail:
    for (i = 0; i < 8; i++) Py_DECREF(keys[i]);
    Py_DECREF(d);
    return NULL;
}

/* Read and clear the number-path counters: fast/slow for int and float. */
static PyObject *py_number_stats(PyObject *self, PyObject *ignored) {
    PyObject *v = Py_BuildValue("(KKKKK)", pd_stat_fast_int, pd_stat_slow_int,
                                pd_stat_fast_float, pd_stat_slow_float,
                                pd_stat_word);
    (void)self;
    (void)ignored;
    if (v) {
        pd_stat_fast_int = pd_stat_slow_int = 0;
        pd_stat_fast_float = pd_stat_slow_float = 0;
        pd_stat_word = 0;
    }
    return v;
}
#endif

PyDoc_STRVAR(loads_ours_doc,
             "loads_ours(data, /)\n--\n\n"
             "Bytes to an ordinary Python value over the native tape.");
PyDoc_STRVAR(parse_ours_doc,
             "parse_ours(data, /)\n--\n\n"
             "Bytes to a prepared record tape (parse only).");
PyDoc_STRVAR(build_ours_doc,
             "build_ours(data, tape, /)\n--\n\n"
             "Construct the Python value from a prepared record tape.");
PyDoc_STRVAR(loads_deliver_doc,
             "loads_deliver(data, /)\n--\n\n"
             "Bytes to an ordinary Python value over the delivery tape.");
PyDoc_STRVAR(parse_deliver_doc,
             "parse_deliver(data, /)\n--\n\n"
             "Bytes to a prepared delivery record tape (parse only).");
PyDoc_STRVAR(build_deliver_doc,
             "build_deliver(data, tape, /)\n--\n\n"
             "Construct the Python value from a prepared delivery tape.");
PyDoc_STRVAR(loads_yyjson_doc,
             "loads_yyjson(data, /)\n--\n\n"
             "Bytes to an ordinary Python value through yyjson's DOM.");
PyDoc_STRVAR(parse_yyjson_doc,
             "parse_yyjson(data, /)\n--\n\n"
             "Bytes to a prepared yyjson document (parse only).");
PyDoc_STRVAR(build_yyjson_doc,
             "build_yyjson(doc, /)\n--\n\n"
             "Construct the Python value from a prepared yyjson document.");

static PyMethodDef methods[] = {
    {"loads_ours", py_loads_ours, METH_O, loads_ours_doc},
    {"parse_ours", py_parse_ours, METH_O, parse_ours_doc},
    {"build_ours", py_build_ours, METH_VARARGS, build_ours_doc},
    {"loads_deliver", py_loads_deliver, METH_O, loads_deliver_doc},
    {"parse_deliver", py_parse_deliver, METH_O, parse_deliver_doc},
    {"build_deliver", py_build_deliver, METH_VARARGS, build_deliver_doc},
    {"set_deliver_builder", py_set_deliver_builder, METH_O,
     "set_deliver_builder(legacy, /) -> None"},
    {"loads_yyjson", py_loads_yyjson, METH_O, loads_yyjson_doc},
    {"parse_yyjson", py_parse_yyjson, METH_O, parse_yyjson_doc},
    {"build_yyjson", py_build_yyjson, METH_O, build_yyjson_doc},
#ifdef PDJSON_DUMP_DELIVER
    {"dump_deliver", py_dump_deliver, METH_O,
     "dump_deliver(data, /) -> bytes\n--\n\n"
     "The delivery entry's record words, its arena bytes and the canonical "
     "rendering of the built object.  Capture builds only."},
#endif
#ifdef PDJSON_STATS
    {"build_deliver_legacy", py_build_deliver_legacy, METH_VARARGS,
     "build_deliver_legacy(data, tape, /)"},
    {"arm_counts", py_arm_counts, METH_O,
     "arm_counts(arm, /) -> (lists, items, dicts, members, strings, bytes,"
     " ints, floats, bools)"},
    {"counts_reset", py_counts_reset, METH_NOARGS, "counts_reset() -> None"},
    {"micro", py_micro, METH_NOARGS,
     "micro() -> {operation: ns}"},
    {"number_stats", py_number_stats, METH_NOARGS,
     "number_stats() -> (fast_int, slow_int, fast_float, slow_float, word)"},
#endif
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "pdjson",
    "Bytes-to-Python-object delivery harness: certified tape, delivery-shaped "
    "tape, and yyjson.",
    -1,
    methods,
    NULL,
    NULL,
    NULL,
    NULL,
};

PyMODINIT_FUNC PyInit_pdjson(void) {
    PyObject *m = PyModule_Create(&moduledef);
    if (!m) return NULL;
    DecodeError = PyErr_NewExceptionWithDoc(
        "pdjson.DecodeError",
        "A refused document: pos is a byte offset, reason a tag.",
        PyExc_ValueError, NULL);
    if (!DecodeError) {
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(DecodeError);
    if (PyModule_AddObject(m, "DecodeError", DecodeError) < 0) {
        Py_DECREF(DecodeError);
        Py_DECREF(m);
        return NULL;
    }
    if (PyModule_AddStringConstant(m, "NUMBER_RULE",
                                   "'.', 'e' or 'E' -> float; else int") < 0 ||
        PyModule_AddStringConstant(m, "YYJSON_READ_FLAGS", "YYJSON_READ_NOFLAG") <
            0) {
        Py_DECREF(m);
        return NULL;
    }
    return m;
}
