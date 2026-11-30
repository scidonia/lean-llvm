/* pdjson.c -- bytes to ordinary Python objects, two arms in one CPython
   extension.

   The question this module exists to answer is delivery: at equal input, how
   long does it take to hand back the same ordinary Python value an incumbent
   hands back, and how much of that is the parse and how much the object
   construction?

   Both arms are the same binding technology -- the CPython C API, one shared
   object, one GIL -- and both construct with the same helpers:

       new_unicode()   PyUnicode_FromStringAndSize
       new_list()      PyList_New(0), then list_add() == PyList_Append
       new_dict()      PyDict_New,      then dict_add() == PyDict_SetItem
       scalars         PyLong_FromLongLong / PyLong_FromUnsignedLongLong /
                       PyFloat_FromDouble / Py_NewRef(None, True, False)

   Ours (``loads_ours``): `leanllvm_json_tape_flat` validates the document to
   one 64-bit record per token; a recursive descent over the records builds
   dict/list/int/float/str/None.  Strings arrive as source spans, so the build
   decodes JSON escapes there (the producer validates them but does not keep
   the decoded body).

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

#include "yyjson.h"
#include "tape_flat.h"

#define TAPE_MAX_INPUT  1048576ULL
#define TAPE_MAX_DEPTH  128ULL
#define TAPE_MAX_TOKENS 1048576ULL

#define REC_KIND(w)  ((unsigned)((w) & 0xFULL))
#define REC_START(w) ((uint64_t)(((w) >> 4) & 0x3FFFFFFFULL))
#define REC_STOP(w)  ((uint64_t)(((w) >> 34) & 0x3FFFFFFFULL))

static PyObject *DecodeError;

#define CAP_TAPE "pdjson.tape"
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

/* Decode a string record's body.  `start` is the opening quote's source
   offset, `stop` one past the closing quote. */
static PyObject *tape_string(const uint8_t *doc, uint64_t start, uint64_t stop,
                             uint64_t n) {
    const uint8_t *body;
    size_t blen;
    uint8_t stack[512];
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
        return new_unicode(body, (Py_ssize_t)blen);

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

static int is_float_lexeme(const uint8_t *p, size_t n) {
    size_t i;
    for (i = 0; i < n; i++)
        if (p[i] == '.' || p[i] == 'e' || p[i] == 'E') return 1;
    return 0;
}

/* An integral lexeme.  The common case is a uint64 that fits; the overflow
   path copies the lexeme and lets Python parse arbitrary precision. */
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
        v = PyLong_FromString(buf, NULL, 10);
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
        v = raise_at("float_overflow", "number overflows binary64", pos);
    } else {
        v = PyFloat_FromDouble(d);
    }
    if (buf != stack) PyMem_Free(buf);
    return v;
}

static PyObject *tape_number(const uint8_t *doc, uint64_t start, uint64_t stop,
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

/* ------------------------------------------------------------- tape build - */

typedef struct {
    const uint8_t *doc;
    uint64_t n;
    const uint64_t *rec;
    uint64_t count;
    uint64_t ip;
} TapeCursor;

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

/* ----------------------------------------------------------- yyjson build - */

static PyObject *yy_value(const yyjson_val *v) {
    if (yyjson_is_null(v)) Py_RETURN_NONE;
    if (yyjson_is_true(v)) Py_RETURN_TRUE;
    if (yyjson_is_false(v)) Py_RETURN_FALSE;
    if (yyjson_is_str(v))
        return new_unicode((const uint8_t *)yyjson_get_str(v),
                           (Py_ssize_t)yyjson_get_len(v));
    if (yyjson_is_uint(v))
        return PyLong_FromUnsignedLongLong(yyjson_get_uint(v));
    if (yyjson_is_sint(v))
        return PyLong_FromLongLong(yyjson_get_sint(v));
    if (yyjson_is_real(v))
        return PyFloat_FromDouble(yyjson_get_real(v));
    if (yyjson_is_arr(v)) {
        PyObject *list = new_list();
        yyjson_arr_iter iter;
        yyjson_val *item;
        if (!list) return NULL;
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
                        uint64_t *count) {
    tape_outcome o;
    uint64_t *rec;

    if ((uint64_t)n > TAPE_INPUT_BOUND) {
        PyErr_SetString(DecodeError, "document exceeds the tape's input bound");
        return -1;
    }
    rec = (uint64_t *)PyMem_Malloc((n ? n : 1) * sizeof(uint64_t));
    if (!rec) {
        PyErr_NoMemory();
        return -1;
    }
    leanllvm_json_tape_flat(doc, (uint64_t)n, TAPE_MAX_INPUT, TAPE_MAX_DEPTH,
                            TAPE_MAX_TOKENS, rec, (uint64_t)n, &o);
    if (o.status != TAPE_STATUS_OK) {
        PyMem_Free(rec);
        raise_tape(&o);
        return -1;
    }
    *out = rec;
    *count = o.count;
    return 0;
}

typedef struct {
    uint64_t *rec;
    uint64_t count;
} TapeCap;

static void tape_cap_free(PyObject *caps) {
    TapeCap *t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE);
    if (t) {
        PyMem_Free(t->rec);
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
    if (tape_records(doc, (size_t)n, &rec, &count) < 0) return NULL;
    c.doc = doc;
    c.n = (uint64_t)n;
    c.rec = rec;
    c.count = count;
    c.ip = 0;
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
                     &count) < 0)
        return NULL;
    t = (TapeCap *)PyMem_Malloc(sizeof *t);
    if (!t) {
        PyMem_Free(rec);
        return PyErr_NoMemory();
    }
    t->rec = rec;
    t->count = count;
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
    v = tape_value(&c, 0);
    if (v && c.ip != c.count) {
        Py_DECREF(v);
        v = NULL;
        PyErr_SetString(PyExc_SystemError, "tape has records past the root");
    }
    return v;
}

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

PyDoc_STRVAR(loads_ours_doc,
             "loads_ours(data, /)\n--\n\n"
             "Bytes to an ordinary Python value over the native tape.");
PyDoc_STRVAR(parse_ours_doc,
             "parse_ours(data, /)\n--\n\n"
             "Bytes to a prepared record tape (parse only).");
PyDoc_STRVAR(build_ours_doc,
             "build_ours(data, tape, /)\n--\n\n"
             "Construct the Python value from a prepared record tape.");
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
    {"loads_yyjson", py_loads_yyjson, METH_O, loads_yyjson_doc},
    {"parse_yyjson", py_parse_yyjson, METH_O, parse_yyjson_doc},
    {"build_yyjson", py_build_yyjson, METH_O, build_yyjson_doc},
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "pdjson",
    "Two-arm bytes-to-Python-object delivery harness: native tape and yyjson.",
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
