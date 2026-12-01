/* ablate_pdjson.c -- parse-only diagnostic arms for the term decomposition.

   One extension holds every ablation of the delivery producer's parse and of
   yyjson's parse, so the terms are timed against references in the same
   object with the same builder-free entry shape.  A variant is selected by
   name; the timed call does what `pdjson.parse_deliver` / `parse_yyjson` does
   (allocate the staging, call the parser, wrap the result) and the free
   happens when the capsule is released, outside the clock.
*/
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "tape_native.h"
#include "yyjson.h"

#define TAPE_MAX_INPUT  1048576ULL
#define TAPE_MAX_DEPTH  128ULL
#define TAPE_MAX_TOKENS 1048576ULL

typedef uint64_t (*entry_fn)(const uint8_t *, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t, uint8_t *,
                             uint64_t, uint64_t *, tape_outcome *);

#define DECL_ENTRY(n)                                                         \
    uint64_t n(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,       \
               uint64_t *, uint64_t, uint8_t *, uint64_t, uint64_t *,         \
               tape_outcome *)

DECL_ENTRY(leanllvm_json_tape_deliver_diag_full);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_stage1);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_s1_noutf8);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_s1_noesc);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_s1_noentry);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_s1_masks);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_noutf8);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_nostore);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_nodecode);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_noconv);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_skel);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_noscan);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_nobody);
DECL_ENTRY(leanllvm_json_tape_deliver_diag_inlbody);

typedef struct {
    const char *name;
    entry_fn fn;
} entry_def;

static const entry_def entries[] = {
    {"full", leanllvm_json_tape_deliver_diag_full},
    {"stage1", leanllvm_json_tape_deliver_diag_stage1},
    {"s1_noutf8", leanllvm_json_tape_deliver_diag_s1_noutf8},
    {"s1_noesc", leanllvm_json_tape_deliver_diag_s1_noesc},
    {"s1_noentry", leanllvm_json_tape_deliver_diag_s1_noentry},
    {"s1_masks", leanllvm_json_tape_deliver_diag_s1_masks},
    {"noutf8", leanllvm_json_tape_deliver_diag_noutf8},
    {"nostore", leanllvm_json_tape_deliver_diag_nostore},
    {"nodecode", leanllvm_json_tape_deliver_diag_nodecode},
    {"noconv", leanllvm_json_tape_deliver_diag_noconv},
    {"skel", leanllvm_json_tape_deliver_diag_skel},
    {"noscan", leanllvm_json_tape_deliver_diag_noscan},
    {"nobody", leanllvm_json_tape_deliver_diag_nobody},
    {"inlbody", leanllvm_json_tape_deliver_diag_inlbody},
};

typedef yyjson_doc *(*yy_parse_fn)(const char *, size_t);
typedef void (*yy_free_fn)(yyjson_doc *);

#define DECL_YY(n)                                                            \
    yyjson_doc *yy_diag_##n##_parse(const char *, size_t);                    \
    void yy_diag_##n##_free(yyjson_doc *)

DECL_YY(full);
DECL_YY(nostore);
DECL_YY(nodecode);
DECL_YY(noconv);
DECL_YY(skel);

/* The unmodified pinned source, compiled into this module with the same
   flags as the diagnostic copies: the yyjson reference for every term. */
static yyjson_doc *yy_base_parse(const char *dat, size_t len) {
    yyjson_read_err err;
    return yyjson_read_opts((char *)(void *)dat, len, YYJSON_READ_NOFLAG,
                            NULL, &err);
}

static void yy_base_free(yyjson_doc *doc) { yyjson_doc_free(doc); }

void yy_diag_setup(const char *, size_t);

typedef struct {
    const char *name;
    yy_parse_fn parse;
    yy_free_fn free;
} yy_def;

static const yy_def yys[] = {
    {"base", yy_base_parse, yy_base_free},
    {"full", yy_diag_full_parse, yy_diag_full_free},
    {"nostore", yy_diag_nostore_parse, yy_diag_nostore_free},
    {"nodecode", yy_diag_nodecode_parse, yy_diag_nodecode_free},
    {"noconv", yy_diag_noconv_parse, yy_diag_noconv_free},
    {"skel", yy_diag_skel_parse, yy_diag_skel_free},
};

#define CAP_TAPE "pdjson_ablate.tape"
#define CAP_YY   "pdjson_ablate.yy"

typedef struct {
    uint64_t *rec;
    uint64_t count;
    uint8_t *arena;
    uint64_t arena_used;
} TapeCap;

typedef struct {
    yyjson_doc *doc;
    yy_free_fn free;
} YyCap;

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

static void yy_cap_free(PyObject *caps) {
    YyCap *y = (YyCap *)PyCapsule_GetPointer(caps, CAP_YY);
    if (y) {
        if (y->doc) y->free(y->doc);
        PyMem_Free(y);
    } else {
        PyErr_Clear();
    }
}

static PyObject *py_parse_ours(PyObject *self, PyObject *args) {
    PyObject *arg, *caps;
    const char *name;
    Py_ssize_t n;
    const uint8_t *doc;
    uint64_t *rec, arena_used = 0;
    uint8_t *arena;
    TapeCap *t;
    uint64_t status;
    tape_outcome outcome;
    const entry_def *e = NULL;
    size_t i;
    (void)self;

    if (!PyArg_ParseTuple(args, "Os:parse_ours", &arg, &name)) return NULL;
    if (!PyBytes_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "argument must be bytes");
        return NULL;
    }
    for (i = 0; i < sizeof entries / sizeof entries[0]; i++)
        if (strcmp(entries[i].name, name) == 0) e = &entries[i];
    if (!e) {
        PyErr_Format(PyExc_KeyError, "no entry %s", name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    doc = (const uint8_t *)PyBytes_AS_STRING(arg);
    rec = (uint64_t *)PyMem_Malloc((n ? 2 * (uint64_t)n : 1) *
                                   sizeof(uint64_t));
    if (!rec) return PyErr_NoMemory();
    arena = (uint8_t *)PyMem_Malloc((size_t)n + 64);
    if (!arena) {
        PyMem_Free(rec);
        return PyErr_NoMemory();
    }
    memset(&outcome, 0, sizeof outcome);
    status = e->fn(doc, (uint64_t)n, TAPE_MAX_INPUT, TAPE_MAX_DEPTH,
                   TAPE_MAX_TOKENS, rec, 2 * (uint64_t)n, arena,
                   (uint64_t)n + 64, &arena_used, &outcome);
    if (status != 0) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        PyErr_Format(PyExc_ValueError, "%s refused document (status %llu)",
                     name, (unsigned long long)status);
        return NULL;
    }
    t = (TapeCap *)PyMem_Malloc(sizeof *t);
    if (!t) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        return PyErr_NoMemory();
    }
    t->rec = rec;
    t->count = outcome.count;
    t->arena = arena;
    t->arena_used = arena_used;
    caps = PyCapsule_New(t, CAP_TAPE, tape_cap_free);
    if (!caps) {
        PyMem_Free(rec);
        PyMem_Free(arena);
        PyMem_Free(t);
        return NULL;
    }
    return caps;
}

static PyObject *py_parse_yy(PyObject *self, PyObject *args) {
    PyObject *arg, *caps;
    const char *name;
    Py_ssize_t n;
    YyCap *y;
    yyjson_doc *doc;
    const yy_def *d = NULL;
    size_t i;
    (void)self;

    if (!PyArg_ParseTuple(args, "Os:parse_yy", &arg, &name)) return NULL;
    if (!PyBytes_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "argument must be bytes");
        return NULL;
    }
    for (i = 0; i < sizeof yys / sizeof yys[0]; i++)
        if (strcmp(yys[i].name, name) == 0) d = &yys[i];
    if (!d) {
        PyErr_Format(PyExc_KeyError, "no yy variant %s", name);
        return NULL;
    }
    n = PyBytes_GET_SIZE(arg);
    doc = d->parse((const char *)PyBytes_AS_STRING(arg), (size_t)n);
    if (!doc) {
        PyErr_SetString(PyExc_ValueError, "yyjson diag parse refused");
        return NULL;
    }
    y = (YyCap *)PyMem_Malloc(sizeof *y);
    if (!y) {
        d->free(doc);
        return PyErr_NoMemory();
    }
    y->doc = doc;
    y->free = d->free;
    caps = PyCapsule_New(y, CAP_YY, yy_cap_free);
    if (!caps) {
        d->free(doc);
        PyMem_Free(y);
        return NULL;
    }
    return caps;
}

/* The delivery producer's own setup: pdjson's two allocations, the producer's
   one block, the padded window copy and the padding writes, then free. */
static PyObject *py_tape_count(PyObject *self, PyObject *arg) {
    TapeCap *t = (TapeCap *)PyCapsule_GetPointer(arg, CAP_TAPE);
    (void)self;
    if (!t) return NULL;
    return PyLong_FromUnsignedLongLong((unsigned long long)t->count);
}

/* The record words and the arena bytes, for an exact comparison between two
   arms: a timing arm whose records are the product's byte for byte can be
   read as a change to the work, not to the tape. */
static PyObject *py_tape_bytes(PyObject *self, PyObject *args) {
    PyObject *caps;
    TapeCap *t;
    (void)self;
    if (!PyArg_ParseTuple(args, "O:tape_bytes", &caps)) return NULL;
    t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE);
    if (!t) return NULL;
    return PyBytes_FromStringAndSize((const char *)t->rec,
                                     (Py_ssize_t)(t->count * 8));
}

static PyObject *py_arena_bytes(PyObject *self, PyObject *args) {
    PyObject *caps;
    TapeCap *t;
    (void)self;
    if (!PyArg_ParseTuple(args, "O:arena_bytes", &caps)) return NULL;
    t = (TapeCap *)PyCapsule_GetPointer(caps, CAP_TAPE);
    if (!t) return NULL;
    return PyBytes_FromStringAndSize((const char *)t->arena,
                                     (Py_ssize_t)t->arena_used);
}

static PyObject *py_setup_ours(PyObject *self, PyObject *arg) {
    Py_ssize_t nn;
    uint64_t n, nblk, ep_words, xp_words, ent_words, window_bytes, bytes;
    uint64_t *rec;
    unsigned char *mem, *arena, *window;
    uintptr_t at;
    (void)self;

    if (!PyBytes_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "argument must be bytes");
        return NULL;
    }
    nn = PyBytes_GET_SIZE(arg);
    n = (uint64_t)nn;
    rec = (uint64_t *)PyMem_Malloc((n ? 2 * n : 1) * sizeof(uint64_t));
    arena = (uint8_t *)PyMem_Malloc((size_t)n + 64);
    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
    ent_words = nblk + 8;
    window_bytes = 3 + n + 128;
    bytes = (ep_words + xp_words) * 4 + ent_words * 8 + window_bytes + 32;
    mem = (unsigned char *)malloc((size_t)bytes);
    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    at += (uintptr_t)ent_words * sizeof(uint64_t);
    at = (at + 15) & ~(uintptr_t)15;
    at += (uintptr_t)ep_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    window = (unsigned char *)at;
    memset(window, 0, 3);
    memset(window + 3 + n, 0, 128);
    memcpy(window + 3, PyBytes_AS_STRING(arg), (size_t)n);
    free(mem);
    PyMem_Free(rec);
    PyMem_Free(arena);
    Py_RETURN_NONE;
}

static PyObject *py_setup_yy(PyObject *self, PyObject *arg) {
    (void)self;
    if (!PyBytes_Check(arg)) {
        PyErr_SetString(PyExc_TypeError, "argument must be bytes");
        return NULL;
    }
    yy_diag_setup(PyBytes_AS_STRING(arg), (size_t)PyBytes_GET_SIZE(arg));
    Py_RETURN_NONE;
}

static PyMethodDef methods[] = {
    {"parse_ours", py_parse_ours, METH_VARARGS,
     "parse_ours(data, variant) -> tape capsule"},
    {"parse_yy", py_parse_yy, METH_VARARGS,
     "parse_yy(data, variant) -> yyjson doc capsule"},
    {"tape_count", py_tape_count, METH_O,
     "tape_count(capsule) -> record count"},
    {"tape_bytes", py_tape_bytes, METH_VARARGS,
     "tape_bytes(capsule) -> the record words"},
    {"arena_bytes", py_arena_bytes, METH_VARARGS,
     "arena_bytes(capsule) -> the decoded-body arena"},
    {"setup_ours", py_setup_ours, METH_O,
     "setup_ours(data) -> None (producer allocation and window copy)"},
    {"setup_yy", py_setup_yy, METH_O,
     "setup_yy(data) -> None (yyjson input copy and pool allocation)"},
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    "pdjson_ablate",
    "Parse-only ablation arms for the delivery-producer decomposition.",
    -1,
    methods,
    NULL,
    NULL,
    NULL,
    NULL,
};

PyMODINIT_FUNC PyInit_pdjson_ablate(void) {
    return PyModule_Create(&moduledef);
}
