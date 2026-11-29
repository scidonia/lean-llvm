/* presize.c -- diagnostic microbench for the builder's two construction
 * choices: an unsized dict/list grown one member at a time, and the same with
 * the final size known; and the string copy path decode vs raw memcpy.
 * Nothing here ships.
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <stdint.h>
#include <string.h>
#include <x86intrin.h>

static inline uint64_t tick(void) {
    unsigned aux;
    return __rdtscp(&aux);
}

static PyObject *run_dict(Py_ssize_t n, Py_ssize_t reps, PyObject *keys,
                          int presized) {
    uint64_t t0;
    Py_ssize_t r, i;
    t0 = tick();
    for (r = 0; r < reps; r++) {
        PyObject *d = presized ? _PyDict_NewPresized(n) : PyDict_New();
        if (!d) return NULL;
        for (i = 0; i < n; i++) {
            if (PyDict_SetItem(d, PyTuple_GET_ITEM(keys, i), Py_None) < 0) {
                Py_DECREF(d);
                return NULL;
            }
        }
        Py_DECREF(d);
    }
    return PyLong_FromUnsignedLongLong(tick() - t0);
}

static PyObject *py_dict(PyObject *self, PyObject *args) {
    Py_ssize_t n, reps;
    PyObject *keys;
    int presized = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "nnO|p", &n, &reps, &keys, &presized))
        return NULL;
    return run_dict(n, reps, keys, presized);
}

static PyObject *run_list(Py_ssize_t n, Py_ssize_t reps, int presized) {
    uint64_t t0;
    Py_ssize_t r, i;
    t0 = tick();
    for (r = 0; r < reps; r++) {
        PyObject *L = presized ? PyList_New(n) : PyList_New(0);
        if (!L) return NULL;
        for (i = 0; i < n; i++) {
            if (presized) {
                PyList_SET_ITEM(L, i, Py_NewRef(Py_None));
            } else if (PyList_Append(L, Py_None) < 0) {
                Py_DECREF(L);
                return NULL;
            }
        }
        Py_DECREF(L);
    }
    return PyLong_FromUnsignedLongLong(tick() - t0);
}

static PyObject *py_list(PyObject *self, PyObject *args) {
    Py_ssize_t n, reps;
    int presized = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "nn|p", &n, &reps, &presized)) return NULL;
    return run_list(n, reps, presized);
}

/* mode 0: PyUnicode_DecodeUTF8 (validates, then copies)
   mode 1: PyUnicode_New + memcpy (copies only) */
static PyObject *run_str(PyObject *bytes, Py_ssize_t reps, int mode) {
    const char *buf = PyBytes_AS_STRING(bytes);
    Py_ssize_t len = PyBytes_GET_SIZE(bytes);
    uint64_t t0;
    Py_ssize_t r;
    t0 = tick();
    for (r = 0; r < reps; r++) {
        PyObject *v;
        if (mode == 0) {
            v = PyUnicode_DecodeUTF8(buf, len, "strict");
        } else {
            v = PyUnicode_New(len, 127);
            if (v) memcpy(PyUnicode_DATA(v), buf, (size_t)len);
        }
        if (!v) return NULL;
        Py_DECREF(v);
    }
    return PyLong_FromUnsignedLongLong(tick() - t0);
}

static PyObject *py_str(PyObject *self, PyObject *args) {
    PyObject *bytes;
    Py_ssize_t reps;
    int mode = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "On|i", &bytes, &reps, &mode)) return NULL;
    if (!PyBytes_Check(bytes)) {
        PyErr_SetString(PyExc_TypeError, "bytes required");
        return NULL;
    }
    return run_str(bytes, reps, mode);
}

/* Marginal cost of one indirect call through a function pointer, the sink's
   dispatch floor: n calls per repetition, nothing else in the loop. */
typedef int (*call_fn)(void *);

static int __attribute__((noinline)) call_target(void *ctx) {
    (void)ctx;
    return 0;
}

static PyObject *py_calls(PyObject *self, PyObject *args) {
    Py_ssize_t n, reps, r, i;
    call_fn volatile fn = call_target;
    uint64_t t0, dt;
    int acc = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "nn", &n, &reps)) return NULL;
    t0 = tick();
    for (r = 0; r < reps; r++)
        for (i = 0; i < n; i++) acc += fn(NULL);
    dt = tick() - t0;
    if (acc == 42) PySys_WriteStderr("unreachable\n");
    return PyLong_FromUnsignedLongLong(dt);
}

static PyObject *py_overhead(PyObject *self, PyObject *args) {
    const int N = 200000;
    uint64_t s = 0;
    int i;
    (void)self;
    (void)args;
    for (i = 0; i < N; i++) {
        uint64_t a = tick();
        s += tick() - a;
    }
    return PyLong_FromUnsignedLongLong(s / (uint64_t)N);
}

static PyObject *py_tsc(PyObject *self, PyObject *args) {
    (void)self;
    (void)args;
    return PyLong_FromUnsignedLongLong(tick());
}

static PyMethodDef methods[] = {
    {"dict", py_dict, METH_VARARGS, "dict(n, reps, keys, presized=False)"},
    {"list", py_list, METH_VARARGS, "list(n, reps, presized=False)"},
    {"str", py_str, METH_VARARGS, "str(bytes, reps, mode=0)"},
    {"calls", py_calls, METH_VARARGS, "calls(n, reps)"},
    {"overhead", py_overhead, METH_NOARGS, "pair cost in ticks"},
    {"tsc", py_tsc, METH_NOARGS, "raw rdtscp value"},
    {NULL, NULL, 0, NULL},
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT, "presizeprobe", "diagnostic presize microbench", -1,
    methods, NULL, NULL, NULL, NULL,
};

PyMODINIT_FUNC PyInit_presizeprobe(void) { return PyModule_Create(&moduledef); }
