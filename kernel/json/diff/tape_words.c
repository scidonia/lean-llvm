/* tape_words.c -- the C side of the differential: packed records and outcomes.

   Usage:
     tape_words [--golden FILE] [--delegation FILE] MANIFEST...

   Each manifest is tab separated

     name<TAB>bytes<TAB>sha256<TAB>class<TAB>expect<TAB>reason

   and `name` is the document's path relative to the manifest's directory.

   ## Rows (tab separated, every row a `TYPE<TAB>key=value...` line)

     OUT    doc=<d> arm=<a> status=<u> reason=<u> found=<u> lit=<u>
            offset=<u> count=<u>
     REC    doc=<d> arm=<a> i=<i> kind=<u> start=<u> stop=<u>
            (documents of at most RECORD_ROW_LIMIT bytes)
     DIGEST doc=<d> arm=<a> count=<n> fnv=<hex>
            (documents above RECORD_ROW_LIMIT bytes: FNV-1a 64 over each
            record triple's three little-endian 32-bit fields, in order)
     RECORD doc=<d> golden=<observation>
            (echoes the public observation of a `record`-class document: `ok`,
            `invalid`, `inputTooLong`, `depthExceeded`, `outOfCapacity`, or
            `error`; its verdict is not compared, as the emitter returns
            before the accept/refuse expectation check)
     DIAG   doc=<d> ...              a tolerated refusal-word difference
     DELEG  doc=<d> cap=<c> maxTokens=<m> equal=<0|1>

   The frozen and generated manifests use the same row schema; a later driver
   that emits `arm=zig-<arm>` is compared against the same rows.

   ## Comparisons

   * flat vs committed: status equal; on acceptance the count and every
     ordered (kind,start,stop) triple equal.  On refusal a difference in
     reason, found, lit or offset is printed as DIAG and never fails.
   * zig vs flat (weak symbol present): exact equality of status, reason,
     found, lit, offset, count and every ordered record.
   * flat vs golden (`--golden`): status == 0 exactly when the public entry is
     `ok`; on acceptance the count and every record (or the digest, above the
     row limit) equal; on refusal the producer's status class equals the public
     error class (1 invalid, 2 inputTooLong, 3 depthExceeded, 4 outOfCapacity).
   * golden vs manifest expectation: `accept` requires `ok`; `refuse` requires
     an error and, when `reason` names a Reject constructor or a limit outcome,
     that constructor/class; `record` is unchecked.
   * delegation: the flat entry's outcome equals the committed entry's exactly,
     including records.

   RECORD_ROW_LIMIT is 4096 bytes: above it the full ordered record sequence is
   still compared in processes, and the row that leaves the process is the
   digest above.

   Exit: 0 every comparison holds; 1 a comparison failed (the line names the
   document, arm/index and field); 2 setup (manifest, document, golden);
   3 build/link is the caller's exit, not this driver's. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <sys/types.h>
#include <stdlib.h>
#include <string.h>

#include "tape_flat.h"
#include "tape_native.h"

extern uint64_t leanllvm_json_tape_flat_zig(const uint8_t *, uint64_t,
                                            uint64_t, uint64_t, uint64_t,
                                            uint64_t *, uint64_t,
                                            tape_outcome *)
    __attribute__((weak));

#define LIM_MAX_INPUT 1048576u
#define LIM_MAX_DEPTH 128u
#define LIM_MAX_TOKENS 1048576u
#define RECORD_ROW_LIMIT 4096u

static int failures = 0;

static void fail(const char *doc, const char *what, const char *detail) {
    printf("MISMATCH\tdoc=%s\tfield=%s\tdetail=%s\n", doc, what, detail);
    fprintf(stderr, "MISMATCH: %s: %s: %s\n", doc, what, detail);
    failures++;
}

static void die_setup(const char *what, const char *detail) {
    fprintf(stderr, "SETUP: %s%s%s\n", what, detail ? ": " : "",
            detail ? detail : "");
    exit(2);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die_setup("out of memory", NULL);
    return p;
}

static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)xmalloc(n);
    memcpy(p, s, n);
    return p;
}

static uint8_t *load_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *data;
    if (!f) die_setup("cannot open document", path);
    if (fseek(f, 0, SEEK_END) != 0) die_setup("cannot seek document", path);
    sz = ftell(f);
    if (sz < 0) die_setup("cannot size document", path);
    rewind(f);
    *n = (uint64_t)sz;
    data = (uint8_t *)xmalloc((size_t)(*n ? *n : 1));
    if (*n && fread(data, 1, (size_t)*n, f) != (size_t)*n)
        die_setup("short read", path);
    fclose(f);
    return data;
}

static char *dir_of(const char *path) {
    const char *slash = strrchr(path, '/');
    char *d;
    size_t len;
    if (!slash) return xstrdup(".");
    len = (size_t)(slash - path);
    if (len == 0) len = 1;
    d = (char *)xmalloc(len + 1);
    memcpy(d, path, len);
    d[len] = 0;
    return d;
}

static char *path_join(const char *dir, const char *name) {
    size_t dl = strlen(dir), nl = strlen(name);
    char *p = (char *)xmalloc(dl + 1 + nl + 1);
    memcpy(p, dir, dl);
    p[dl] = '/';
    memcpy(p + dl + 1, name, nl + 1);
    return p;
}

/* ---- records ---------------------------------------------------------- */

static uint32_t rec_kind(uint64_t w) { return (uint32_t)(w & 0xF); }
static uint32_t rec_start(uint64_t w) { return (uint32_t)((w >> 4) & 0x3FFFFFFF); }
static uint32_t rec_stop(uint64_t w) { return (uint32_t)((w >> 34) & 0x3FFFFFFF); }

#define FNV_OFFSET 0xcbf29ce484222325ull
#define FNV_PRIME 0x100000001b3ull

static uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 0xFF));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 0xFF));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 0xFF));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 0xFF));
    return h;
}

static uint64_t digest_words(const uint64_t *rec, uint64_t count) {
    uint64_t h = FNV_OFFSET;
    for (uint64_t i = 0; i < count; i++) {
        h = fnv_u32(h, rec_kind(rec[i]));
        h = fnv_u32(h, rec_start(rec[i]));
        h = fnv_u32(h, rec_stop(rec[i]));
    }
    return h;
}

/* ---- golden ----------------------------------------------------------- */

typedef struct {
    uint32_t kind, start, stop;
} triple;

typedef struct {
    char *doc;
    int ok;
    uint64_t count;
    char *cls;
    char *reject;
    int has_offset;
    uint64_t offset;
    int has_found;
    uint64_t found;
    char *lit;
    int has_digest;
    uint64_t fnv;
    triple *recs;
    size_t nrec, cap;
    int seen;
} golden_doc;

static golden_doc *golden;
static size_t ngolden, goldcap;

static golden_doc *golden_find(const char *doc) {
    for (size_t i = 0; i < ngolden; i++)
        if (strcmp(golden[i].doc, doc) == 0) return &golden[i];
    return NULL;
}

static golden_doc *golden_add(const char *doc) {
    golden_doc *g;
    if (ngolden == goldcap) {
        goldcap = goldcap ? goldcap * 2 : 64;
        golden = (golden_doc *)realloc(golden, goldcap * sizeof(*golden));
        if (!golden) die_setup("out of memory for golden", NULL);
    }
    g = &golden[ngolden++];
    memset(g, 0, sizeof(*g));
    g->doc = xstrdup(doc);
    return g;
}

static void golden_push(golden_doc *g, uint32_t k, uint32_t s, uint32_t e) {
    if (g->nrec == g->cap) {
        g->cap = g->cap ? g->cap * 2 : 64;
        g->recs = (triple *)realloc(g->recs, g->cap * sizeof(triple));
        if (!g->recs) die_setup("out of memory for golden records", NULL);
    }
    g->recs[g->nrec].kind = k;
    g->recs[g->nrec].start = s;
    g->recs[g->nrec].stop = e;
    g->nrec++;
}

static int split_tabs(char *line, char **fields, int max) {
    int n = 0;
    char *p = line;
    while (n < max) {
        char *t = strchr(p, '\t');
        fields[n++] = p;
        if (!t) break;
        *t = 0;
        p = t + 1;
    }
    return n;
}

/* `key=value` field: return the value or NULL. */
static const char *field_value(const char *field, const char *key) {
    size_t k = strlen(key);
    if (strncmp(field, key, k) == 0 && field[k] == '=')
        return field + k + 1;
    return NULL;
}

static void load_golden(const char *path) {
    FILE *f = fopen(path, "r");
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    golden_doc *last = NULL;

    if (!f) die_setup("cannot open golden", path);
    while ((len = getline(&line, &cap, f)) > 0) {
        char *fields[16];
        int nf;
        char *type;
        const char *v;
        if (len && line[len - 1] == '\n') line[--len] = 0;
        if (len == 0) continue;
        nf = split_tabs(line, fields, 16);
        if (nf < 2) die_setup("malformed golden line", line);
        type = fields[0];
        if (strcmp(type, "PUB") == 0) {
            golden_doc *g;
            if (nf < 3) die_setup("malformed PUB line", line);
            g = golden_add(fields[1]);
            last = g;
            v = field_value(fields[2], "kind");
            if (!v) die_setup("PUB without kind", line);
            g->ok = strcmp(v, "ok") == 0;
            for (int i = 3; i < nf; i++) {
                if ((v = field_value(fields[i], "count")))
                    g->count = strtoull(v, NULL, 10);
                else if ((v = field_value(fields[i], "class")))
                    g->cls = xstrdup(v);
                else if ((v = field_value(fields[i], "reject")))
                    g->reject = xstrdup(v);
                else if ((v = field_value(fields[i], "offset"))) {
                    g->has_offset = 1;
                    g->offset = strtoull(v, NULL, 10);
                } else if ((v = field_value(fields[i], "found"))) {
                    g->has_found = 1;
                    g->found = strtoull(v, NULL, 10);
                } else if ((v = field_value(fields[i], "lit")))
                    g->lit = xstrdup(v);
            }
        } else if (strcmp(type, "PREC") == 0) {
            golden_doc *g = last;
            if (nf < 6) die_setup("malformed PREC line", line);
            if (!g || strcmp(g->doc, fields[1]) != 0) {
                g = golden_find(fields[1]);
                last = g;
            }
            if (!g) die_setup("PREC before PUB", fields[1]);
            golden_push(g,
                        (uint32_t)strtoul(field_value(fields[3], "kind") ?: "0", NULL, 10),
                        (uint32_t)strtoul(field_value(fields[4], "start") ?: "0", NULL, 10),
                        (uint32_t)strtoul(field_value(fields[5], "stop") ?: "0", NULL, 10));
        } else if (strcmp(type, "PDIGEST") == 0) {
            golden_doc *g = golden_find(fields[1]);
            if (!g) die_setup("PDIGEST before PUB", fields[1]);
            for (int i = 2; i < nf; i++) {
                if ((v = field_value(fields[i], "count")))
                    g->count = strtoull(v, NULL, 10);
                else if ((v = field_value(fields[i], "fnv"))) {
                    g->has_digest = 1;
                    g->fnv = strtoull(v, NULL, 16);
                }
            }
        }
    }
    free(line);
    fclose(f);
}

/* ---- arms ------------------------------------------------------------- */

static uint64_t call_committed(const uint8_t *d, uint64_t n, uint64_t *rec,
                               uint64_t cap, tape_outcome *o) {
    return leanllvm_json_tape(d, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, LIM_MAX_TOKENS, rec, cap,
                              o);
}

static uint64_t call_flat(const uint8_t *d, uint64_t n, uint64_t *rec,
                          uint64_t cap, tape_outcome *o) {
    return leanllvm_json_tape_flat(d, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, LIM_MAX_TOKENS, rec,
                                   cap, o);
}

static uint64_t call_zig(const uint8_t *d, uint64_t n, uint64_t *rec,
                         uint64_t cap, tape_outcome *o) {
    return leanllvm_json_tape_flat_zig(d, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, LIM_MAX_TOKENS,
                                       rec, cap, o);
}

static const char *status_class(uint64_t status) {
    switch (status) {
    case 1: return "invalid";
    case 2: return "inputTooLong";
    case 3: return "depthExceeded";
    case 4: return "outOfCapacity";
    default: return "other";
    }
}

static void emit_out(const char *doc, const char *arm, const tape_outcome *o) {
    printf("OUT\tdoc=%s\tarm=%s\tstatus=%llu\treason=%llu\tfound=%llu\t"
           "lit=%llu\toffset=%llu\tcount=%llu\n",
           doc, arm, (unsigned long long)o->status,
           (unsigned long long)o->reason, (unsigned long long)o->found,
           (unsigned long long)o->lit, (unsigned long long)o->offset,
           (unsigned long long)o->count);
}

static void emit_records(const char *doc, const char *arm, uint64_t n,
                         const tape_outcome *o, const uint64_t *rec) {
    if (o->status != TAPE_STATUS_OK) return;
    if (n <= RECORD_ROW_LIMIT) {
        for (uint64_t i = 0; i < o->count; i++)
            printf("REC\tdoc=%s\tarm=%s\ti=%llu\tkind=%u\tstart=%u\tstop=%u\n",
                   doc, arm, (unsigned long long)i, rec_kind(rec[i]),
                   rec_start(rec[i]), rec_stop(rec[i]));
    } else {
        printf("DIGEST\tdoc=%s\tarm=%s\tcount=%llu\tfnv=%016llx\n",
               doc, arm, (unsigned long long)o->count,
               (unsigned long long)digest_words(rec, o->count));
    }
}

/* The first differing record index, or -1. */
static long first_rec_diff(const tape_outcome *a, const uint64_t *ra,
                           const tape_outcome *b, const uint64_t *rb) {
    uint64_t m = a->count < b->count ? a->count : b->count;
    for (uint64_t i = 0; i < m; i++)
        if (ra[i] != rb[i]) return (long)i;
    return -1;
}

static void compare_flat_committed(const char *doc, const tape_outcome *fc,
                                   const uint64_t *rc, const tape_outcome *ff,
                                   const uint64_t *rf) {
    char detail[256];
    if (fc->status != ff->status) {
        snprintf(detail, sizeof detail, "status committed=%llu flat=%llu",
                 (unsigned long long)fc->status,
                 (unsigned long long)ff->status);
        fail(doc, "flat-vs-committed.status", detail);
        return;
    }
    if (fc->status != TAPE_STATUS_OK) {
        if (fc->reason != ff->reason || fc->found != ff->found ||
            fc->lit != ff->lit || fc->offset != ff->offset)
            printf("DIAG\tdoc=%s\tcommitted=%llu/%llu/%llu/%llu/%llu\t"
                   "flat=%llu/%llu/%llu/%llu/%llu\n",
                   doc, (unsigned long long)fc->status,
                   (unsigned long long)fc->reason,
                   (unsigned long long)fc->found,
                   (unsigned long long)fc->lit,
                   (unsigned long long)fc->offset,
                   (unsigned long long)ff->status,
                   (unsigned long long)ff->reason,
                   (unsigned long long)ff->found,
                   (unsigned long long)ff->lit,
                   (unsigned long long)ff->offset);
        return;
    }
    if (fc->count != ff->count) {
        snprintf(detail, sizeof detail, "count committed=%llu flat=%llu",
                 (unsigned long long)fc->count,
                 (unsigned long long)ff->count);
        fail(doc, "flat-vs-committed.count", detail);
        return;
    }
    {
        long i = first_rec_diff(fc, rc, ff, rf);
        if (i >= 0) {
            snprintf(detail, sizeof detail,
                     "record %ld committed=%016llx flat=%016llx", i,
                     (unsigned long long)rc[i], (unsigned long long)rf[i]);
            fail(doc, "flat-vs-committed.record", detail);
        }
    }
}

static void compare_zig_flat(const char *doc, const tape_outcome *ff,
                             const uint64_t *rf, const tape_outcome *fz,
                             const uint64_t *rz) {
    char detail[256];
    if (ff->status != fz->status) {
        snprintf(detail, sizeof detail, "status flat=%llu zig=%llu",
                 (unsigned long long)ff->status,
                 (unsigned long long)fz->status);
        fail(doc, "zig-vs-flat.status", detail);
        return;
    }
    if (ff->reason != fz->reason || ff->found != fz->found ||
        ff->lit != fz->lit || ff->offset != fz->offset) {
        snprintf(detail, sizeof detail,
                 "words flat=%llu/%llu/%llu/%llu zig=%llu/%llu/%llu/%llu",
                 (unsigned long long)ff->reason,
                 (unsigned long long)ff->found, (unsigned long long)ff->lit,
                 (unsigned long long)ff->offset,
                 (unsigned long long)fz->reason,
                 (unsigned long long)fz->found, (unsigned long long)fz->lit,
                 (unsigned long long)fz->offset);
        fail(doc, "zig-vs-flat.words", detail);
        return;
    }
    if (ff->count != fz->count) {
        snprintf(detail, sizeof detail, "count flat=%llu zig=%llu",
                 (unsigned long long)ff->count,
                 (unsigned long long)fz->count);
        fail(doc, "zig-vs-flat.count", detail);
        return;
    }
    {
        long i = first_rec_diff(ff, rf, fz, rz);
        if (i >= 0) {
            snprintf(detail, sizeof detail, "record %ld flat=%016llx zig=%016llx",
                     i, (unsigned long long)rf[i], (unsigned long long)rz[i]);
            fail(doc, "zig-vs-flat.record", detail);
        }
    }
}

static int is_limit_name(const char *s) {
    return strcmp(s, "inputTooLong") == 0 || strcmp(s, "depthExceeded") == 0 ||
           strcmp(s, "outOfCapacity") == 0;
}

/* Golden vs declared expectation, and flat vs golden. */
static void check_golden(const char *doc, const char *expect,
                         const char *reason, uint64_t n,
                         const tape_outcome *ff, const uint64_t *rf) {
    golden_doc *g = golden_find(doc);
    char detail[320];

    if (!g) {
        fail(doc, "golden.missing", "no public observation for the document");
        return;
    }
    g->seen = 1;

    if (strcmp(expect, "record") == 0) {
        printf("RECORD\tdoc=%s\tgolden=%s\n", doc,
               g->ok ? "ok" : (g->cls ? g->cls : "error"));
        return;
    }

    if (strcmp(expect, "accept") == 0) {
        if (!g->ok) {
            snprintf(detail, sizeof detail, "declared accept, golden=%s",
                     g->cls ? g->cls : "error");
            fail(doc, "golden.expect", detail);
        }
        if (ff->status != TAPE_STATUS_OK) {
            snprintf(detail, sizeof detail, "declared accept, flat status=%llu",
                     (unsigned long long)ff->status);
            fail(doc, "flat.expect", detail);
        }
    } else if (strcmp(expect, "refuse") == 0) {
        if (g->ok) {
            fail(doc, "golden.expect", "declared refuse, golden=ok");
        } else if (reason && strcmp(reason, "-") != 0) {
            if (is_limit_name(reason)) {
                if (!g->cls || strcmp(g->cls, reason) != 0) {
                    snprintf(detail, sizeof detail,
                             "declared %s, golden class=%s", reason,
                             g->cls ? g->cls : "none");
                    fail(doc, "golden.expect", detail);
                }
            } else {
                if (!g->reject || strcmp(g->reject, reason) != 0) {
                    snprintf(detail, sizeof detail,
                             "declared %s, golden reject=%s", reason,
                             g->reject ? g->reject : "none");
                    fail(doc, "golden.expect", detail);
                }
            }
        }
        if (ff->status == TAPE_STATUS_OK)
            fail(doc, "flat.expect", "declared refuse, flat accepted");
    }

    /* flat vs golden. */
    if (g->ok) {
        if (ff->status != TAPE_STATUS_OK) {
            snprintf(detail, sizeof detail, "golden ok, flat status=%llu",
                     (unsigned long long)ff->status);
            fail(doc, "flat-vs-golden.status", detail);
            return;
        }
        if (ff->count != g->count) {
            snprintf(detail, sizeof detail, "count golden=%llu flat=%llu",
                     (unsigned long long)g->count,
                     (unsigned long long)ff->count);
            fail(doc, "flat-vs-golden.count", detail);
            return;
        }
        if (g->has_digest) {
            uint64_t d = digest_words(rf, ff->count);
            if (d != g->fnv) {
                snprintf(detail, sizeof detail,
                         "digest golden=%016llx flat=%016llx",
                         (unsigned long long)g->fnv, (unsigned long long)d);
                fail(doc, "flat-vs-golden.digest", detail);
            }
        } else {
            for (uint64_t i = 0; i < ff->count; i++) {
                uint32_t k = rec_kind(rf[i]), s = rec_start(rf[i]),
                         e = rec_stop(rf[i]);
                if (i >= g->nrec || g->recs[i].kind != k ||
                    g->recs[i].start != s || g->recs[i].stop != e) {
                    snprintf(detail, sizeof detail,
                             "record %llu flat=%u/%u/%u golden=%s",
                             (unsigned long long)i, k, s, e,
                             i < g->nrec ? "different" : "missing");
                    fail(doc, "flat-vs-golden.record", detail);
                    return;
                }
            }
        }
    } else {
        const char *fc = status_class(ff->status);
        if (ff->status == TAPE_STATUS_OK) {
            fail(doc, "flat-vs-golden.status", "golden error, flat accepted");
        } else if (!g->cls || strcmp(fc, g->cls) != 0) {
            snprintf(detail, sizeof detail, "class golden=%s flat=%s",
                     g->cls ? g->cls : "none", fc);
            fail(doc, "flat-vs-golden.class", detail);
        }
    }
    (void)n;
}

/* ---- manifests and delegation ---------------------------------------- */

typedef struct {
    char *name;
    char *cls;
    char *expect;
    char *reason;
    char *dir;
} mrow;

static size_t read_manifest(const char *path, mrow **out) {
    FILE *f = fopen(path, "r");
    char *line = NULL;
    size_t cap = 0, n = 0, alloc = 0;
    ssize_t len;
    mrow *rows = NULL;
    char *dir;

    if (!f) die_setup("cannot open manifest", path);
    dir = dir_of(path);
    while ((len = getline(&line, &cap, f)) > 0) {
        char *fields[8];
        int nf;
        if (len && line[len - 1] == '\n') line[--len] = 0;
        if (len == 0) continue;
        nf = split_tabs(line, fields, 8);
        if (nf < 6) continue;                 /* header or blank */
        if (strcmp(fields[0], "name") == 0) continue;
        if (n == alloc) {
            alloc = alloc ? alloc * 2 : 32;
            rows = (mrow *)realloc(rows, alloc * sizeof(*rows));
            if (!rows) die_setup("out of memory for manifest", path);
        }
        rows[n].name = xstrdup(fields[0]);
        rows[n].cls = xstrdup(fields[3]);
        rows[n].expect = xstrdup(fields[4]);
        rows[n].reason = xstrdup(fields[5]);
        rows[n].dir = xstrdup(dir);
        n++;
    }
    free(line);
    free(dir);
    fclose(f);
    *out = rows;
    return n;
}

static void run_doc(const mrow *m) {
    char *path = path_join(m->dir, m->name);
    uint8_t *data;
    uint64_t n;
    uint64_t *rc, *rf, *rz = NULL;
    tape_outcome oc, of, oz;
    int has_zig = leanllvm_json_tape_flat_zig != NULL;

    data = load_file(path, &n);
    rc = (uint64_t *)xmalloc((size_t)(n ? n : 1) * sizeof(uint64_t));
    rf = (uint64_t *)xmalloc((size_t)(n ? n : 1) * sizeof(uint64_t));
    if (has_zig)
        rz = (uint64_t *)xmalloc((size_t)(n ? n : 1) * sizeof(uint64_t));

    memset(&oc, 0, sizeof oc);
    memset(&of, 0, sizeof of);
    call_committed(data, n, rc, n, &oc);
    call_flat(data, n, rf, n, &of);
    emit_out(m->name, "committed", &oc);
    emit_records(m->name, "committed", n, &oc, rc);
    emit_out(m->name, "flat", &of);
    emit_records(m->name, "flat", n, &of, rf);

    compare_flat_committed(m->name, &oc, rc, &of, rf);

    if (has_zig) {
        memset(&oz, 0, sizeof oz);
        call_zig(data, n, rz, n, &oz);
        emit_out(m->name, "zig", &oz);
        emit_records(m->name, "zig", n, &oz, rz);
        compare_zig_flat(m->name, &of, rf, &oz, rz);
    }

    if (golden)
        check_golden(m->name, m->expect, m->reason, n, &of, rf);

    free(data);
    free(rc);
    free(rf);
    free(rz);
    free(path);
}

static void run_delegation(const char *path) {
    FILE *f = fopen(path, "r");
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    char *dir;

    if (!f) die_setup("cannot open delegation table", path);
    dir = dir_of(path);
    while ((len = getline(&line, &cap, f)) > 0) {
        char *fields[8];
        int nf;
        char *docpath;
        uint8_t *data;
        uint64_t n, capw, maxtok;
        uint64_t *rc, *rf;
        tape_outcome oc, of;
        if (len && line[len - 1] == '\n') line[--len] = 0;
        if (len == 0) continue;
        nf = split_tabs(line, fields, 8);
        if (nf < 3) continue;
        if (strcmp(fields[0], "name") == 0) continue;
        capw = strtoull(fields[1], NULL, 10);
        maxtok = strtoull(fields[2], NULL, 10);
        docpath = path_join(dir, fields[0]);
        data = load_file(docpath, &n);
        if (capw > n) die_setup("delegation cap exceeds the document", fields[0]);
        rc = (uint64_t *)xmalloc((size_t)(n ? n : 1) * sizeof(uint64_t));
        rf = (uint64_t *)xmalloc((size_t)(n ? n : 1) * sizeof(uint64_t));
        memset(&oc, 0, sizeof oc);
        memset(&of, 0, sizeof of);
        leanllvm_json_tape(data, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, maxtok, rc, capw, &oc);
        leanllvm_json_tape_flat(data, n, LIM_MAX_INPUT, LIM_MAX_DEPTH, maxtok, rf, capw,
                                &of);
        {
            int equal = oc.status == of.status && oc.reason == of.reason &&
                        oc.found == of.found && oc.lit == of.lit &&
                        oc.offset == of.offset && oc.count == of.count;
            if (equal && oc.status == TAPE_STATUS_OK && oc.count &&
                memcmp(rc, rf, (size_t)oc.count * sizeof(uint64_t)) != 0)
                equal = 0;
            printf("DELEG\tdoc=%s\tcap=%llu\tmaxTokens=%llu\tequal=%d\n",
                   fields[0], (unsigned long long)capw,
                   (unsigned long long)maxtok, equal);
            if (!equal) {
                char detail[320];
                snprintf(detail, sizeof detail,
                         "cap=%llu maxTokens=%llu committed=%llu/%llu/%llu/%llu/%llu/%llu "
                         "flat=%llu/%llu/%llu/%llu/%llu/%llu",
                         (unsigned long long)capw, (unsigned long long)maxtok,
                         (unsigned long long)oc.status,
                         (unsigned long long)oc.reason,
                         (unsigned long long)oc.found,
                         (unsigned long long)oc.lit,
                         (unsigned long long)oc.offset,
                         (unsigned long long)oc.count,
                         (unsigned long long)of.status,
                         (unsigned long long)of.reason,
                         (unsigned long long)of.found,
                         (unsigned long long)of.lit,
                         (unsigned long long)of.offset,
                         (unsigned long long)of.count);
                fail(fields[0], "delegation.outcome", detail);
            }
        }
        free(data);
        free(rc);
        free(rf);
        free(docpath);
    }
    free(line);
    free(dir);
    fclose(f);
}

int main(int argc, char **argv) {
    const char *golden_path = NULL;
    const char *delegation_path = NULL;
    int i = 1;

    for (; i < argc; i++) {
        if (strcmp(argv[i], "--golden") == 0 && i + 1 < argc) {
            golden_path = argv[++i];
        } else if (strcmp(argv[i], "--delegation") == 0 && i + 1 < argc) {
            delegation_path = argv[++i];
        } else if (strcmp(argv[i], "--help") == 0) {
            printf("usage: %s [--golden FILE] [--delegation FILE] MANIFEST...\n",
                   argv[0]);
            return 0;
        } else if (argv[i][0] == '-' && argv[i][1] == '-') {
            die_setup("unknown option", argv[i]);
        } else {
            break;
        }
    }
    if (i >= argc) {
        fprintf(stderr,
                "usage: %s [--golden FILE] [--delegation FILE] MANIFEST...\n",
                argv[0]);
        return 2;
    }

    if (golden_path) load_golden(golden_path);

    for (; i < argc; i++) {
        mrow *rows;
        size_t n = read_manifest(argv[i], &rows);
        for (size_t k = 0; k < n; k++) run_doc(&rows[k]);
        for (size_t k = 0; k < n; k++) {
            free(rows[k].name);
            free(rows[k].cls);
            free(rows[k].expect);
            free(rows[k].reason);
            free(rows[k].dir);
        }
        free(rows);
    }

    if (delegation_path) run_delegation(delegation_path);

    if (golden) {
        for (size_t k = 0; k < ngolden; k++)
            if (!golden[k].seen) {
                char detail[160];
                snprintf(detail, sizeof detail,
                         "public observation for %s has no manifest row",
                         golden[k].doc);
                fail(golden[k].doc, "golden.unmatched", detail);
            }
    }

    return failures ? 1 : 0;
}
