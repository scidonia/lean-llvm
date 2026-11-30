/* fused-bench.c -- the fused producer measured against native arm A.

   One process, one core, both producers.  Every row starts from the same
   document bytes in the same buffer:

     A-parse     `leanllvm_json_tape`            (staged tape ready)
     F-parse     `leanllvm_json_tape_fused`      (fused tape ready)
     A-summary   `leanllvm_json_tape` + the record fold
     F-summary   `leanllvm_json_tape_fused` + the record fold
     F-stream    `leanllvm_json_stream`          (checksum only, no tape)

   The fold is `StructuralSummary.stepRecord` in C: the same kind codes, the
   same FNV-1a step and prime, and the same key decision from the next record's
   kind.  Both summary rows pay the same fold over the same words, so the row's
   ratio is the producer's.

   `--mode check` compares A's tape bytes with F's, F's checksum with the fold
   of A's tape, and both summaries with a pinned expectation when one is given.
   `--mode time` emits one median per row per document per round; the analysis
   forms the paired ratios.  `#ifdef FUSED_DIAG`, `--mode diag` times the
   diagnostic variants (bracketed, bare, record-ablated, policy-ablated,
   classifier-only) and prints the bracketed phase counters.

   Cells are nanoseconds per call.  Nothing in the timed path allocates the
   record buffer: both producers write into caller-staged arrays of `n` words,
   which is the bound `tape_native.h` states, so the two rows differ in the
   producer and not in the caller. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "tape_fused.h"
#include "tape_native.h"

#ifdef HAVE_SIMDJSON
#include "ll_simdjson_summary.h"
#endif

/* The block-buffered delivery of the same fused producer. */
uint64_t leanllvm_json_tape_fused_buf(const uint8_t *, uint64_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t *, uint64_t,
                                      tape_outcome *);
uint64_t leanllvm_json_stream_buf(const uint8_t *, uint64_t, uint64_t, uint64_t,
                                  uint64_t, tape_stream_outcome *);

#ifdef FUSED_DIAG
extern uint64_t leanllvm_json_tape_fused_probe[10];
uint64_t tf_probe_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_bare_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_rec_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_nc_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                   uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_s1_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                   uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_exp_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t, tape_outcome *);
uint64_t tf_s1ne_run(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t, tape_outcome *);
#endif

#define SEED  0xcbf29ce484222325ULL
#define PRIME 1099511628211ULL

typedef struct {
    uint64_t status, reason, found, lit, offset, count;
} Outcome;

typedef struct {
    char *name;
    char *path;
    uint8_t *bytes;
    uint64_t n;
    uint64_t *rec_a;
    uint64_t *rec_f;
    uint64_t digest_a, tags_a;
    uint64_t digest_f, tags_f;
    uint64_t stream_count, stream_digest;
    uint64_t check_ok;
} Doc;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t median(uint64_t *v, size_t n) {
    qsort(v, n, sizeof *v, cmp_u64);
    return n & 1 ? v[n / 2] : (v[n / 2 - 1] + v[n / 2]) / 2;
}

/* `StructuralSummary.stepRecord`, over the packed words. */
static uint64_t fold_records(const uint64_t *rec, uint64_t count,
                             uint64_t *tags_out) {
    uint64_t h = SEED, tags = 0, i;
    for (i = 0; i < count; i++) {
        uint64_t kind = rec[i] & 0xF;
        uint8_t tag;
        switch (kind) {
        case 0: tag = '['; break;
        case 1: tag = ']'; break;
        case 2: tag = '{'; break;
        case 3: tag = '}'; break;
        case 4: continue;
        case 5: continue;
        case 6: tag = 'n'; break;
        case 7: tag = 't'; break;
        case 8: tag = 'f'; break;
        case 9: tag = '#'; break;
        case 10:
            tag = (i + 1 < count && (rec[i + 1] & 0xF) == 5) ? 'k' : '"';
            break;
        default: tag = 'n'; break;
        }
        h = (h ^ (uint64_t)tag) * PRIME;
        tags++;
    }
    *tags_out = tags;
    return h;
}

static int read_file(const char *path, uint8_t **out, uint64_t *n_out) {
    FILE *f = fopen(path, "rb");
    long size;
    uint8_t *b;
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    size = ftell(f);
    if (size < 0) { fclose(f); return 0; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 0; }
    b = (uint8_t *)malloc((size_t)size + 8);
    if (!b) { fclose(f); return 0; }
    if (size && fread(b, 1, (size_t)size, f) != (size_t)size) {
        free(b);
        fclose(f);
        return 0;
    }
    memset(b + size, 0, 8);
    fclose(f);
    *out = b;
    *n_out = (uint64_t)size;
    return 1;
}

/* A list line is `name<TAB>path`. */
static Doc *load_docs(const char *list, size_t *count_out) {
    FILE *f = fopen(list, "r");
    char line[4096];
    Doc *docs = NULL;
    size_t n = 0, cap = 0;
    if (!f) {
        fprintf(stderr, "fused-bench: cannot read %s\n", list);
        exit(2);
    }
    while (fgets(line, sizeof line, f)) {
        char *tab = strchr(line, '\t');
        Doc d;
        size_t len = strlen(line);
        while (len && (line[len - 1] == '\n' || line[len - 1] == '\r'))
            line[--len] = 0;
        if (!len || line[0] == '#') continue;
        if (!tab) {
            fprintf(stderr, "fused-bench: %s: need name<TAB>path\n", list);
            exit(2);
        }
        *tab = 0;
        memset(&d, 0, sizeof d);
        d.name = strdup(line);
        d.path = strdup(tab + 1);
        if (!read_file(d.path, &d.bytes, &d.n)) {
            fprintf(stderr, "fused-bench: cannot read %s\n", d.path);
            exit(2);
        }
        d.rec_a = (uint64_t *)calloc(d.n ? d.n : 1, sizeof(uint64_t));
        d.rec_f = (uint64_t *)calloc(d.n ? d.n : 1, sizeof(uint64_t));
        if (!d.rec_a || !d.rec_f) {
            fprintf(stderr, "fused-bench: out of memory staging %s\n", d.path);
            exit(2);
        }
        if (n == cap) {
            cap = cap ? cap * 2 : 16;
            docs = (Doc *)realloc(docs, cap * sizeof *docs);
            if (!docs) exit(2);
        }
        docs[n++] = d;
    }
    fclose(f);
    *count_out = n;
    return docs;
}

static void outcome_of(const tape_outcome *o, Outcome *x) {
    x->status = o->status;
    x->reason = o->reason;
    x->found = o->found;
    x->lit = o->lit;
    x->offset = o->offset;
    x->count = o->count;
}

static int outcome_eq(const Outcome *a, const Outcome *b) {
    return a->status == b->status && a->reason == b->reason &&
           a->found == b->found && a->lit == b->lit &&
           a->offset == b->offset && a->count == b->count;
}

static void run_a(Doc *d, tape_outcome *o) {
    leanllvm_json_tape(d->bytes, d->n, 1048576u, 128u, 1048576u, d->rec_a,
                       d->n, o);
}

static void run_f(Doc *d, tape_outcome *o) {
    leanllvm_json_tape_fused(d->bytes, d->n, 1048576u, 128u, 1048576u,
                             d->rec_f, d->n, o);
}

static void check(Doc *d) {
    tape_outcome oa, of;
    Outcome xa, xf;
    tape_stream_outcome so;
    uint64_t st;

    run_a(d, &oa);
    run_f(d, &of);
    outcome_of(&oa, &xa);
    outcome_of(&of, &xf);
    d->check_ok = 1;
    if (!outcome_eq(&xa, &xf)) {
        fprintf(stderr,
                "CHECK-MISMATCH %s: A status=%" PRIu64 " reason=%" PRIu64
                " off=%" PRIu64 " count=%" PRIu64 " | F status=%" PRIu64
                " reason=%" PRIu64 " off=%" PRIu64 " count=%" PRIu64 "\n",
                d->name, xa.status, xa.reason, xa.offset, xa.count, xf.status,
                xf.reason, xf.offset, xf.count);
        d->check_ok = 0;
    }
    if (xa.status == TAPE_STATUS_OK &&
        memcmp(d->rec_a, d->rec_f, (size_t)xa.count * sizeof(uint64_t)) != 0) {
        fprintf(stderr, "CHECK-MISMATCH %s: record bytes differ\n", d->name);
        d->check_ok = 0;
    }
    d->digest_a = fold_records(d->rec_a, xa.count, &d->tags_a);
    d->digest_f = fold_records(d->rec_f, xf.count, &d->tags_f);

    memset(&so, 0, sizeof so);
    st = leanllvm_json_stream(d->bytes, d->n, 1048576u, 128u, 1048576u, &so);
    if (st != xa.status) {
        fprintf(stderr, "CHECK-MISMATCH %s: stream status %" PRIu64
                        " != tape status %" PRIu64 "\n",
                d->name, st, xa.status);
        d->check_ok = 0;
    }
    if (st == TAPE_STATUS_OK &&
        (so.digest != d->digest_a || so.count != d->tags_a)) {
        fprintf(stderr,
                "CHECK-MISMATCH %s: stream summary %016" PRIx64 "/%" PRIu64
                " != tape fold %016" PRIx64 "/%" PRIu64 "\n",
                d->name, so.digest, so.count, d->digest_a, d->tags_a);
        d->check_ok = 0;
    }
    d->stream_count = so.count;
    d->stream_digest = so.digest;

    /* The block-buffered delivery must return the same tape and the same
       checksum as the per-position one. */
    {
        tape_outcome ob;
        tape_stream_outcome sb;
        Outcome xb;
        leanllvm_json_tape_fused_buf(d->bytes, d->n, 1048576u, 128u, 1048576u,
                                     d->rec_f, d->n, &ob);
        outcome_of(&ob, &xb);
        if (!outcome_eq(&xa, &xb) ||
            (xb.status == TAPE_STATUS_OK && xa.count &&
             memcmp(d->rec_a, d->rec_f,
                    (size_t)xa.count * sizeof(uint64_t)) != 0)) {
            fprintf(stderr, "CHECK-MISMATCH %s: buffered tape differs\n",
                    d->name);
            d->check_ok = 0;
        }
        memset(&sb, 0, sizeof sb);
        st = leanllvm_json_stream_buf(d->bytes, d->n, 1048576u, 128u, 1048576u,
                                      &sb);
        if (st != xa.status ||
            (st == TAPE_STATUS_OK &&
             (sb.digest != d->digest_a || sb.count != d->tags_a))) {
            fprintf(stderr, "CHECK-MISMATCH %s: buffered stream differs\n",
                    d->name);
            d->check_ok = 0;
        }
    }

#ifdef HAVE_SIMDJSON
    {
        uint64_t bc = 0, bd = 0, bo = 0;
        uint32_t be = 0;
        uint32_t bst = ll_simdjson_summary(d->bytes, (size_t)d->n, &bc, &bd,
                                           &be, &bo);
        if (bst != xa.status ||
            (bst == LL_SIMDJSON_OK &&
             (bc != d->tags_a || bd != d->digest_a))) {
            fprintf(stderr,
                    "CHECK-MISMATCH %s: simdjson summary %" PRIu64
                    "/%016" PRIx64 " != tape fold %" PRIu64 "/%016" PRIx64
                    "\n",
                    d->name, bc, bd, d->tags_a, d->digest_a);
            d->check_ok = 0;
        }
    }
#endif

    printf("CHECK\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
           "\t%" PRIu64 "\t%" PRIu64 "\t%016" PRIx64 "\t%" PRIu64 "\t%016"
           PRIx64 "\t%s\n",
           d->name, d->n, xa.status, xa.count, xa.reason, xa.offset,
           so.count, d->digest_a, d->tags_a, so.digest,
           d->check_ok ? "ok" : "MISMATCH");
}

/* Pinned expectations: `name<TAB>bytes<TAB>count<TAB>0xdigest`. */
static void check_expect(Doc *docs, size_t ndocs, const char *path) {
    FILE *f = fopen(path, "r");
    char line[4096];
    if (!f) {
        fprintf(stderr, "fused-bench: cannot read %s\n", path);
        exit(2);
    }
    while (fgets(line, sizeof line, f)) {
        char *t1, *t2, *t3;
        size_t i;
        Doc *d = NULL;
        if (line[0] == '#' || line[0] == '\n') continue;
        t1 = strchr(line, '\t');
        if (!t1) continue;
        *t1++ = 0;
        t2 = strchr(t1, '\t');
        if (!t2) continue;
        *t2++ = 0;
        t3 = strchr(t2, '\t');
        if (!t3) continue;
        *t3++ = 0;
        for (i = 0; i < ndocs; i++)
            if (strcmp(docs[i].name, line) == 0) { d = &docs[i]; break; }
        if (!d) continue;
        {
            uint64_t count = strtoull(t2, NULL, 10);
            uint64_t digest = strtoull(t3, NULL, 16);
            if (d->check_ok && (count != d->tags_a || digest != d->digest_a)) {
                fprintf(stderr,
                        "EXPECT-MISMATCH %s: tape fold %016" PRIx64
                        "/%" PRIu64 " != pinned %016" PRIx64 "/%" PRIu64
                        "\n",
                        d->name, d->digest_a, d->tags_a, digest, count);
                d->check_ok = 0;
            }
            printf("PINNED\t%s\t%" PRIu64 "\t%016" PRIx64 "\t%s\n", d->name,
                   count, digest, d->check_ok ? "ok" : "MISMATCH");
        }
    }
    fclose(f);
}

/* --------------------------------------------------------------------- */
/* Timed rows.  `row` names one mode; each call writes the same staged array
   and is followed by one volatile read of its outcome so nothing is elided. */

enum { ROW_A_PARSE, ROW_F_PARSE, ROW_A_SUM, ROW_F_SUM, ROW_F_STREAM,
       ROW_FB_PARSE, ROW_FB_SUM, ROW_FB_STREAM,
       ROW_B_SUM, ROW_B_PARSE,
       ROW_DIAG_P, ROW_DIAG_BARE, ROW_DIAG_REC, ROW_DIAG_NC, ROW_DIAG_S1,
       ROW_DIAG_EXP, ROW_DIAG_S1NE, ROW_COUNT };

static const char *row_name[ROW_COUNT] = {
    "A-parse", "F-parse", "A-summary", "F-summary", "F-stream",
    "F2-parse", "F2-summary", "F2-stream",
    "B-summary", "B-parse",
    "F-diag-P", "F-diag-bare", "F-diag-rec", "F-diag-nc", "F-diag-s1",
    "F-diag-exp", "F-diag-s1ne"
};

static volatile uint64_t sink;

static uint64_t one_call(Doc *d, int row) {
    tape_outcome o;
    uint64_t t0, t1;
    o.status = 0; o.reason = 0; o.found = 0; o.lit = 0; o.offset = 0;
    o.count = 0;
    switch (row) {
    case ROW_A_PARSE:
        t0 = now_ns();
        run_a(d, &o);
        t1 = now_ns();
        break;
    case ROW_F_PARSE:
        t0 = now_ns();
        run_f(d, &o);
        t1 = now_ns();
        break;
    case ROW_A_SUM: {
        uint64_t tags = 0, digest;
        t0 = now_ns();
        run_a(d, &o);
        digest = fold_records(d->rec_a, o.count, &tags);
        t1 = now_ns();
        sink ^= digest + tags;
        break;
    }
    case ROW_F_SUM: {
        uint64_t tags = 0, digest;
        t0 = now_ns();
        run_f(d, &o);
        digest = fold_records(d->rec_f, o.count, &tags);
        t1 = now_ns();
        sink ^= digest + tags;
        break;
    }
    case ROW_F_STREAM: {
        tape_stream_outcome so;
        t0 = now_ns();
        o.status = leanllvm_json_stream(d->bytes, d->n, 1048576u, 128u,
                                        1048576u, &so);
        t1 = now_ns();
        o.count = so.count;
        sink ^= so.digest;
        break;
    }
    case ROW_FB_PARSE:
        t0 = now_ns();
        o.status = leanllvm_json_tape_fused_buf(d->bytes, d->n, 1048576u, 128u,
                                                1048576u, d->rec_f, d->n, &o);
        t1 = now_ns();
        break;
    case ROW_FB_SUM: {
        uint64_t tags = 0, digest;
        t0 = now_ns();
        o.status = leanllvm_json_tape_fused_buf(d->bytes, d->n, 1048576u, 128u,
                                                1048576u, d->rec_f, d->n, &o);
        digest = fold_records(d->rec_f, o.count, &tags);
        t1 = now_ns();
        sink ^= digest + tags;
        break;
    }
    case ROW_FB_STREAM: {
        tape_stream_outcome so;
        t0 = now_ns();
        o.status = leanllvm_json_stream_buf(d->bytes, d->n, 1048576u, 128u,
                                            1048576u, &so);
        t1 = now_ns();
        o.count = so.count;
        sink ^= so.digest;
        break;
    }
#ifdef HAVE_SIMDJSON
    case ROW_B_SUM: {
        uint64_t count = 0, digest = 0, offset = 0;
        uint32_t error = 0;
        t0 = now_ns();
        o.status = ll_simdjson_summary(d->bytes, (size_t)d->n, &count, &digest,
                                       &error, &offset);
        t1 = now_ns();
        o.count = count;
        sink ^= digest + count;
        break;
    }
    case ROW_B_PARSE: {
        uint64_t tape_bytes = 0, offset = 0;
        uint32_t error = 0;
        t0 = now_ns();
        o.status = ll_simdjson_parse_only(d->bytes, (size_t)d->n, &tape_bytes,
                                          &error, &offset);
        t1 = now_ns();
        o.count = tape_bytes;
        break;
    }
#endif
#ifdef FUSED_DIAG
    case ROW_DIAG_P:
        t0 = now_ns(); o.status = tf_probe_run(d->bytes, d->n, 1048576u, 128u,
                                               1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_BARE:
        t0 = now_ns(); o.status = tf_bare_run(d->bytes, d->n, 1048576u, 128u,
                                              1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_REC:
        t0 = now_ns(); o.status = tf_rec_run(d->bytes, d->n, 1048576u, 128u,
                                             1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_NC:
        t0 = now_ns(); o.status = tf_nc_run(d->bytes, d->n, 1048576u, 128u,
                                            1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_S1:
        t0 = now_ns(); o.status = tf_s1_run(d->bytes, d->n, 1048576u, 128u,
                                            1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_EXP:
        t0 = now_ns(); o.status = tf_exp_run(d->bytes, d->n, 1048576u, 128u,
                                             1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
    case ROW_DIAG_S1NE:
        t0 = now_ns(); o.status = tf_s1ne_run(d->bytes, d->n, 1048576u, 128u,
                                              1048576u, d->rec_f, d->n, &o);
        t1 = now_ns(); break;
#endif
    default:
        return 0;
    }
    sink ^= o.status + o.count + o.offset + o.reason;
    return t1 - t0;
}

int main(int argc, char **argv) {
    const char *list = NULL, *expect = NULL;
    const char *mode = "time", *order = "ab";
    int rounds = 1, reps = 21, diag = 0;
    Doc *docs;
    size_t ndocs, i;
    int k;

    for (k = 1; k < argc; k++) {
        if (!strcmp(argv[k], "--docs") && k + 1 < argc) list = argv[++k];
        else if (!strcmp(argv[k], "--expect") && k + 1 < argc) expect = argv[++k];
        else if (!strcmp(argv[k], "--mode") && k + 1 < argc) mode = argv[++k];
        else if (!strcmp(argv[k], "--order") && k + 1 < argc) order = argv[++k];
        else if (!strcmp(argv[k], "--rounds") && k + 1 < argc)
            rounds = atoi(argv[++k]);
        else if (!strcmp(argv[k], "--reps") && k + 1 < argc)
            reps = atoi(argv[++k]);
        else if (!strcmp(argv[k], "--diag")) diag = 1;
        else {
            fprintf(stderr,
                    "usage: %s --docs list.tsv [--expect expect.tsv]\n"
                    "       [--mode check|time|diag] [--rounds N] [--reps N]\n"
                    "       [--order ab|ba] [--diag]\n",
                    argv[0]);
            return 2;
        }
    }
    if (!list) {
        fprintf(stderr, "fused-bench: --docs is required\n");
        return 2;
    }
    docs = load_docs(list, &ndocs);
    for (i = 0; i < ndocs; i++) check(&docs[i]);
    if (expect) check_expect(docs, ndocs, expect);

    if (!strcmp(mode, "check")) {
        int bad = 0;
        for (i = 0; i < ndocs; i++) if (!docs[i].check_ok) bad++;
        printf("CHECKSUM docs=%zu ok=%zu mismatch=%d\n", ndocs,
               ndocs - (size_t)bad, bad);
        return bad ? 1 : 0;
    }

    if (!strcmp(mode, "diag")) {
#ifdef FUSED_DIAG
        int rows[7] = {ROW_DIAG_P, ROW_DIAG_BARE, ROW_DIAG_REC, ROW_DIAG_NC,
                       ROW_DIAG_S1, ROW_DIAG_EXP, ROW_DIAG_S1NE};
        uint64_t *v = (uint64_t *)malloc((size_t)reps * sizeof(uint64_t));
        if (!v) return 2;
        for (i = 0; i < ndocs; i++) {
            int r;
            for (r = 0; r < 7; r++) {
                int j;
                for (j = 0; j < reps; j++) {
                    if (rows[r] == ROW_DIAG_P)
                        memset(leanllvm_json_tape_fused_probe, 0,
                               sizeof leanllvm_json_tape_fused_probe);
                    v[j] = one_call(&docs[i], rows[r]);
                }
                printf("DIAG\t%s\t%s\t%" PRIu64 "\n", docs[i].name,
                       row_name[rows[r]], median(v, (size_t)reps));
            }
            /* One bracketed call after the timings: the phase counters. */
            {
                tape_outcome o;
                memset(leanllvm_json_tape_fused_probe, 0,
                       sizeof leanllvm_json_tape_fused_probe);
                memset(&o, 0, sizeof o);
                tf_probe_run(docs[i].bytes, docs[i].n, 1048576u, 128u,
                             1048576u, docs[i].rec_f, docs[i].n, &o);
                printf("PHASE\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
                       "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
                       "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                       docs[i].name, leanllvm_json_tape_fused_probe[0],
                       leanllvm_json_tape_fused_probe[1],
                       leanllvm_json_tape_fused_probe[2],
                       leanllvm_json_tape_fused_probe[3],
                       leanllvm_json_tape_fused_probe[4],
                       leanllvm_json_tape_fused_probe[5],
                       leanllvm_json_tape_fused_probe[6],
                       leanllvm_json_tape_fused_probe[7],
                       leanllvm_json_tape_fused_probe[8],
                       leanllvm_json_tape_fused_probe[9]);
            }
        }
        free(v);
        return 0;
#else
        fprintf(stderr, "fused-bench: built without FUSED_DIAG\n");
        return 2;
#endif
    }

    {
        uint64_t *v = (uint64_t *)malloc((size_t)reps * sizeof(uint64_t));
        int *rows;
        int nrows;
        if (!v) return 2;
        if (diag) {
#ifdef FUSED_DIAG
            static int with_diag[12] = {
                ROW_A_PARSE, ROW_F_PARSE, ROW_A_SUM, ROW_F_SUM, ROW_F_STREAM,
                ROW_DIAG_P, ROW_DIAG_BARE, ROW_DIAG_REC, ROW_DIAG_NC,
                ROW_DIAG_S1, ROW_DIAG_EXP, ROW_DIAG_S1NE
            };
            rows = with_diag;
            nrows = 12;
#else
            fprintf(stderr, "fused-bench: --diag needs the diagnostic build\n");
            return 2;
#endif
        } else {
            static int plain[10] = {ROW_A_PARSE, ROW_F_PARSE, ROW_A_SUM,
                                    ROW_F_SUM, ROW_F_STREAM, ROW_FB_PARSE,
                                    ROW_FB_SUM, ROW_FB_STREAM, ROW_B_SUM,
                                    ROW_B_PARSE};
            rows = plain;
            nrows = 10;
        }
        for (k = 1; k <= rounds; k++) {
            int ab = !(order[0] == 'b' && (k % 2) == 1) &&
                     !(order[0] == 'a' && (k % 2) == 0);
            int idx;
            for (i = 0; i < ndocs; i++) {
                for (idx = 0; idx < nrows; idx++) {
                    int j, r2 = ab ? idx : nrows - 1 - idx;
                    for (j = 0; j < reps; j++)
                        v[j] = one_call(&docs[i], rows[r2]);
                    {
                        uint64_t med = median(v, (size_t)reps);
                        printf("ROW\t%d\t%s\t%s\t%s\t%" PRIu64 "\t%" PRIu64
                               "\t%" PRIu64 "\n",
                               k, ab ? "ab" : "ba", docs[i].name,
                               row_name[rows[r2]], med, v[0],
                               v[(size_t)reps - 1]);
                    }
                }
            }
            printf("ROUND\t%d\t%s\t%" PRIu64 "\n", k, ab ? "ab" : "ba",
                   now_ns());
        }
        free(v);
    }
    return 0;
}
