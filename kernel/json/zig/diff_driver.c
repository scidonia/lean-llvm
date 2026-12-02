/* diff_driver.c -- the C walk against the Zig walk, in one process.
 *
 * Both producers are the same `tape_flat.c` staging compiled twice: once as
 * `leanllvm_json_tape_flat` (whose walk is `tape_flat_walk.c`) and once as
 * `leanllvm_json_tape_flat_zig` (whose walk is `kernel/json/zig/walk.zig`).
 * Each document is handed to both with identical arguments and the two
 * observations are compared in order: the return status, the outcome's
 * status/reason/found/lit/offset/count, and every record word `rec[0..count)`.
 * The first difference is one line naming the field (or record index) and the
 * driver exits 1.
 *
 * Documents: every file the manifest names, the four one-MiB shapes from
 * `probes/bench/NativeTapeCheck.lean`, and generated boundary, escape,
 * surrogate, noncharacter, trailing-data, depth, capacity and inputTooLong
 * cases. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "tape_flat.h"
#include "tape_native.h"

/* The Zig producer is not part of the public producer header. */
extern uint64_t leanllvm_json_tape_flat_zig(const uint8_t *data, uint64_t n,
                                            uint64_t max_input,
                                            uint64_t max_depth,
                                            uint64_t max_tokens,
                                            uint64_t *rec, uint64_t cap,
                                            tape_outcome *out);

#define DEFAULT_MAX_INPUT 1048576u
#define DEFAULT_MAX_DEPTH 128u
#define DEFAULT_MAX_TOKENS 1048576u

static uint64_t documents;

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) {
        fprintf(stderr, "diff: out of memory\n");
        exit(2);
    }
    return p;
}

/* Run one case through both producers and compare the observations.  Returns 0
   when they agree and 1 on the first divergence, after printing the line. */
static int check(const char *name, const uint8_t *doc, uint64_t n,
                 uint64_t max_input, uint64_t max_depth, uint64_t max_tokens,
                 uint64_t cap) {
    uint64_t *rc = xmalloc((size_t)(cap ? cap : 1) * sizeof *rc);
    uint64_t *rz = xmalloc((size_t)(cap ? cap : 1) * sizeof *rz);
    tape_outcome oc, oz;
    uint64_t sc, sz;
    const char *field = NULL;
    uint64_t a = 0, b = 0;
    uint64_t record = 0;

    memset(&oc, 0, sizeof oc);
    memset(&oz, 0, sizeof oz);

    sc = leanllvm_json_tape_flat(doc, n, max_input, max_depth, max_tokens, rc,
                                 cap, &oc);
    sz = leanllvm_json_tape_flat_zig(doc, n, max_input, max_depth, max_tokens,
                                     rz, cap, &oz);
    documents++;

    if (sc != sz) {
        field = "return";
        a = sc;
        b = sz;
    } else if (oc.status != oz.status) {
        field = "status";
        a = oc.status;
        b = oz.status;
    } else if (oc.reason != oz.reason) {
        field = "reason";
        a = oc.reason;
        b = oz.reason;
    } else if (oc.found != oz.found) {
        field = "found";
        a = oc.found;
        b = oz.found;
    } else if (oc.lit != oz.lit) {
        field = "lit";
        a = oc.lit;
        b = oz.lit;
    } else if (oc.offset != oz.offset) {
        field = "offset";
        a = oc.offset;
        b = oz.offset;
    } else if (oc.count != oz.count) {
        field = "count";
        a = oc.count;
        b = oz.count;
    } else {
        uint64_t i;
        for (i = 0; i < oc.count; i++) {
            if (rc[i] != rz[i]) {
                field = "record";
                record = i;
                a = rc[i];
                b = rz[i];
                break;
            }
        }
    }

    if (field) {
        if (strcmp(field, "record") == 0)
            printf("DIVERGE %s field=record index=%llu c=0x%016llx zig=0x%016llx\n",
                   name, (unsigned long long)record,
                   (unsigned long long)a, (unsigned long long)b);
        else
            printf("DIVERGE %s field=%s c=%llu zig=%llu\n", name, field,
                   (unsigned long long)a, (unsigned long long)b);
        free(rc);
        free(rz);
        return 1;
    }

    printf("row %s bytes=%llu return=%llu status=%llu reason=%llu found=%llu "
           "lit=%llu offset=%llu count=%llu class=agree\n",
           name, (unsigned long long)n, (unsigned long long)sc,
           (unsigned long long)oc.status, (unsigned long long)oc.reason,
           (unsigned long long)oc.found, (unsigned long long)oc.lit,
           (unsigned long long)oc.offset, (unsigned long long)oc.count);
    free(rc);
    free(rz);
    return 0;
}

/* `[` elem `,` elem ... padded to `size` bytes with spaces, then `]`, which is
   `arrayDoc` in the Lean check. */
static uint8_t *array_doc(const uint8_t *elem, size_t elen, size_t size) {
    size_t per = elen + 1;
    size_t k = (size - 1) / per;
    size_t pad = size - (k * per + 1);
    uint8_t *d = xmalloc(size);
    size_t at = 0, j;

    d[at++] = '[';
    for (j = 0; j + 1 < k; j++) {
        memcpy(d + at, elem, elen);
        at += elen;
        d[at++] = ',';
    }
    memcpy(d + at, elem, elen);
    at += elen;
    memset(d + at, ' ', pad);
    at += pad;
    d[at++] = ']';
    if (at != size) {
        fprintf(stderr, "diff: array_doc size %zu != %zu\n", at, size);
        exit(2);
    }
    return d;
}

static void suite_shapes(void) {
    static const uint8_t dense[] = "{\"id\":123,\"ok\":true,\"n\":null}";
    static const uint8_t escaped[] = "\"a\\u00E9\\n\\t\\\"\\\\b\"";
    static const uint8_t numeric[] = "-12345678901234567890.5e-12";
    uint8_t nested[129];
    uint8_t *doc;

    memset(nested, '[', 64);
    nested[64] = '0';
    memset(nested + 65, ']', 64);

    doc = array_doc(dense, sizeof dense - 1, 1048576);
    if (check("dense-1m", doc, 1048576, DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH,
              DEFAULT_MAX_TOKENS, 1048576))
        exit(1);
    free(doc);

    doc = array_doc(escaped, sizeof escaped - 1, 1048576);
    if (check("escaped-1m", doc, 1048576, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, DEFAULT_MAX_TOKENS, 1048576))
        exit(1);
    free(doc);

    doc = array_doc(numeric, sizeof numeric - 1, 1048576);
    if (check("numeric-1m", doc, 1048576, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, DEFAULT_MAX_TOKENS, 1048576))
        exit(1);
    free(doc);

    doc = array_doc(nested, sizeof nested, 1048576);
    if (check("nested-1m", doc, 1048576, DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH,
              DEFAULT_MAX_TOKENS, 1048576))
        exit(1);
    free(doc);
}

static void length_cases(void) {
    static const uint64_t lens[] = {0, 1, 62, 63, 64, 65, 127,
                                    128, 129, 191, 192, 193};
    size_t i;
    char name[32];

    for (i = 0; i < sizeof lens / sizeof lens[0]; i++) {
        uint64_t L = lens[i];
        uint8_t *d = xmalloc((size_t)(L ? L : 1));
        if (L == 0) {
            /* the empty document */
        } else if (L == 1) {
            d[0] = '"';
        } else {
            d[0] = '"';
            memset(d + 1, 'a', (size_t)(L - 2));
            d[L - 1] = '"';
        }
        snprintf(name, sizeof name, "len-%llu", (unsigned long long)L);
        if (check(name, d, L, DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH, L, L))
            exit(1);
        free(d);
    }
}

static void escape_offset_cases(void) {
    static const uint64_t offs[] = {31, 32, 33, 63, 64, 65};
    size_t i;
    char name[40];

    for (i = 0; i < sizeof offs / sizeof offs[0]; i++) {
        uint64_t off = offs[i];
        uint64_t n = 2 + off + 2 + 4 + 2; /* [" + a*off + \n + tail + "] */
        uint8_t *d = xmalloc((size_t)n);
        uint64_t at = 0;
        d[at++] = '[';
        d[at++] = '"';
        memset(d + at, 'a', (size_t)off);
        at += off;
        d[at++] = '\\';
        d[at++] = 'n';
        memcpy(d + at, "tail", 4);
        at += 4;
        d[at++] = '"';
        d[at++] = ']';
        snprintf(name, sizeof name, "esc-off-%llu", (unsigned long long)off);
        if (check(name, d, n, DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH, n, n))
            exit(1);
        free(d);
    }
}

static void generated_cases(void) {
    static const char *const scalars[] = {
        "[\"\\uD800\"]",       /* a lone high surrogate */
        "[\"\\uD834\\uDD1E\"]", /* a valid pair */
        "[\"\\uDC00\"]",       /* a lone low surrogate */
        "1 2",                 /* a second token in the gap */
        "[]]",                 /* trailing data */
        "[1]]",
        "{}x",
        "{\"a\":1}}",
        "",                    /* empty */
        " \t\r\n",             /* whitespace only */
        "\xEF\xBB\xBF{}",      /* a byte-order mark */
        "[\"\x01\"]",          /* a control byte in a body */
    };
    static const uint8_t fdd0[] = {'[', '"', 0xEF, 0xB7, 0x90, '"', ']'};
    static const uint8_t fffe[] = {'[', '"', 0xEF, 0xBF, 0xBE, '"', ']'};
    static const uint8_t raw_b7[] = {'[', '"', 0xB7, '"', ']'};
    static const uint8_t raw_bf[] = {'[', '"', 0xBF, '"', ']'};
    static const char *const numbers[] = {
        "0", "-0", "01", "1.", "1e", "1e+", "1e309",
        "12345678901234567890", "-123456789012345678901234567890",
        "[0,-1,1.5,1e10,1E-10]", "\"\\uD834\"",
    };
    static const uint8_t trunc_utf8[] = {'[', '"', 0xC2, '"', ']'};
    size_t i;
    char name[64];

    for (i = 0; i < sizeof scalars / sizeof scalars[0]; i++) {
        size_t n = strlen(scalars[i]);
        snprintf(name, sizeof name, "gen-%zu", i);
        if (check(name, (const uint8_t *)scalars[i], n, DEFAULT_MAX_INPUT,
                  DEFAULT_MAX_DEPTH, n, n))
            exit(1);
    }
    if (check("raw-fdd0", fdd0, sizeof fdd0, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, sizeof fdd0, sizeof fdd0))
        exit(1);
    if (check("raw-fffe", fffe, sizeof fffe, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, sizeof fffe, sizeof fffe))
        exit(1);
    if (check("raw-b7", raw_b7, sizeof raw_b7, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, sizeof raw_b7, sizeof raw_b7))
        exit(1);
    if (check("raw-bf", raw_bf, sizeof raw_bf, DEFAULT_MAX_INPUT,
              DEFAULT_MAX_DEPTH, sizeof raw_bf, sizeof raw_bf))
        exit(1);
    if (check("utf8-truncated", trunc_utf8, sizeof trunc_utf8,
              DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH, sizeof trunc_utf8,
              sizeof trunc_utf8))
        exit(1);
    for (i = 0; i < sizeof numbers / sizeof numbers[0]; i++) {
        size_t n = strlen(numbers[i]);
        snprintf(name, sizeof name, "num-%zu", i);
        if (check(name, (const uint8_t *)numbers[i], n, DEFAULT_MAX_INPUT,
                  DEFAULT_MAX_DEPTH, n, n))
            exit(1);
    }

    {
        /* depth 128 accepted and 129 refused at max_depth 128; 520 and 521 at
           max_depth 520. */
        static const uint64_t depths[] = {128, 129, 520, 521};
        size_t j;
        for (j = 0; j < sizeof depths / sizeof depths[0]; j++) {
            uint64_t D = depths[j];
            uint64_t n = 2 * D;
            uint64_t lim = D <= 129 ? 128 : 520;
            uint8_t *d = xmalloc((size_t)n);
            memset(d, '[', (size_t)D);
            memset(d + D, ']', (size_t)D);
            snprintf(name, sizeof name, "depth-%llu", (unsigned long long)D);
            if (check(name, d, n, DEFAULT_MAX_INPUT, lim, n, n))
                exit(1);
            free(d);
        }
    }

    {
        static const char doc[] = "[1,2,3]";
        uint64_t n = (uint64_t)(sizeof doc - 1);
        uint64_t half = n / 2;
        if (check("cap-half", (const uint8_t *)doc, n, DEFAULT_MAX_INPUT,
                  DEFAULT_MAX_DEPTH, n, half))
            exit(1);
        if (check("tokens-half", (const uint8_t *)doc, n, DEFAULT_MAX_INPUT,
                  DEFAULT_MAX_DEPTH, half, n))
            exit(1);
        if (check("cap-tokens-half", (const uint8_t *)doc, n,
                  DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH, half, half))
            exit(1);
        if (check("input-too-long", (const uint8_t *)doc, n, n - 1,
                  DEFAULT_MAX_DEPTH, n, n))
            exit(1);
    }
}

static void corpus_cases(const char *manifest) {
    FILE *f = fopen(manifest, "r");
    char *line = NULL;
    size_t linecap = 0;
    ssize_t len;

    if (!f) {
        fprintf(stderr, "diff: cannot open manifest %s\n", manifest);
        exit(2);
    }
    while ((len = getline(&line, &linecap, f)) != -1) {
        uint8_t *d;
        uint64_t n;
        FILE *g;
        long size;
        size_t got;

        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r'))
            line[--len] = '\0';
        if (len == 0) continue;
        g = fopen(line, "rb");
        if (!g) {
            fprintf(stderr, "diff: cannot open %s\n", line);
            exit(2);
        }
        if (fseek(g, 0, SEEK_END) != 0 || (size = ftell(g)) < 0 ||
            fseek(g, 0, SEEK_SET) != 0) {
            fprintf(stderr, "diff: cannot size %s\n", line);
            exit(2);
        }
        n = (uint64_t)size;
        d = xmalloc((size_t)n);
        got = fread(d, 1, (size_t)n, g);
        fclose(g);
        if (got != (size_t)n) {
            fprintf(stderr, "diff: short read %s\n", line);
            exit(2);
        }
        if (check(line, d, n, DEFAULT_MAX_INPUT, DEFAULT_MAX_DEPTH,
                  DEFAULT_MAX_TOKENS, n))
            exit(1);
        free(d);
    }
    free(line);
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: diff_driver <corpus-manifest>\n");
        return 2;
    }
    corpus_cases(argv[1]);
    suite_shapes();
    length_cases();
    escape_offset_cases();
    generated_cases();
    printf("documents=%llu divergences=0\n", (unsigned long long)documents);
    return 0;
}
