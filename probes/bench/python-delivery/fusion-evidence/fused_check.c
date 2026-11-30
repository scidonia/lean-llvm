/* fused_check.c -- is the fused producer's tape the staged producer's tape?

   Both delivery entries are compiled from the same staging and walk text and
   differ only in where the walk's entry positions come from.  This checker
   runs them on the same bytes and compares everything a caller can observe:
   the outcome words, the record count, every record word, and the arena.
   Any difference is a divergence, including one that only appears on a
   refusal path the corpus does not name.

   Two modes:
     fused_check file...        compare each file
     fused_check -fuzz N SEED F compare N mutations of F

   The mutation set is aimed at the grammar: byte replacement, deletion,
   insertion, and truncation, so the refusal paths (unexpected byte, expected
   comma or colon, bad literal, bad number, trailing data, unterminated
   string) are reached, not just the UTF-8 and escape gates the corpus covers.

   Build (on the measurement host, beside the extension's objects):
     clang -O2 -std=gnu11 -I <src>/kernel/json fused_check.c \
       <build>/libdeliver_tape.a <build>/libnative_tape.a -o fused_check
   The two archives are the ones build.sh writes; the certified entry is not
   needed here and is not called. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_deliver.h"
#include "tape_native.h"

extern uint64_t leanllvm_json_tape_deliver_fused(
    const uint8_t *data, uint64_t n, uint64_t max_input, uint64_t max_depth,
    uint64_t max_tokens, uint64_t *rec, uint64_t cap, uint8_t *arena,
    uint64_t arena_cap, uint64_t *arena_used, tape_outcome *out);

#define MAX_INPUT  (1ULL << 20)
#define MAX_DEPTH  128ULL
#define MAX_TOKENS (1ULL << 20)

typedef struct {
    uint64_t *rec;
    uint8_t *arena;
    uint64_t arena_used;
    tape_outcome o;
} Run;

static int run(Run *r, const uint8_t *d, uint64_t n, int fused) {
    uint64_t cap = (n ? 2 * n : 2);
    uint64_t acap = n + 64;
    r->rec = (uint64_t *)malloc(cap * sizeof(uint64_t));
    r->arena = (uint8_t *)malloc(acap ? acap : 1);
    r->arena_used = 0;
    if (!r->rec || !r->arena) {
        fprintf(stderr, "fused_check: out of memory\n");
        exit(2);
    }
    memset(&r->o, 0, sizeof r->o);
    if (fused)
        leanllvm_json_tape_deliver_fused(d, n, MAX_INPUT, MAX_DEPTH,
                                         MAX_TOKENS, r->rec, cap, r->arena,
                                         acap, &r->arena_used, &r->o);
    else
        leanllvm_json_tape_deliver(d, n, MAX_INPUT, MAX_DEPTH, MAX_TOKENS,
                                   r->rec, cap, r->arena, acap,
                                   &r->arena_used, &r->o);
    return 0;
}

static void free_run(Run *r) {
    free(r->rec);
    free(r->arena);
}

/* 0 equal, 1 different.  Prints the first difference. */
static int compare(const uint8_t *d, uint64_t n, const char *what) {
    Run a, b;
    int bad = 0;
    run(&a, d, n, 0);
    run(&b, d, n, 1);
    if (a.o.status != b.o.status || a.o.reason != b.o.reason ||
        a.o.found != b.o.found || a.o.lit != b.o.lit ||
        a.o.offset != b.o.offset) {
        printf("DIFF %s n=%llu outcome staged=%llu/%llu/%llu/%llu/%llu "
               "fused=%llu/%llu/%llu/%llu/%llu\n",
               what, (unsigned long long)n,
               (unsigned long long)a.o.status, (unsigned long long)a.o.reason,
               (unsigned long long)a.o.found, (unsigned long long)a.o.lit,
               (unsigned long long)a.o.offset,
               (unsigned long long)b.o.status, (unsigned long long)b.o.reason,
               (unsigned long long)b.o.found, (unsigned long long)b.o.lit,
               (unsigned long long)b.o.offset);
        bad = 1;
        goto out;
    }
    if (a.o.count != b.o.count) {
        printf("DIFF %s count staged=%llu fused=%llu\n", what,
               (unsigned long long)a.o.count, (unsigned long long)b.o.count);
        bad = 1;
        goto out;
    }
    if (a.o.status == TAPE_STATUS_OK) {
        uint64_t i;
        for (i = 0; i < a.o.count; i++) {
            if (a.rec[i] != b.rec[i]) {
                printf("DIFF %s record %llu staged=%016llx fused=%016llx\n",
                       what, (unsigned long long)i,
                       (unsigned long long)a.rec[i],
                       (unsigned long long)b.rec[i]);
                bad = 1;
                goto out;
            }
        }
    }
    if (a.arena_used != b.arena_used) {
        printf("DIFF %s arena_used staged=%llu fused=%llu\n", what,
               (unsigned long long)a.arena_used,
               (unsigned long long)b.arena_used);
        bad = 1;
        goto out;
    }
    if (a.arena_used && memcmp(a.arena, b.arena, (size_t)a.arena_used)) {
        printf("DIFF %s arena bytes differ (n=%llu)\n", what,
               (unsigned long long)n);
        bad = 1;
    }
out:
    free_run(&a);
    free_run(&b);
    return bad;
}

static uint64_t rng_state;

static uint64_t rng(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

/* Bytes a mutation draws from: JSON's own grammar and its near misses. */
static const uint8_t alphabet[] =
    "{}[],:\"\\ \t\n\r0123456789.-+eEtrufalsn\x00\x01\x1f\x7f\x80\xc3\xa9\xf0";

static int fuzz(uint64_t count, uint64_t seed, const uint8_t *base,
                uint64_t n, const char *name) {
    uint8_t *buf = (uint8_t *)malloc(n + 16);
    uint64_t i;
    int bad = 0;
    if (!buf) return 2;
    rng_state = seed ? seed : 1;
    for (i = 0; i < count; i++) {
        uint64_t m = n, ops, j;
        memcpy(buf, base, (size_t)n);
        ops = 1 + rng() % 4;
        for (j = 0; j < ops; j++) {
            uint64_t pick = rng() % 5;
            uint64_t at = m ? rng() % m : 0;
            uint8_t ch = alphabet[rng() % (sizeof alphabet - 1)];
            if (pick == 0 && m) {
                buf[at] = ch;                 /* replace */
            } else if (pick == 1 && m) {
                memmove(buf + at, buf + at + 1, (size_t)(m - at - 1));
                m--;                          /* delete */
            } else if (pick == 2 && m < n + 1) {
                memmove(buf + at + 1, buf + at, (size_t)(m - at));
                buf[at] = ch;
                m++;                          /* insert */
            } else if (pick == 3) {
                m = at;                       /* truncate */
            } else if (m) {
                buf[at] = (uint8_t)(rng() & 0xFF);  /* arbitrary byte */
            }
        }
        /* The caller owns the byte at `n`: PyBytes always terminates its
           buffer, and the walk reads the sentinel's byte there.  A checker
           that left it uninitialised would compare two different documents. */
        memset(buf + m, 0, 8);
        {
            char label[128];
            snprintf(label, sizeof label, "%s mut %llu", name,
                     (unsigned long long)i);
            if (compare(buf, m, label)) bad = 1;
        }
        if (bad) break;
    }
    free(buf);
    return bad;
}

int main(int argc, char **argv) {
    if (argc >= 5 && strcmp(argv[1], "-fuzz") == 0) {
        uint64_t count = strtoull(argv[2], NULL, 10);
        uint64_t seed = strtoull(argv[3], NULL, 10);
        FILE *f = fopen(argv[4], "rb");
        uint8_t *buf;
        long sz;
        int rc;
        if (!f) {
            fprintf(stderr, "fused_check: cannot open %s\n", argv[4]);
            return 2;
        }
        fseek(f, 0, SEEK_END);
        sz = ftell(f);
        fseek(f, 0, SEEK_SET);
        buf = (uint8_t *)malloc((size_t)sz + 8);
        if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
            fprintf(stderr, "fused_check: cannot read %s\n", argv[4]);
            return 2;
        }
        fclose(f);
        memset(buf + sz, 0, 8);
        rc = fuzz(count, seed, buf, (uint64_t)sz, argv[4]);
        free(buf);
        if (rc) return 1;
        printf("fuzz: %llu mutations of %s agree\n",
               (unsigned long long)count, argv[4]);
        return 0;
    }
    {
        int i, bad = 0;
        for (i = 1; i < argc; i++) {
            FILE *f = fopen(argv[i], "rb");
            uint8_t *buf;
            long sz;
            if (!f) {
                fprintf(stderr, "fused_check: cannot open %s\n", argv[i]);
                return 2;
            }
            fseek(f, 0, SEEK_END);
            sz = ftell(f);
            fseek(f, 0, SEEK_SET);
            buf = (uint8_t *)malloc((size_t)sz + 8);
            if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
                fprintf(stderr, "fused_check: cannot read %s\n", argv[i]);
                return 2;
            }
            fclose(f);
            memset(buf + sz, 0, 8);
            if (compare(buf, (uint64_t)sz, argv[i])) bad = 1;
            free(buf);
        }
        if (bad) return 1;
        printf("files: %d agree\n", argc - 1);
        return 0;
    }
}
