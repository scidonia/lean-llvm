/* capture.c -- the producer's staging fixture and record pins.

   One document in, the producer's own staging stream and record words out.  The
   staging stream is the pair the walk consumes: the entry positions `ep` with
   their counted length, the escape positions `xp` with theirs, and the
   noncharacter prefilter's answer.  `tape_flat.c` hands them to the hook below
   when the translation unit is built with `FLAT_DUMP_IR`; the hook is the only
   thing that macro adds.

   Both entries the ABI exposes are captured.  `leanllvm_json_tape_flat` is the
   certified producer: it builds the escape list and validates every token.  The
   delivery entry `leanllvm_json_tape_flat_delivery` has the same staging and the
   same record shape, withholds the body and number-lexeme checks, and skips the
   escape list (the materialiser makes those checks), so its dump has no `xp` and
   its acceptance is wider.  The capture is what the pins in
   `LeanLLVM/JSON/Refinement/JsonTapeProducer.lean` are read from; `capture.sh`
   rebuilds it and prints the same text.

   Usage: capture fixture.json [more.json ...] */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_flat.h"
#include "tape_native.h"

static int g_mode; /* 0 certified, 1 delivery */

void leanllvm_json_tape_flat_dump_ir(const uint8_t *doc, uint64_t n,
                                     const uint32_t *ep, uint64_t nep,
                                     const uint32_t *xp, uint64_t nxp,
                                     int any_hi, int has_xp) {
    const char *who = g_mode ? "delivery" : "certified";
    (void)doc;
    printf("ir %s n %llu anyhi %d\n", who, (unsigned long long)n, any_hi);
    printf("ir %s ep %llu", who, (unsigned long long)nep);
    for (uint64_t i = 0; i < nep; i++) printf(" %u", ep[i]);
    printf("\n");
    if (has_xp) {
        printf("ir %s xp %llu", who, (unsigned long long)nxp);
        for (uint64_t i = 0; i < nxp; i++) printf(" %u", xp[i]);
        printf("\n");
    }
}

static int load(const char *path, uint8_t **data, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    if (!f) { perror(path); return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { perror(path); fclose(f); return 0; }
    sz = ftell(f);
    if (sz < 0) { perror(path); fclose(f); return 0; }
    rewind(f);
    *n = (uint64_t)sz;
    *data = malloc(*n ? (size_t)*n : 1);
    if (!*data) { fclose(f); return 0; }
    if (*n && fread(*data, 1, (size_t)*n, f) != (size_t)*n) {
        perror(path); free(*data); fclose(f); return 0;
    }
    fclose(f);
    return 1;
}

static void print_head(const char *who, const tape_outcome *o) {
    printf("%s head %llu %llu %llu %llu %llu %llu\n", who,
           (unsigned long long)o->status, (unsigned long long)o->reason,
           (unsigned long long)o->offset, (unsigned long long)o->count,
           (unsigned long long)o->found, (unsigned long long)o->lit);
}

static void print_rec(const char *who, const uint64_t *rec, uint64_t count) {
    printf("%s rec %llu", who, (unsigned long long)count);
    for (uint64_t i = 0; i < count; i++)
        printf(" 0x%016llx", (unsigned long long)rec[i]);
    printf("\n");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: capture FILE...\n");
        return 2;
    }
    for (int a = 1; a < argc; a++) {
        uint8_t *data;
        uint64_t n, cap = 2 * 1048576 + 64;
        uint64_t *rec;
        tape_outcome oc, od;
        if (!load(argv[a], &data, &n)) return 2;
        rec = malloc((size_t)cap * sizeof(uint64_t));
        if (!rec) return 2;
        printf("== %s\n", argv[a]);
        printf("n %llu\n", (unsigned long long)n);

        g_mode = 0;
        memset(rec, 0xAA, (size_t)cap * sizeof(uint64_t));
        memset(&oc, 0, sizeof oc);
        leanllvm_json_tape_flat(data, n, 1048576u, 128u, 1048576u, rec, n, &oc);
        print_head("certified", &oc);
        print_rec("certified", rec, oc.status == TAPE_STATUS_OK ? oc.count : 0);

        g_mode = 1;
        memset(rec, 0xBB, (size_t)cap * sizeof(uint64_t));
        memset(&od, 0, sizeof od);
        leanllvm_json_tape_flat_delivery(data, n, 1048576u, 128u, 1048576u,
                                         rec, n, &od);
        print_head("delivery", &od);
        print_rec("delivery", rec, od.status == TAPE_STATUS_OK ? od.count : 0);

        free(rec);
        free(data);
    }
    return 0;
}
