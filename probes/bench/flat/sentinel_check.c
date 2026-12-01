/* sentinel_check.c -- the flat walk's end-of-input reads under
   AddressSanitizer.

   Each document is copied into a heap block of exactly its own length, so any
   load at `doc[n]` is a heap-buffer-overflow rather than a read of slack.  The
   walk is built at `FLAT_PADDED_BASE=0` (the shipped arm) and must refuse each
   truncated document without touching that byte.

   Usage: sentinel_check FILE...          each FILE must be refused
          sentinel_check --accept FILE    FILE must be accepted
          sentinel_check --read-past FILE a deliberate past-end load, for the
                                          detector's own control

   One line per document on success; a failure names the document and exits 1.
   The `--read-past` form cannot return on a working sanitizer. */

#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_flat.h"

/* A heap block of exactly `n` bytes, so the sanitizer places its redzone at
   `data[n]`.  The fallback one-byte allocation keeps `malloc(0)` out of the
   picture for a document that is empty; none of the counterexamples is. */
static int load_exact(const char *path, uint8_t **data, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    if (!f) { perror(path); return 0; }
    if (fseek(f, 0, SEEK_END) != 0) { perror(path); fclose(f); return 0; }
    sz = ftell(f);
    if (sz < 0) { perror(path); fclose(f); return 0; }
    rewind(f);
    *n = (uint64_t)sz;
    *data = malloc(*n ? (size_t)*n : 1u);
    if (!*data) { fclose(f); return 0; }
    if (*n && fread(*data, 1, (size_t)*n, f) != (size_t)*n) {
        fprintf(stderr, "%s: short read\n", path);
        fclose(f);
        return 0;
    }
    fclose(f);
    return 1;
}

int main(int argc, char **argv) {
    int accept = 0, read_past = 0, want_reason = -1;
    int base = 1;
    int bad = 0;
    while (base < argc && argv[base][0] == '-') {
        if (strcmp(argv[base], "--accept") == 0) {
            accept = 1;
            base++;
        } else if (strcmp(argv[base], "--read-past") == 0) {
            read_past = 1;
            base++;
        } else if (strcmp(argv[base], "--reason") == 0 && base + 1 < argc) {
            want_reason = atoi(argv[base + 1]);
            base += 2;
        } else {
            break;
        }
    }
    if (base >= argc) {
        fprintf(stderr,
                "usage: sentinel_check [--accept|--read-past] "
                "[--reason N] FILE...\n");
        return 2;
    }
    for (int i = base; i < argc; i++) {
        uint8_t *data;
        uint64_t n;
        uint64_t *rec;
        tape_outcome o;
        if (!load_exact(argv[i], &data, &n)) { bad++; continue; }
        if (read_past) {
            /* The control: byte `n` is the walk's old sentinel index. */
            volatile uint8_t sink = data[n];
            (void)sink;
            free(data);
            printf("read-past returned for %s (the sanitizer is off)\n",
                   argv[i]);
            bad++;
            continue;
        }
        rec = malloc((size_t)(n ? n : 1u) * sizeof *rec);
        if (!rec) { free(data); return 2; }
        leanllvm_json_tape_flat(data, n, 1u << 20, 128u, 1u << 20, rec, n, &o);
        free(rec);
        free(data);
        if (accept) {
            if (o.status != TAPE_STATUS_OK) {
                printf("FAIL %s accepted expected, status=%llu offset=%llu\n",
                       argv[i], (unsigned long long)o.status,
                       (unsigned long long)o.offset);
                bad++;
            } else {
                printf("accept %s count=%llu\n", argv[i],
                       (unsigned long long)o.count);
            }
        } else {
            if (o.status == TAPE_STATUS_OK) {
                printf("FAIL %s refused expected, status=OK count=%llu\n",
                       argv[i], (unsigned long long)o.count);
                bad++;
            } else if (want_reason >= 0 && (int)o.reason != want_reason) {
                printf("FAIL %s reason=%llu expected=%d offset=%llu\n",
                       argv[i], (unsigned long long)o.reason, want_reason,
                       (unsigned long long)o.offset);
                bad++;
            } else {
                printf("refuse %s status=%llu reason=%llu offset=%llu\n",
                       argv[i], (unsigned long long)o.status,
                       (unsigned long long)o.reason,
                       (unsigned long long)o.offset);
            }
        }
    }
    return bad ? 1 : 0;
}
