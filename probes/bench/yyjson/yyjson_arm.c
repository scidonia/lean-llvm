/* yyjson_arm.c -- yyjson's structural summary over its immutable DOM.

   The summary contract is LeanLLVM/JSON/StructuralSummary.lean at 030fa47:
   document order, pre-order, one tag per event, object keys included.  Object
   members emit the key tag between the object's open and the member's value;
   strings are keys only in that position.  Tag bytes:

       '{' 0x7B   '}' 0x7D   '[' 0x5B   ']' 0x5D   'k' 0x6B
       '"' 0x22   '#' 0x23   't' 0x74   'f' 0x66   'n' 0x6E

   FNV-1a 64: h = (h ^ tag) * 0x100000001b3, seed 0xcbf29ce484222325.
   `count` is the number of emitted tags, containers included twice.

   Timed rows, all from an input buffer read before the clock:
     parse       yyjson_read only; doc freed after the clock
     digest      yyjson_read + the walk; doc freed after the clock
     full        yyjson_read + the walk + yyjson_doc_free; all inside the clock
   Reuse policy: none.  Every call uses yyjson's default allocator and frees
   its document before the next measured call.

   Usage:
     yyjson_arm --self-test
     yyjson_arm --corpus DIR --manifest FILE [--reps N] [--warmup N]
                [--cpu N] [--verify-only] [--out FILE]
     yyjson_arm --file PATH [--no-manifest]

   Manifest: TSV/CSV with a header, a JSON array of objects, an object with a
   "documents"/"files"/"rows" array, or JSONL.  Recognised names are
   file|name|document, bytes|size|byte_count, sha256|hash,
   count|tags|tag_count|tokens, digest.  `file` is joined to --corpus.
   A document whose bytes or sha256 disagree with the manifest stops the run.
   A parse failure, a count mismatch or a digest mismatch stops the run: a
   mismatch means an arm read a different document or a different grammar. */

#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L

#include "yyjson.h"

#include <errno.h>
#include <inttypes.h>
#include <sched.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ------------------------------------------------------------------------ */
/* The contract                                                             */

#define TAG_OBJ_OPEN  0x7B
#define TAG_OBJ_CLOSE 0x7D
#define TAG_ARR_OPEN  0x5B
#define TAG_ARR_CLOSE 0x5D
#define TAG_KEY       0x6B
#define TAG_STRING    0x22
#define TAG_NUMBER    0x23
#define TAG_TRUE      0x74
#define TAG_FALSE     0x66
#define TAG_NULL      0x6E

#define FNV_SEED  0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

#define DEPTH_LIMIT 128u

#ifndef YYJSON_ARM_TARBALL_SHA256
#define YYJSON_ARM_TARBALL_SHA256 "unknown"
#endif

typedef struct {
    uint64_t digest;
    uint64_t count;
    uint64_t sink;
} Summary;

static inline void push_tag(Summary *s, uint8_t tag) {
    s->digest = (s->digest ^ (uint64_t)tag) * FNV_PRIME;
    s->count += 1;
}

static volatile uint64_t g_sink;

/* Returns 0 on success, -1 on an unreadable value, -2 on depth overflow. */
static int walk_value(const yyjson_val *val, unsigned remaining, Summary *out) {
    if (!val) return -1;
    if (remaining == 0) return -2;

    if (yyjson_is_obj(val)) {
        yyjson_obj_iter iter;
        yyjson_val *key;
        push_tag(out, TAG_OBJ_OPEN);
        yyjson_obj_iter_init(val, &iter);
        while ((key = yyjson_obj_iter_next(&iter)) != NULL) {
            const char *k = yyjson_get_str(key);
            size_t n = yyjson_get_len(key);
            if (k && n) out->sink += (unsigned char)k[0];
            out->sink += (uint64_t)n;
            push_tag(out, TAG_KEY);
            yyjson_val *child = yyjson_obj_iter_get_val(key);
            int rc = walk_value(child, remaining - 1, out);
            if (rc != 0) return rc;
        }
        push_tag(out, TAG_OBJ_CLOSE);
        return 0;
    }

    if (yyjson_is_arr(val)) {
        yyjson_arr_iter iter;
        yyjson_val *child;
        push_tag(out, TAG_ARR_OPEN);
        yyjson_arr_iter_init(val, &iter);
        while ((child = yyjson_arr_iter_next(&iter)) != NULL) {
            int rc = walk_value(child, remaining - 1, out);
            if (rc != 0) return rc;
        }
        push_tag(out, TAG_ARR_CLOSE);
        return 0;
    }

    if (yyjson_is_str(val)) {
        const char *s = yyjson_get_str(val);
        size_t n = yyjson_get_len(val);
        if (s && n) out->sink += (unsigned char)s[0];
        out->sink += (uint64_t)n;
        push_tag(out, TAG_STRING);
        return 0;
    }

    if (yyjson_is_bool(val)) {
        push_tag(out, yyjson_get_bool(val) ? TAG_TRUE : TAG_FALSE);
        return 0;
    }

    if (yyjson_is_null(val)) {
        push_tag(out, TAG_NULL);
        return 0;
    }

    if (yyjson_is_num(val)) {
        push_tag(out, TAG_NUMBER);
        return 0;
    }

    return -1;
}

/* ------------------------------------------------------------------------ */
/* Small helpers                                                            */

static void die(int code, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fputs("yyjson-arm: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(code);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) die(2, "clock_gettime: %s", strerror(errno));
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

typedef struct {
    uint64_t min, p25, median, p75;
} Stats;

static Stats stats_of(uint64_t *values, size_t n) {
    Stats s;
    if (n == 0) { s.min = s.p25 = s.median = s.p75 = 0; return s; }
    qsort(values, n, sizeof *values, cmp_u64);
    s.min = values[0];
    s.p25 = values[(n - 1) / 4];
    s.median = values[n / 2];
    s.p75 = values[(3 * (n - 1)) / 4];
    return s;
}

static bool ci_equal(const char *a, size_t alen, const char *b) {
    size_t blen = strlen(b);
    if (alen != blen) return false;
    for (size_t i = 0; i < alen; i++) {
        unsigned char x = (unsigned char)a[i], y = (unsigned char)b[i];
        if (x >= 'A' && x <= 'Z') x = (unsigned char)(x - 'A' + 'a');
        if (y >= 'A' && y <= 'Z') y = (unsigned char)(y - 'A' + 'a');
        if (x != y) return false;
    }
    return true;
}

static char *trim_in_place(char *s) {
    while (*s == ' ' || *s == '\t' || *s == '\r' || *s == '\n') s++;
    char *end = s + strlen(s);
    while (end > s && (end[-1] == ' ' || end[-1] == '\t' || end[-1] == '\r' || end[-1] == '\n')) end--;
    *end = '\0';
    return s;
}

static uint8_t *read_file(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (!f) die(2, "open %s: %s", path, strerror(errno));
    if (fseek(f, 0, SEEK_END) != 0) die(2, "seek %s: %s", path, strerror(errno));
    long end = ftell(f);
    if (end < 0) die(2, "tell %s: %s", path, strerror(errno));
    if (fseek(f, 0, SEEK_SET) != 0) die(2, "seek %s: %s", path, strerror(errno));
    size_t len = (size_t)end;
    uint8_t *buf = malloc(len ? len : 1);
    if (!buf) die(2, "malloc %zu: out of memory", len);
    size_t got = len ? fread(buf, 1, len, f) : 0;
    if (got != len) die(2, "read %s: %s", path, feof(f) ? "short read" : strerror(errno));
    fclose(f);
    *len_out = len;
    return buf;
}

/* ------------------------------------------------------------------------ */
/* SHA-256, for manifest verification                                       */

typedef struct {
    uint32_t h[8];
    uint64_t total;
    uint8_t buf[64];
    size_t used;
} Sha256;

static uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

static const uint32_t sha_k[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
    0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

static void sha_block(Sha256 *s, const uint8_t *p) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)p[4 * i] << 24) | ((uint32_t)p[4 * i + 1] << 16) |
               ((uint32_t)p[4 * i + 2] << 8) | (uint32_t)p[4 * i + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = s->h[0], b = s->h[1], c = s->h[2], d = s->h[3];
    uint32_t e = s->h[4], f = s->h[5], g = s->h[6], h = s->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ (~e & g);
        uint32_t t1 = h + s1 + ch + sha_k[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    s->h[0] += a; s->h[1] += b; s->h[2] += c; s->h[3] += d;
    s->h[4] += e; s->h[5] += f; s->h[6] += g; s->h[7] += h;
}

static void sha_init(Sha256 *s) {
    s->h[0] = 0x6a09e667; s->h[1] = 0xbb67ae85; s->h[2] = 0x3c6ef372; s->h[3] = 0xa54ff53a;
    s->h[4] = 0x510e527f; s->h[5] = 0x9b05688c; s->h[6] = 0x1f83d9ab; s->h[7] = 0x5be0cd19;
    s->total = 0; s->used = 0;
}

static void sha_update(Sha256 *s, const uint8_t *p, size_t n) {
    s->total += n;
    if (s->used) {
        size_t take = 64 - s->used;
        if (take > n) take = n;
        memcpy(s->buf + s->used, p, take);
        s->used += take; p += take; n -= take;
        if (s->used == 64) { sha_block(s, s->buf); s->used = 0; }
    }
    while (n >= 64) { sha_block(s, p); p += 64; n -= 64; }
    if (n) { memcpy(s->buf, p, n); s->used = n; }
}

static void sha_final(Sha256 *s, uint8_t out[32]) {
    uint64_t bits = s->total * 8;
    uint8_t pad = 0x80;
    sha_update(s, &pad, 1);
    uint8_t zero = 0;
    while (s->used != 56) sha_update(s, &zero, 1);
    uint8_t lenbuf[8];
    for (int i = 0; i < 8; i++) lenbuf[i] = (uint8_t)(bits >> (56 - 8 * i));
    sha_update(s, lenbuf, 8);
    for (int i = 0; i < 8; i++) {
        out[4 * i] = (uint8_t)(s->h[i] >> 24);
        out[4 * i + 1] = (uint8_t)(s->h[i] >> 16);
        out[4 * i + 2] = (uint8_t)(s->h[i] >> 8);
        out[4 * i + 3] = (uint8_t)s->h[i];
    }
}

static void sha256_hex(const uint8_t *data, size_t len, char hex[65]) {
    Sha256 s;
    uint8_t out[32];
    sha_init(&s);
    sha_update(&s, data, len);
    sha_final(&s, out);
    static const char digits[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        hex[2 * i] = digits[out[i] >> 4];
        hex[2 * i + 1] = digits[out[i] & 15];
    }
    hex[64] = '\0';
}

/* ------------------------------------------------------------------------ */
/* Manifest                                                                 */

typedef struct {
    char *file;
    uint64_t bytes;
    char sha256[65];
    int has_sha256;
    uint64_t count;
    int has_count;
    uint64_t digest;
    int has_digest;
} Row;

typedef struct {
    Row *rows;
    size_t n, cap;
} Rows;

static void rows_push(Rows *rs, Row row) {
    if (rs->n == rs->cap) {
        rs->cap = rs->cap ? rs->cap * 2 : 32;
        rs->rows = realloc(rs->rows, rs->cap * sizeof *rs->rows);
        if (!rs->rows) die(2, "manifest: out of memory");
    }
    rs->rows[rs->n++] = row;
}

static int alias_is(const char *key, size_t klen, const char *const *aliases, size_t n) {
    for (size_t i = 0; i < n; i++) if (ci_equal(key, klen, aliases[i])) return 1;
    return 0;
}

static const char *const kFileAliases[] = {"file", "name", "document"};
static const char *const kBytesAliases[] = {"bytes", "size", "byte_count"};
static const char *const kShaAliases[] = {"sha256", "hash"};
static const char *const kCountAliases[] = {"count", "tags", "tag_count", "tokens"};
static const char *const kDigestAliases[] = {"digest"};

static int json_val_is_alias(yyjson_val *key, const char *const *aliases, size_t n) {
    if (!yyjson_is_str(key)) return 0;
    return alias_is(yyjson_get_str(key), yyjson_get_len(key), aliases, n);
}

static yyjson_val *json_get_alias(yyjson_val *obj, const char *const *aliases, size_t n) {
    yyjson_obj_iter it;
    yyjson_val *key;
    if (!yyjson_is_obj(obj)) return NULL;
    yyjson_obj_iter_init(obj, &it);
    while ((key = yyjson_obj_iter_next(&it)) != NULL) {
        if (json_val_is_alias(key, aliases, n)) return yyjson_obj_iter_get_val(key);
    }
    return NULL;
}

static int json_uint(yyjson_val *v, uint64_t *out) {
    if (!v) return 0;
    if (yyjson_is_uint(v)) { *out = yyjson_get_uint(v); return 1; }
    if (yyjson_is_sint(v) && yyjson_get_sint(v) >= 0) { *out = (uint64_t)yyjson_get_sint(v); return 1; }
    if (yyjson_is_str(v)) {
        char *end = NULL;
        errno = 0;
        unsigned long long x = strtoull(yyjson_get_str(v), &end, 0);
        if (errno == 0 && end && *end == '\0') { *out = (uint64_t)x; return 1; }
    }
    return 0;
}

/* Corpus manifests write the digest as 16 lowercase hex digits without a
   prefix; a "0x" prefix is also accepted. */
static int json_hex(yyjson_val *v, uint64_t *out) {
    if (!v) return 0;
    if (yyjson_is_uint(v)) { *out = yyjson_get_uint(v); return 1; }
    if (!yyjson_is_str(v)) return 0;
    const char *s = yyjson_get_str(v);
    int base = (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) ? 0 : 16;
    char *end = NULL;
    errno = 0;
    unsigned long long x = strtoull(s, &end, base);
    if (errno == 0 && end && *end == '\0') { *out = (uint64_t)x; return 1; }
    return 0;
}

static int row_from_json(yyjson_val *obj, Row *r) {
    memset(r, 0, sizeof *r);
    yyjson_val *file = json_get_alias(obj, kFileAliases, 3);
    yyjson_val *bytes = json_get_alias(obj, kBytesAliases, 3);
    yyjson_val *sha = json_get_alias(obj, kShaAliases, 2);
    yyjson_val *count = json_get_alias(obj, kCountAliases, 4);
    yyjson_val *digest = json_get_alias(obj, kDigestAliases, 1);
    if (!yyjson_is_str(file) || !sha || !yyjson_is_str(sha)) return 0;
    r->file = strdup(yyjson_get_str(file));
    if (!r->file) die(2, "manifest: out of memory");
    if (!json_uint(bytes, &r->bytes)) return 0;
    const char *sh = yyjson_get_str(sha);
    if (strlen(sh) != 64) return 0;
    memcpy(r->sha256, sh, 65);
    r->has_sha256 = 1;
    if (count) {
        if (!json_uint(count, &r->count)) return 0;
        r->has_count = 1;
    }
    if (digest) {
        if (!json_hex(digest, &r->digest)) return 0;
        r->has_digest = 1;
    }
    return 1;
}

static void rows_from_json_array(yyjson_val *arr, Rows *out, const char *path) {
    size_t idx, max;
    yyjson_val *item;
    if (!yyjson_is_arr(arr)) die(2, "%s: manifest JSON is not an array", path);
    yyjson_arr_foreach(arr, idx, max, item) {
        Row row;
        if (!row_from_json(item, &row)) die(2, "%s: manifest row %zu lacks file/bytes/sha256", path, idx);
        rows_push(out, row);
    }
}

static void parse_manifest_json(const char *path, const char *json, Rows *out) {
    yyjson_read_err err;
    yyjson_doc *doc = yyjson_read_opts((char *)(void *)json, strlen(json), YYJSON_READ_NOFLAG, NULL, &err);
    if (!doc) die(2, "%s: manifest is not valid JSON at byte %zu: %s", path, err.pos, err.msg);
    yyjson_val *root = yyjson_doc_get_root(doc);
    if (yyjson_is_arr(root)) {
        rows_from_json_array(root, out, path);
    } else if (yyjson_is_obj(root)) {
        static const char *const containers[] = {"documents", "files", "rows", "manifest", "entries"};
        yyjson_val *arr = NULL;
        for (size_t i = 0; i < sizeof containers / sizeof *containers && !arr; i++) {
            arr = yyjson_obj_get(root, containers[i]);
        }
        if (arr) rows_from_json_array(arr, out, path);
        else {
            Row row;
            if (!row_from_json(root, &row)) die(2, "%s: manifest object lacks file/bytes/sha256", path);
            rows_push(out, row);
        }
    } else {
        die(2, "%s: manifest JSON root is neither array nor object", path);
    }
    yyjson_doc_free(doc);
}

static void parse_manifest_jsonl(const char *path, char *text, Rows *out) {
    char *save = NULL;
    size_t lineno = 0;
    for (char *line = strtok_r(text, "\n", &save); line; line = strtok_r(NULL, "\n", &save)) {
        lineno++;
        char *p = trim_in_place(line);
        if (*p == '\0' || *p == '#') continue;
        yyjson_read_err err;
        yyjson_doc *doc = yyjson_read_opts(p, strlen(p), YYJSON_READ_NOFLAG, NULL, &err);
        if (!doc) die(2, "%s:%zu: invalid JSON: %s", path, lineno, err.msg);
        Row row;
        if (!row_from_json(yyjson_doc_get_root(doc), &row))
            die(2, "%s:%zu: row lacks file/bytes/sha256", path, lineno);
        rows_push(out, row);
        yyjson_doc_free(doc);
    }
}

static void parse_manifest_table(const char *path, char *text, Rows *out) {
    char *save = NULL;
    char *line = strtok_r(text, "\n", &save);
    if (!line) die(2, "%s: empty manifest", path);
    char *header = trim_in_place(line);
    char delim = strchr(header, '\t') ? '\t' : ',';
    int idx_file = -1, idx_bytes = -1, idx_sha = -1, idx_count = -1, idx_digest = -1;
    int col = 0;
    char *field_save = NULL;
    for (char *f = strtok_r(header, delim == '\t' ? "\t" : ",", &field_save); f;
         f = strtok_r(NULL, delim == '\t' ? "\t" : ",", &field_save), col++) {
        char *name = trim_in_place(f);
        if (alias_is(name, strlen(name), kFileAliases, 3)) idx_file = col;
        else if (alias_is(name, strlen(name), kBytesAliases, 3)) idx_bytes = col;
        else if (alias_is(name, strlen(name), kShaAliases, 2)) idx_sha = col;
        else if (alias_is(name, strlen(name), kCountAliases, 4)) idx_count = col;
        else if (alias_is(name, strlen(name), kDigestAliases, 1)) idx_digest = col;
    }
    if (idx_file < 0 || idx_bytes < 0 || idx_sha < 0)
        die(2, "%s: header needs file, bytes and sha256 columns", path);

    size_t lineno = 1;
    while ((line = strtok_r(NULL, "\n", &save)) != NULL) {
        lineno++;
        char *p = trim_in_place(line);
        if (*p == '\0' || *p == '#') continue;
        char *cols[64] = {0};
        int n = 0;
        char *cell_save = NULL;
        for (char *c = strtok_r(p, delim == '\t' ? "\t" : ",", &cell_save); c && n < 64;
             c = strtok_r(NULL, delim == '\t' ? "\t" : ",", &cell_save)) cols[n++] = c;
        if (n <= idx_file || n <= idx_bytes || n <= idx_sha)
            die(2, "%s:%zu: short row", path, lineno);
        Row row;
        memset(&row, 0, sizeof row);
        row.file = strdup(trim_in_place(cols[idx_file]));
        if (!row.file) die(2, "manifest: out of memory");
        char *end = NULL;
        errno = 0;
        row.bytes = strtoull(trim_in_place(cols[idx_bytes]), &end, 10);
        if (errno || !end || *end) die(2, "%s:%zu: bad bytes", path, lineno);
        const char *sh = trim_in_place(cols[idx_sha]);
        if (strlen(sh) != 64) die(2, "%s:%zu: bad sha256", path, lineno);
        memcpy(row.sha256, sh, 65);
        row.has_sha256 = 1;
        if (idx_count >= 0 && idx_count < n) {
            row.count = strtoull(trim_in_place(cols[idx_count]), &end, 0);
            if (errno || !end || *end) die(2, "%s:%zu: bad count", path, lineno);
            row.has_count = 1;
        }
        if (idx_digest >= 0 && idx_digest < n) {
            const char *dg = trim_in_place(cols[idx_digest]);
            int base = (dg[0] == '0' && (dg[1] == 'x' || dg[1] == 'X')) ? 0 : 16;
            errno = 0;
            row.digest = strtoull(dg, &end, base);
            if (errno || !end || *end) die(2, "%s:%zu: bad digest", path, lineno);
            row.has_digest = 1;
        }
        rows_push(out, row);
    }
}

static void parse_manifest(const char *path, Rows *out) {
    size_t len;
    uint8_t *buf = read_file(path, &len);
    char *text = malloc(len + 1);
    if (!text) die(2, "manifest: out of memory");
    memcpy(text, buf, len);
    text[len] = '\0';
    char *p = text;
    if (len >= 3 && (uint8_t)p[0] == 0xEF && (uint8_t)p[1] == 0xBB && (uint8_t)p[2] == 0xBF) p += 3;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;

    if (*p == '[') {
        parse_manifest_json(path, p, out);
    } else if (*p == '{') {
        /* One JSON object could be a JSONL's first row; try the whole file. */
        yyjson_read_err err;
        yyjson_doc *doc = yyjson_read_opts(text, strlen(text), YYJSON_READ_NOFLAG, NULL, &err);
        if (doc) {
            yyjson_val *root = yyjson_doc_get_root(doc);
            if (yyjson_is_arr(root)) rows_from_json_array(root, out, path);
            else {
                Row row;
                if (row_from_json(root, &row)) rows_push(out, row);
                else die(2, "%s: JSON manifest object lacks file/bytes/sha256", path);
            }
            yyjson_doc_free(doc);
        } else {
            char *copy = strdup(p);
            if (!copy) die(2, "manifest: out of memory");
            parse_manifest_jsonl(path, copy, out);
            free(copy);
        }
    } else {
        parse_manifest_table(path, p, out);
    }
    free(text);
    free(buf);
}

/* ------------------------------------------------------------------------ */
/* Corpus rows and timing                                                   */

typedef struct {
    const char *path;
    uint8_t *bytes;
    size_t len;
    char sha256[65];
} Document;

static Document load_document(const char *corpus, const Row *row) {
    Document d;
    memset(&d, 0, sizeof d);
    size_t need = strlen(corpus) + 1 + strlen(row->file) + 1;
    char *path = malloc(need);
    if (!path) die(2, "out of memory");
    if (row->file[0] == '/') snprintf(path, need, "%s", row->file);
    else snprintf(path, need, "%s/%s", corpus, row->file);
    d.path = path;
    d.bytes = read_file(path, &d.len);
    sha256_hex(d.bytes, d.len, d.sha256);
    if (d.len != row->bytes)
        die(1, "%s: bytes %zu != manifest %" PRIu64 " (wrong corpus)", path, d.len, row->bytes);
    if (row->has_sha256 && strcmp(d.sha256, row->sha256) != 0)
        die(1, "%s: sha256 %s != manifest %s (wrong corpus)", path, d.sha256, row->sha256);
    return d;
}

static void pin_cpu(int cpu) {
#ifdef __linux__
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    if (sched_setaffinity(0, sizeof set, &set) != 0)
        die(2, "--cpu %d: sched_setaffinity: %s", cpu, strerror(errno));
#else
    (void)cpu;
#endif
}

typedef struct {
    uint64_t digest;
    uint64_t count;
    uint64_t sink;
} Probe;

/* One untimed parse + walk, used for preflight and --verify-only. */
static int probe_document(const Document *d, Probe *out, char *why, size_t why_len) {
    yyjson_read_err err;
    memset(out, 0, sizeof *out);
    /* The measured entry refuses a leading UTF-8 BOM; the arm applies the same
       policy so acceptance agrees on which documents are documents. */
    if (d->len >= 3 && d->bytes[0] == 0xEF && d->bytes[1] == 0xBB && d->bytes[2] == 0xBF) {
        snprintf(why, why_len, "leading UTF-8 BOM");
        return -1;
    }
    yyjson_doc *doc = yyjson_read_opts((char *)(void *)d->bytes, d->len, YYJSON_READ_NOFLAG, NULL, &err);
    if (!doc) {
        snprintf(why, why_len, "parse failed at byte %zu: %s", err.pos, err.msg);
        return -1;
    }
    Summary s = {FNV_SEED, 0, 0};
    int rc = walk_value(yyjson_doc_get_root(doc), DEPTH_LIMIT, &s);
    yyjson_doc_free(doc);
    if (rc != 0) {
        if (rc == -2) snprintf(why, why_len, "depth exceeds %u", DEPTH_LIMIT);
        else snprintf(why, why_len, "unreadable value");
        return -1;
    }
    out->digest = s.digest;
    out->count = s.count;
    out->sink = s.sink;
    return 0;
}

static void run_document(const Document *d, const char *label, const Row *row, int reps, int warmup,
                         int timed, FILE *out_fp) {
    Probe expect;
    char why[256];
    if (probe_document(d, &expect, why, sizeof why) != 0)
        die(1, "%s: %s", d->path, why);
    if (row->has_count && row->count != expect.count)
        die(1, "%s: count %" PRIu64 " != manifest %" PRIu64, d->path, expect.count, row->count);
    if (row->has_digest && row->digest != expect.digest)
        die(1, "%s: digest 0x%016" PRIx64 " != manifest 0x%016" PRIx64,
            d->path, expect.digest, row->digest);
    g_sink = (g_sink ^ expect.digest) + expect.count;

    if (!timed) {
        fprintf(out_fp, "%s\t%zu\t%" PRIu64 "\t0x%016" PRIx64 "\n",
                label, d->len, expect.count, expect.digest);
        return;
    }

    for (int i = 0; i < warmup; i++) {
        yyjson_doc *doc = yyjson_read((const char *)d->bytes, d->len, YYJSON_READ_NOFLAG);
        if (!doc) die(1, "%s: warmup parse failed", d->path);
        Summary s = {FNV_SEED, 0, 0};
        if (walk_value(yyjson_doc_get_root(doc), DEPTH_LIMIT, &s) != 0)
            die(1, "%s: warmup walk failed", d->path);
        yyjson_doc_free(doc);
        g_sink += s.count;
    }

    if (reps < 1) die(2, "--reps must be positive");
    uint64_t *parse_ns = malloc((size_t)reps * sizeof(uint64_t));
    uint64_t *digest_ns = malloc((size_t)reps * sizeof(uint64_t));
    uint64_t *full_ns = malloc((size_t)reps * sizeof(uint64_t));
    if (!parse_ns || !digest_ns || !full_ns) die(2, "out of memory");

    for (int i = 0; i < reps; i++) {
        uint64_t t0, t1;

        t0 = now_ns();
        yyjson_doc *doc = yyjson_read((const char *)d->bytes, d->len, YYJSON_READ_NOFLAG);
        t1 = now_ns();
        if (!doc) die(1, "%s: parse failed in timed region", d->path);
        yyjson_doc_free(doc);
        parse_ns[i] = t1 - t0;

        t0 = now_ns();
        doc = yyjson_read((const char *)d->bytes, d->len, YYJSON_READ_NOFLAG);
        Summary s = {FNV_SEED, 0, 0};
        int rc = 0;
        if (doc) rc = walk_value(yyjson_doc_get_root(doc), DEPTH_LIMIT, &s);
        t1 = now_ns();
        if (!doc || rc != 0) die(1, "%s: parse+digest failed in timed region", d->path);
        yyjson_doc_free(doc);
        digest_ns[i] = t1 - t0;
        g_sink = (g_sink ^ s.digest) + s.count;
        if (s.count != expect.count || s.digest != expect.digest)
            die(1, "%s: timed digest disagrees with preflight", d->path);

        t0 = now_ns();
        doc = yyjson_read((const char *)d->bytes, d->len, YYJSON_READ_NOFLAG);
        s = (Summary){FNV_SEED, 0, 0};
        rc = 0;
        if (doc) rc = walk_value(yyjson_doc_get_root(doc), DEPTH_LIMIT, &s);
        if (doc) yyjson_doc_free(doc);
        t1 = now_ns();
        if (!doc || rc != 0) die(1, "%s: full failed in timed region", d->path);
        full_ns[i] = t1 - t0;
        g_sink = (g_sink ^ s.digest) + s.count;
        if (s.count != expect.count || s.digest != expect.digest)
            die(1, "%s: full digest disagrees with preflight", d->path);
    }

    Stats ps = stats_of(parse_ns, (size_t)reps);
    Stats ds = stats_of(digest_ns, (size_t)reps);
    Stats fs = stats_of(full_ns, (size_t)reps);
    fprintf(out_fp,
            "%s\t%zu\t%" PRIu64 "\t0x%016" PRIx64
            "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
            "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
            "\t%" PRIu64 "\t%" PRIu64 "\t%d\n",
            label, d->len, expect.count, expect.digest,
            ps.median, ds.median, fs.median,
            ps.min, ds.min, fs.min, fs.p25, fs.p75, reps);

    free(parse_ns);
    free(digest_ns);
    free(full_ns);
}

/* ------------------------------------------------------------------------ */
/* Refusals: acceptance policy on fixed malformed cases (never timed)       */

static int check_refusals(const char *path) {
    size_t len;
    uint8_t *buf = read_file(path, &len);
    char *text = malloc(len + 1);
    if (!text) die(2, "out of memory");
    memcpy(text, buf, len);
    text[len] = '\0';
    free(buf);

    char *dir = strdup(path);
    if (!dir) die(2, "out of memory");
    char *slash = strrchr(dir, '/');
    if (slash) *slash = '\0'; else { free(dir); dir = strdup("."); }

    char *save = NULL;
    char *line = strtok_r(text, "\n", &save);
    if (!line) die(2, "%s: empty refusals file", path);
    char *header = trim_in_place(line);
    int idx_name = -1, idx_expected = -1, idx_class = -1, col = 0;
    char *cell_save = NULL;
    for (char *f = strtok_r(header, "\t", &cell_save); f;
         f = strtok_r(NULL, "\t", &cell_save), col++) {
        char *name = trim_in_place(f);
        if (alias_is(name, strlen(name), kFileAliases, 3)) idx_name = col;
        else if (ci_equal(name, strlen(name), "expected")) idx_expected = col;
        else if (ci_equal(name, strlen(name), "class")) idx_class = col;
    }
    if (idx_name < 0 || idx_expected < 0)
        die(2, "%s: header needs name and expected columns", path);

    int failures = 0;
    while ((line = strtok_r(NULL, "\n", &save)) != NULL) {
        char *p = trim_in_place(line);
        if (*p == '\0' || *p == '#') continue;
        char *cols[16] = {0};
        int n = 0;
        char *row_save = NULL;
        for (char *c = strtok_r(p, "\t", &row_save); c && n < 16; c = strtok_r(NULL, "\t", &row_save))
            cols[n++] = trim_in_place(c);
        if (n <= idx_name || n <= idx_expected) die(2, "%s: short refusal row", path);
        const char *expected = cols[idx_expected];
        const char *klass = (idx_class >= 0 && idx_class < n) ? cols[idx_class] : "";
        size_t need = strlen(dir) + 1 + strlen(cols[idx_name]) + 1;
        char *doc_path = malloc(need);
        if (!doc_path) die(2, "out of memory");
        snprintf(doc_path, need, "%s/%s", dir, cols[idx_name]);
        Document d;
        memset(&d, 0, sizeof d);
        d.path = doc_path;
        d.bytes = read_file(doc_path, &d.len);
        Probe probe;
        char why[256];
        int rc = probe_document(&d, &probe, why, sizeof why);
        const char *observed = rc == 0 ? "accept" : "refuse";
        int agree = 1;
        if (!strcmp(expected, "accept")) agree = rc == 0;
        else if (!strcmp(expected, "refuse")) agree = rc != 0;
        else if (!strcmp(expected, "record")) agree = 1;
        else die(2, "%s: unknown expected %s", path, expected);
        printf("REFUSAL %s expected=%s observed=%s class=%s agree=%s\n",
               cols[idx_name], expected, observed, klass, agree ? "true" : "false");
        if (!agree) failures++;
        free(d.bytes);
        free(doc_path);
    }
    free(dir);
    free(text);
    if (failures) fprintf(stderr, "yyjson-arm: %d refusal disagreement(s)\n", failures);
    return failures;
}

/* ------------------------------------------------------------------------ */
/* Self-test: hand-derived counts and the reference fold's goldens          */
typedef struct {
    const char *name;
    const char *json;
    size_t bytes;
    uint64_t count;
    uint64_t digest;
} Sample;

static const Sample samples[] = {
    {"empty-array", "[]", 2, 2, 0x09612b07b5ecb5a5ULL},
    {"empty-object", "{}", 2, 2, 0x08f44b07b5901a25ULL},
    {"string", "\"hello\"", 7, 1, 0xaf639f4c860184e5ULL},
    {"int", "123", 3, 1, 0xaf639e4c86018332ULL},
    {"float", "1.5", 3, 1, 0xaf639e4c86018332ULL},
    {"null", "null", 4, 1, 0xaf63e34c8601f871ULL},
    {"true", "true", 4, 1, 0xaf63e94c860202a3ULL},
    {"array", "[1,2,3]", 7, 5, 0xa7b43aa1b43d63c4ULL},
    {"object", "{\"a\":1,\"ok\":true}", 17, 6, 0xd812d400a9b459c6ULL},
    {"nested", "[{\"a\":1},{\"b\":[true,null]}]", 27, 13, 0x6a164762bb65e67aULL},
    {"duplicate-keys", "{\"a\":1,\"a\":2}", 13, 6, 0xd918d400aa933871ULL},
    {"escaped-member", "{\"\\u00e9\":\"x\\n\\t\\\"y\"}", 21, 4, 0xb2bc605b403af40aULL},
    {"unicode", "{\"\xd0\xba\xd0\xbb\xd1\x8e\xd1\x87\":[1.5e3,false,null,\"\"]}",
     34, 9, 0x76595c6b5eda8b23ULL},
    {"deep-mixed", "[{\"a\":[true,false,{}]},{}]", 26, 13, 0xee7ff77d78e3d61cULL},
    {"mixed-keys", "{\"a\":{\"b\":[]},\"c\":null}", 23, 10, 0x678c833640fb000cULL},
    {"numbers", "[0,-1,1e2,1.25,2E-3]", 20, 7, 0x0bbba633cf9cae16ULL},
    {"pretty", " { \"a\" : [ 1 , { } ] } ", 23, 8, 0x9070225eb6180983ULL},
};

static int self_test(void) {
    int failures = 0;
    printf("# self-test: hand-derived counts and the reference fold's goldens\n");
    for (size_t i = 0; i < sizeof samples / sizeof *samples; i++) {
        const Sample *s = &samples[i];
        yyjson_read_err err;
        yyjson_doc *doc = yyjson_read_opts((char *)(void *)s->json, s->bytes, YYJSON_READ_NOFLAG, NULL, &err);
        if (!doc) {
            printf("SELFTEST %-16s FAIL parse: %s\n", s->name, err.msg);
            failures++;
            continue;
        }
        Summary out = {FNV_SEED, 0, 0};
        int rc = walk_value(yyjson_doc_get_root(doc), DEPTH_LIMIT, &out);
        yyjson_doc_free(doc);
        bool ok = rc == 0 && out.count == s->count && out.digest == s->digest;
        printf("SELFTEST %-16s count=%" PRIu64 " digest=0x%016" PRIx64 " expect=%" PRIu64
               "/0x%016" PRIx64 " %s\n",
               s->name, out.count, out.digest, s->count, s->digest, ok ? "PASS" : "FAIL");
        if (!ok) failures++;
    }

    /* Policy checks: trailing content and a leading BOM are refusals. */
    const char *bad[] = {"[] x", "[] []"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        yyjson_read_err err;
        yyjson_doc *doc = yyjson_read_opts((char *)(void *)bad[i], strlen(bad[i]), YYJSON_READ_NOFLAG, NULL, &err);
        bool refused = doc == NULL;
        if (doc) yyjson_doc_free(doc);
        printf("SELFTEST %-16s refused=%s %s\n", i ? "trailing-two" : "trailing-junk",
               refused ? "yes" : "no", refused ? "PASS" : "FAIL");
        if (!refused) failures++;
    }
    {
        const char bom[] = "\xEF\xBB\xBF[]";
        yyjson_read_err err;
        yyjson_doc *doc = yyjson_read_opts((char *)(void *)bom, sizeof bom - 1, YYJSON_READ_NOFLAG, NULL, &err);
        bool reader_accepts = doc != NULL;
        if (doc) yyjson_doc_free(doc);

        Document d;
        memset(&d, 0, sizeof d);
        d.bytes = (uint8_t *)(uintptr_t)bom;
        d.len = sizeof bom - 1;
        Probe probe;
        char why[256];
        bool arm_refuses = probe_document(&d, &probe, why, sizeof why) != 0;
        printf("SELFTEST %-16s refused=%s (reader %s it) %s\n", "leading-bom",
               arm_refuses ? "yes" : "no", reader_accepts ? "accepts" : "refuses",
               arm_refuses ? "PASS" : "FAIL");
        if (!arm_refuses) failures++;
    }
    printf("# self-test: %d failure(s)\n", failures);
    return failures ? 1 : 0;
}

/* ------------------------------------------------------------------------ */
/* main                                                                     */

static void usage(FILE *fp) {
    fputs("usage: yyjson_arm --self-test\n"
          "       yyjson_arm --corpus DIR --manifest FILE [--refusals FILE]\n"
          "                  [--reps N] [--warmup N] [--cpu N] [--verify-only] [--out FILE]\n"
          "       yyjson_arm --refusals FILE\n"
          "       yyjson_arm --file PATH [--verify-only]\n", fp);
}

int main(int argc, char **argv) {
    const char *corpus = NULL, *manifest = NULL, *file = NULL, *out_path = NULL;
    const char *refusals = NULL;
    int reps = 21, warmup = 5, cpu = -1, timed = 1;
    int self = 0;

    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!strcmp(a, "--self-test")) self = 1;
        else if (!strcmp(a, "--corpus") && i + 1 < argc) corpus = argv[++i];
        else if (!strcmp(a, "--manifest") && i + 1 < argc) manifest = argv[++i];
        else if (!strcmp(a, "--refusals") && i + 1 < argc) refusals = argv[++i];
        else if (!strcmp(a, "--file") && i + 1 < argc) file = argv[++i];
        else if (!strcmp(a, "--reps") && i + 1 < argc) reps = atoi(argv[++i]);
        else if (!strcmp(a, "--warmup") && i + 1 < argc) warmup = atoi(argv[++i]);
        else if (!strcmp(a, "--cpu") && i + 1 < argc) cpu = atoi(argv[++i]);
        else if (!strcmp(a, "--verify-only") || !strcmp(a, "--no-timing")) timed = 0;
        else if (!strcmp(a, "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(a, "--help") || !strcmp(a, "-h")) { usage(stdout); return 0; }
        else { usage(stderr); return 2; }
    }

    if (cpu >= 0) pin_cpu(cpu);
    if (self) return self_test();

    if (!file && !(corpus && manifest) && !refusals) { usage(stderr); return 2; }

    FILE *out_fp = stdout;
    if (out_path) {
        out_fp = fopen(out_path, "w");
        if (!out_fp) die(2, "open %s: %s", out_path, strerror(errno));
    }

    printf("# yyjson-arm version=%s tarball_sha256=%s\n", YYJSON_VERSION_STRING, YYJSON_ARM_TARBALL_SHA256);
    printf("# contract tags: '{'=7B '}'=7D '['=5B ']'=5D 'k'=6B '\"'=22 '#'=23 't'=74 'f'=66 'n'=6E"
           " fnv1a64 seed=cbf29ce484222325 prime=100000001b3\n");
    printf("# depth_limit=%u reuse=none timed=%s reps=%d warmup=%d free=parse:outside,digest:outside,full:inside\n",
           DEPTH_LIMIT, (timed && (file || (corpus && manifest))) ? "yes" : "no", reps, warmup);

    int rc = 0;
    if (file) {
        Document d;
        memset(&d, 0, sizeof d);
        d.path = file;
        d.bytes = read_file(file, &d.len);
        sha256_hex(d.bytes, d.len, d.sha256);
        Row row;
        memset(&row, 0, sizeof row);
        if (!timed)
            fprintf(out_fp, "# columns: path bytes count digest\n");
        else
            fprintf(out_fp, "# columns: path bytes count digest parse_median_ns digest_median_ns"
                            " full_median_ns parse_min_ns digest_min_ns full_min_ns full_p25_ns full_p75_ns reps\n");
        run_document(&d, file, &row, reps, warmup, timed, out_fp);
        free(d.bytes);
    } else if (corpus && manifest) {
        Rows rows;
        memset(&rows, 0, sizeof rows);
        parse_manifest(manifest, &rows);
        if (rows.n == 0) die(2, "%s: no documents", manifest);
        if (!timed)
            fprintf(out_fp, "# columns: path bytes count digest\n");
        else
            fprintf(out_fp, "# columns: path bytes count digest parse_median_ns digest_median_ns"
                            " full_median_ns parse_min_ns digest_min_ns full_min_ns full_p25_ns full_p75_ns reps\n");
        for (size_t i = 0; i < rows.n; i++) {
            Document d = load_document(corpus, &rows.rows[i]);
            run_document(&d, rows.rows[i].file, &rows.rows[i], reps, warmup, timed, out_fp);
            free((void *)d.path);
            free(d.bytes);
        }
        for (size_t i = 0; i < rows.n; i++) free(rows.rows[i].file);
        free(rows.rows);
    }

    if (refusals) rc = check_refusals(refusals);

    /* Keep the folded summaries reachable. */
    fprintf(stderr, "yyjson-arm: sink=0x%016" PRIx64 "\n", (uint64_t)g_sink);
    if (out_path && fclose(out_fp) != 0) die(2, "close %s: %s", out_path, strerror(errno));
    return rc ? 1 : 0;
}
