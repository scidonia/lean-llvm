/* check_walk.c -- the C-level policies `loads()` cannot configure.

   `loads(data, /)` has no options, so the input, depth and token limits, the
   sink's failure channel, the span kinds and the no-close-on-failure rule are
   exercised here, against `loads_run` directly with a counting sink.

   Build and run (the pinned flags, no Python):
     clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 \
           -falign-functions=64 -I include -I walk \
           tests/check_walk.c walk/loads_run.c walk/stage2_noevent.c \
           walk/escape.c walk/s1_block.c walk/entry.c walk/utf8.c -o check_walk
     ./check_walk
*/
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "loads.h"

typedef struct {
    char tags[4096];
    size_t ntags;
    size_t opens, closes, keys, strings, numbers, booleans, nulls;
    size_t total;
    size_t abort_at;   /* 0 = never */
    size_t nomem_at;   /* 0 = never */
    const uint8_t *doc;
    size_t doclen;
    int input_spans_boxed;   /* 1 while every INPUT span is inside doc */
    int bad_span;
    char int_lexeme[128];
    size_t int_lexeme_len;
} Recorder;

static void tag(Recorder *r, char c) {
    if (r->ntags < sizeof r->tags - 1) r->tags[r->ntags++] = c;
    r->ntags = r->ntags < sizeof r->tags - 1 ? r->ntags : sizeof r->tags - 1;
}

static loads_sink_status maybe_stop(Recorder *r) {
    r->total++;
    if (r->nomem_at && r->total == r->nomem_at) return LOADS_SINK_NO_MEMORY;
    if (r->abort_at && r->total == r->abort_at) return LOADS_SINK_ABORT;
    return LOADS_SINK_OK;
}

static loads_sink_status r_open_object(void *ctx, uint64_t off) {
    Recorder *r = (Recorder *)ctx;
    r->opens++;
    tag(r, '{');
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_close_object(void *ctx, uint64_t off) {
    Recorder *r = (Recorder *)ctx;
    r->closes++;
    tag(r, '}');
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_open_array(void *ctx, uint64_t off) {
    Recorder *r = (Recorder *)ctx;
    r->opens++;
    tag(r, '[');
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_close_array(void *ctx, uint64_t off) {
    Recorder *r = (Recorder *)ctx;
    r->closes++;
    tag(r, ']');
    (void)off;
    return maybe_stop(r);
}
static int in_doc(Recorder *r, const uint8_t *p, size_t n) {
    const uint8_t *end;
    if (!r->doc || r->doclen == 0) return 0;
    end = r->doc + r->doclen;
    return p >= r->doc && p + n <= end;
}
static loads_sink_status r_key(void *ctx, uint64_t off, const uint8_t *p,
                               size_t n, loads_span span) {
    Recorder *r = (Recorder *)ctx;
    r->keys++;
    tag(r, 'k');
    if (span == LOADS_SPAN_INPUT && !in_doc(r, p, n)) r->bad_span = 1;
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_string(void *ctx, uint64_t off, const uint8_t *p,
                                  size_t n, loads_span span) {
    Recorder *r = (Recorder *)ctx;
    r->strings++;
    tag(r, 's');
    if (span == LOADS_SPAN_INPUT && !in_doc(r, p, n)) r->bad_span = 1;
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_number(void *ctx, uint64_t off, const uint8_t *p,
                                  size_t n) {
    Recorder *r = (Recorder *)ctx;
    r->numbers++;
    tag(r, 'd');
    if (!in_doc(r, p, n)) r->bad_span = 1;
    if (n < sizeof r->int_lexeme && n > r->int_lexeme_len) {
        memcpy(r->int_lexeme, p, n);
        r->int_lexeme[n] = 0;
        r->int_lexeme_len = n;
    }
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_boolean(void *ctx, uint64_t off, int v) {
    Recorder *r = (Recorder *)ctx;
    r->booleans++;
    tag(r, v ? 't' : 'f');
    (void)off;
    return maybe_stop(r);
}
static loads_sink_status r_null(void *ctx, uint64_t off) {
    Recorder *r = (Recorder *)ctx;
    r->nulls++;
    tag(r, 'n');
    (void)off;
    return maybe_stop(r);
}

static const loads_sink SINK = {
    NULL, r_open_object, r_close_object, r_open_array, r_close_array,
    r_key, r_string, r_number, r_boolean, r_null,
};

static int failures;

#define CHECK(cond, what)                                                     \
    do {                                                                      \
        if (!(cond)) {                                                        \
            printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, what);             \
            failures++;                                                       \
        }                                                                     \
    } while (0)

static Recorder run(const uint8_t *data, size_t len, const loads_limits *lim,
                    loads_error *err) {
    Recorder r;
    loads_sink sink = SINK;
    memset(&r, 0, sizeof r);
    r.doc = data;
    r.doclen = len;
    sink.ctx = &r;
    loads_run(data, len, lim, &sink, err);
    return r;
}

static void limits_test(void) {
    const char *doc = "[1,2,3]";
    loads_limits lim = {1u << 20, 128, 3};
    loads_error err;
    Recorder r;

    r = run((const uint8_t *)doc, 7, &lim, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_TOKEN_LIMIT,
          "token limit is a limit, not a verdict");
    CHECK(r.total == 3, "the callback that would be max_tokens+1 is not made");
    CHECK(r.opens == 1 && r.closes == 0,
          "no close callback on the token-limit path");
    CHECK(err.offset == 5, "token-limit offset is the withheld event");

    lim.max_tokens = 5;
    r = run((const uint8_t *)doc, 7, &lim, &err);
    CHECK(err.result == LOADS_OK && r.total == 5 && r.closes == 1,
          "five events fit a five-token document");

    lim.max_tokens = 0;
    r = run((const uint8_t *)doc, 7, &lim, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_TOKEN_LIMIT &&
              r.total == 0,
          "a zero token limit delivers nothing");

    lim.max_tokens = 1u << 20;
    lim.max_input_bytes = 2;
    r = run((const uint8_t *)doc, 3, &lim, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_INPUT_TOO_LONG &&
              err.offset == 3 && r.total == 0,
          "input limit is checked before any callback");

    lim.max_input_bytes = 7;
    r = run((const uint8_t *)doc, 7, &lim, &err);
    CHECK(err.result == LOADS_OK && r.total == 5,
          "a document exactly at max_input_bytes is read");

    /* The 2^32 rule needs no allocation and reads no byte: the length alone
       decides, so a one-byte buffer with a stated length of 2^32 exercises it
       (ASan would catch a read). */
    {
        loads_limits wide = {(1ULL << 32), 128, 1u << 20};
        r = run((const uint8_t *)"", (size_t)(1ULL << 32), &wide, &err);
        CHECK(err.result == LOADS_LIMIT &&
                  err.reason == LOADS_REASON_INPUT_TOO_LONG &&
                  err.offset == (1ULL << 32) && r.total == 0,
              "a document of 2^32 bytes or more is input_too_long unread");
    }
}

static void capacity_test(void) {
    /* max_depth is a request clamped to the compiled container capacity, and
       the bracket that would exceed min(max_depth, capacity) is refused. */
    loads_error err;
    loads_limits deep = {1u << 20, 1000, 1u << 20};
    char buf[2 * 522];
    int d;
    Recorder r;

    for (d = 0; d < 522; d++) buf[d] = '[';
    for (d = 0; d < 522; d++) buf[522 + d] = ']';
    r = run((const uint8_t *)buf, sizeof buf, &deep, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_DEPTH_EXCEEDED,
          "a request above the compiled capacity is clamped");
    CHECK(err.offset == 520 && r.opens == 520 && r.closes == 0,
          "the bracket at the compiled capacity is the one refused");
}

static void depth_test(void) {
    loads_error err;
    loads_limits lim = loads_limits_default;
    char buf[600];
    int d;
    Recorder r;

    /* An empty root array, depth 1. */
    r = run((const uint8_t *)"[]", 2, &lim, &err);
    CHECK(err.result == LOADS_OK && r.opens == 1 && r.closes == 1,
          "depth 1 accepts one root container");

    lim.max_depth = 1;
    r = run((const uint8_t *)"[[]]", 4, &lim, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_DEPTH_EXCEEDED &&
              err.offset == 1,
          "the bracket that would exceed max_depth is refused");
    CHECK(r.opens == 1 && r.closes == 0, "no close on the depth-refusal path");
    lim = loads_limits_default;

    /* The boundary at the compiled capacity: 128 accepted, 129 refused. */
    for (d = 0; d < 128; d++) buf[d] = '[';
    for (d = 0; d < 128; d++) buf[128 + d] = ']';
    r = run((const uint8_t *)buf, 256, &lim, &err);
    CHECK(err.result == LOADS_OK && r.opens == 128 && r.closes == 128,
          "depth 128 is accepted");

    for (d = 0; d < 129; d++) buf[d] = '[';
    for (d = 0; d < 129; d++) buf[129 + d] = ']';
    r = run((const uint8_t *)buf, 258, &lim, &err);
    CHECK(err.result == LOADS_LIMIT && err.reason == LOADS_REASON_DEPTH_EXCEEDED,
          "depth 129 is refused");
    CHECK(r.opens == 128 && r.closes == 0,
          "the 129th opening bracket is not delivered and nothing is closed");
}

static void transport_test(void) {
    loads_error err;
    Recorder r;
    loads_limits lim = loads_limits_default;
    const uint8_t *doc = (const uint8_t *)"[1,2]";

    r = run(doc, 5, &lim, &err);
    CHECK(err.result == LOADS_OK && r.total == 4, "a plain document is complete");

    r = run(doc, 5, &lim, &err);
    (void)r;
    {
        Recorder rr;
        loads_sink sink = SINK;
        memset(&rr, 0, sizeof rr);
        rr.abort_at = 2;
        sink.ctx = &rr;
        loads_run(doc, 5, &lim, &sink, &err);
        CHECK(err.result == LOADS_ABORTED && err.reason == LOADS_REASON_SINK_ABORT,
              "a sink abort is LOADS_ABORTED");
        CHECK(rr.total == 2 && rr.closes == 0,
              "no callback follows an abort and nothing is closed");
    }
    {
        Recorder rr;
        loads_sink sink = SINK;
        memset(&rr, 0, sizeof rr);
        rr.nomem_at = 2;
        sink.ctx = &rr;
        loads_run(doc, 5, &lim, &sink, &err);
        CHECK(err.result == LOADS_NO_MEMORY && err.reason == LOADS_REASON_NO_MEMORY,
              "a sink no-memory is LOADS_NO_MEMORY");
        CHECK(rr.total == 2 && rr.closes == 0,
              "no callback follows a no-memory and nothing is closed");
    }
}

static void grammar_test(void) {
    loads_error err;
    Recorder r;
    loads_limits lim = loads_limits_default;

    /* Refusal after containers are already open: nothing is closed. */
    r = run((const uint8_t *)"{\"a\":[1,}", 9, &lim, &err);
    CHECK(err.result == LOADS_INVALID, "malformed tail after a partial container");
    CHECK(r.opens == 2 && r.closes == 0,
          "partial containers are not closed on a refusal");

    r = run((const uint8_t *)"1 2", 3, &lim, &err);
    CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_TRAILING_DATA,
          "a second value is trailing_data");
    CHECK(r.total == 1, "the first value was delivered before the refusal");

    r = run((const uint8_t *)" {\"a\":1} ", 9, &lim, &err);
    CHECK(err.result == LOADS_OK && r.total == 4,
          "whitespace is never delivered and the root object closes");
    CHECK(r.opens == 1 && r.closes == 1, "root object opened and closed");

    r = run((const uint8_t *)"", 0, &lim, &err);
    CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_UNEXPECTED_END &&
              err.offset == 0,
          "empty input is unexpected_end");

    r = run((const uint8_t *)"   ", 3, &lim, &err);
    CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_UNEXPECTED_END,
          "whitespace-only input is unexpected_end");

    /* The document-level UTF-8 refusal reports the document's end. */
    {
        static const uint8_t bad[] = {'"', 0xED, 0xA0, 0x80, '"'};
        r = run(bad, sizeof bad, &lim, &err);
        CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_BAD_UTF8 &&
                  err.offset == sizeof bad,
              "an encoded surrogate byte is bad_utf8 at the document end");
    }
    {
        static const uint8_t bad[] = {'"', 0xC0, 0xAF, '"'};
        r = run(bad, sizeof bad, &lim, &err);
        CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_BAD_UTF8,
              "an overlong encoding is bad_utf8");
    }
    /* A truncated final sequence at the 64-byte block boundary: the UTF-8
       stage's padding rule does not see it, the finalisation check does. */
    {
        uint8_t buf[64];
        memset(buf, 'a', sizeof buf);
        buf[0] = '"';
        buf[63] = 0xC2;
        r = run(buf, sizeof buf, &lim, &err);
        CHECK(err.result == LOADS_INVALID && err.reason == LOADS_REASON_BAD_UTF8,
              "a truncated tail at the block boundary is bad_utf8");
    }
    {
        static const uint8_t bom[] = {0xEF, 0xBB, 0xBF, '1'};
        r = run(bom, sizeof bom, &lim, &err);
        CHECK(err.result == LOADS_INVALID &&
                  err.reason == LOADS_REASON_BYTE_ORDER_MARK && err.offset == 0,
              "a leading byte-order mark is byte_order_mark");
    }
    /* A noncharacter is accepted; U+FFFF is EF BF BF. */
    {
        static const uint8_t nc[] = {'"', 0xEF, 0xBF, 0xBF, '"'};
        r = run(nc, sizeof nc, &lim, &err);
        CHECK(err.result == LOADS_OK && r.strings == 1,
              "U+FFFF is an accepted scalar");
    }
    /* An escaped lone surrogate is the walk's refusal, before its callback. */
    {
        static const char *esc = "\"\\uD800\"";
        r = run((const uint8_t *)esc, 8, &lim, &err);
        CHECK(err.result == LOADS_INVALID &&
                  err.reason == LOADS_REASON_UNPAIRED_SURROGATE,
              "a lone high surrogate escape is unpaired_surrogate");
        CHECK(r.strings == 0, "the surrogate body is refused before its callback");
    }
    {
        static const char *esc = "\"\\uDC00\"";
        r = run((const uint8_t *)esc, 8, &lim, &err);
        CHECK(err.result == LOADS_INVALID &&
                  err.reason == LOADS_REASON_UNPAIRED_SURROGATE,
              "a lone low surrogate escape is unpaired_surrogate");
    }
    /* A raw control byte is refused at its own position. */
    {
        static const uint8_t ctl[] = {'"', 'a', 0x01, 'b', '"'};
        r = run(ctl, sizeof ctl, &lim, &err);
        CHECK(err.result == LOADS_INVALID &&
                  err.reason == LOADS_REASON_CONTROL_CHARACTER,
              "a raw control byte is control_character");
        CHECK(err.offset == 2, "the control byte's own offset is reported");
    }
    /* The walk accepts a float that overflows: the value layer refuses it. */
    {
        r = run((const uint8_t *)"1e400", 5, &lim, &err);
        CHECK(err.result == LOADS_OK && r.numbers == 1,
              "the walk delivers the overflowing lexeme, it does not refuse it");
    }
    /* A 30-digit integer is delivered as its exact source lexeme. */
    {
        const char *digits = "123456789012345678901234567890";
        r = run((const uint8_t *)digits, 30, &lim, &err);
        CHECK(err.result == LOADS_OK && r.numbers == 1,
              "a 30-digit integer is one number event");
        CHECK(r.int_lexeme_len == 30 && strcmp(r.int_lexeme, digits) == 0,
              "the number span is the source lexeme, never a double");
    }
}

static void span_test(void) {
    static const char *doc =
        "{\"ab\":\"cd\",\"n\":12345678901234567890,\"f\":1.5,"
        "\"e\":\"a\\u00e9b\"}";
    loads_error err;
    Recorder r;
    loads_limits lim = loads_limits_default;
    r = run((const uint8_t *)doc, strlen(doc), &lim, &err);
    CHECK(err.result == LOADS_OK, "the span document is accepted");
    CHECK(r.bad_span == 0,
          "every INPUT span borrows the caller's buffer, never the window");
    CHECK(r.keys == 4 && r.strings == 2 && r.numbers == 2,
          "four keys, two string values, two numbers");
    CHECK(r.tags[0] == '{' && r.tags[r.ntags - 1] == '}',
          "the root object opens first and closes last");
}

int main(void) {
    limits_test();
    depth_test();
    capacity_test();
    transport_test();
    grammar_test();
    span_test();
    if (failures) {
        printf("%d check(s) failed\n", failures);
        return 1;
    }
    printf("check_walk: all checks passed\n");
    return 0;
}
