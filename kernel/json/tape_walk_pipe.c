/* stage2_noevent.c -- the sink-driven walk.

   The derivative base is `kernel/json/stage2_noevent.c` at blob
   f69366061255b01f9072ea49f9ae584e1e174217, and the helper text is the
   certified unit's own: `stage2.c` is included under a rename of its entry
   point, so `s2_string_body`, `num_fast_el1`, `od_scalar_value`,
   `od_gap_recover`, `is_ws`, the tag constants, `US_SLACK` and the refusal
   record are that file's text byte for byte.  The include also defines the
   renamed certified entry, which this unit never calls.

   What is new is the output surface.  The base accumulated `tokens`, `terms`
   and `arena`; this walk delivers the same events through a sink, in the same
   order and at the same offsets, and keeps only the token count.  Nothing is
   aggregated before the callback: a container is opened when its bracket is
   read, a key is delivered when its body is decoded and before the colon is
   checked, and a value is delivered when its lexeme or body is complete.

   Three deltas follow from that surface.  A decoded body is scanned once, for
   the surrogate the expander may encode and for the noncharacter policy the
   reference applies above the grammar, instead of once for each.  A key or
   string's closing quote travels with its body, so the sink does not rescan
   the source for it.  And the sink call sites are macros: compiled on its own
   this file calls through the table, and included by `tape_native.c` with
   `TAPE_WALK_DIRECT` it calls that file's writer directly.

   The per-entry dispatch and the refusal offsets are the base's.  The states
   below are the explicit state machine its value-position and after-value
   rules unfold to; a refusal returns immediately, so no open container is
   closed on the failure path, which is the sink contract.

   The deltas the value layer forces (`loads.h`, README.md):

     - a number is validated grammatically and delivered as its source bytes.
       The base converted every number to a `double` and summed its bits; this
       walk performs the reference's grammar check and no conversion at all,
       so an integer lexeme can become an exact integer in the sink and a
       fraction/exponent lexeme can be rounded by the sink in its own time.
     - a decoded body is scanned for an encoded surrogate (`ED A0..BF`) before
       its callback and refused as `unpaired_surrogate`, and the same pass
       applies the noncharacter policy.  The expander joins a surrogate pair
       and encodes a lone surrogate; the second half of that behaviour is the
       one README.md §3.1 forbids.
     - `max_depth` and `max_tokens` are the caller's, and their refusals are
       limit outcomes rather than validity verdicts. */
#include "tape_bodyscan.h"
#include "tape_sink.h"
#ifdef TAPE_WALK_STREAM
#include "tape_pos.h"
#endif
#ifdef TAPE_FUSED_PROBE
extern uint64_t leanllvm_json_tape_fused_probe[10];
#endif

/* The stage-2 unit's entry is renamed so this inclusion does not collide with
   the standalone `stage2.o`.  A translation unit that includes this walk a
   second time (the fused producer) names its own copy. */
#ifndef TAPE_WALK_STAGE2_NAME
#define TAPE_WALK_STAGE2_NAME leanllvm_json_stage2_lib
#endif
#define leanllvm_json_stage2 TAPE_WALK_STAGE2_NAME
#include "stage2.c"
#undef leanllvm_json_stage2

/* The sink call sites.  Included by the tape entry with `TAPE_WALK_DIRECT`,
   the sink is that file's writer and every call is a direct call the compiler
   can inline; compiled on its own, the same text calls through the table. */
#ifdef TAPE_WALK_DIRECT
#define WALK_OPEN_OBJECT(w, o)         tw_open_object((w)->tw, (o))
#define WALK_CLOSE_OBJECT(w, o)        tw_close_object((w)->tw, (o))
#define WALK_OPEN_ARRAY(w, o)          tw_open_array((w)->tw, (o))
#define WALK_CLOSE_ARRAY(w, o)         tw_close_array((w)->tw, (o))
#define WALK_KEY(w, o, c, p, n, s)     tw_key((w)->tw, (o), (c), (p), (n), (s))
#define WALK_STRING(w, o, c, p, n, s)  tw_string((w)->tw, (o), (c), (p), (n), (s))
#define WALK_NUMBER(w, o, p, n)        tw_number((w)->tw, (o), (p), (n))
#define WALK_BOOLEAN(w, o, v)          tw_boolean((w)->tw, (o), (v))
#define WALK_NULL(w, o)                tw_null((w)->tw, (o))
#else
#define WALK_OPEN_OBJECT(w, o)         \
    ((w)->sink->open_object((w)->sink->ctx, (o)))
#define WALK_CLOSE_OBJECT(w, o)        \
    ((w)->sink->close_object((w)->sink->ctx, (o)))
#define WALK_OPEN_ARRAY(w, o)          \
    ((w)->sink->open_array((w)->sink->ctx, (o)))
#define WALK_CLOSE_ARRAY(w, o)         \
    ((w)->sink->close_array((w)->sink->ctx, (o)))
#define WALK_KEY(w, o, c, p, n, s)     \
    ((w)->sink->key((w)->sink->ctx, (o), (c), (p), (n), (s)))
#define WALK_STRING(w, o, c, p, n, s)  \
    ((w)->sink->string((w)->sink->ctx, (o), (c), (p), (n), (s)))
#define WALK_NUMBER(w, o, p, n)        \
    ((w)->sink->number((w)->sink->ctx, (o), (p), (n)))
#define WALK_BOOLEAN(w, o, v)          \
    ((w)->sink->boolean((w)->sink->ctx, (o), (v)))
#define WALK_NULL(w, o)                \
    ((w)->sink->null((w)->sink->ctx, (o)))
#endif

/* The literal check, packed into an integer rather than a string, is the
   base's own text.  Its rule is the certified `lit_check`'s: `m = min(n, ln)`,
   the first differing byte under `m`, and `m` when the lengths differ. */
#define NE_LIT_TRUE  0x65757274ULL            /* "true"  */
#define NE_LIT_FALSE 0x65736C6166ULL          /* "false" */
#define NE_LIT_NULL  0x6C6C756EULL            /* "null"  */

static inline int ne_lit(const uint8_t *q, uint64_t n, uint64_t lit,
                         uint32_t ln, size_t *ei) {
    for (uint32_t i = 0; i < ln; i++) {
        if (i >= n) { *ei = (size_t)i; return 0; }
        if (q[i] != (uint8_t)(lit >> (8 * i))) { *ei = (size_t)i; return 0; }
    }
    if (n != ln) { *ei = (size_t)ln; return 0; }
    return 1;
}

/* The number grammar, with the reference's first offending index and no
   conversion.  It is `num_scan`'s grammar text (`stage2.c`) with the final
   `to_double` removed: the certified walk's number rule is grammatical, and
   the base's `num_fast_el1` refuses exactly the lexemes this refuses, at the
   same offset.  Nothing below turns a number into a `double`, so an integer
   lexeme reaches the sink as its source bytes and an exact value is possible;
   the sink owns the conversion (README.md §3.3-§3.4). */
static int num_grammar(const uint8_t *p, uint64_t n, size_t *err) {
    uint64_t i = 0;
    if (i < n && p[i] == '-') i++;
    if (i >= n) { *err = (size_t)i; return 0; }
    if (p[i] == '0') {
        i++;
    } else if (p[i] >= '1' && p[i] <= '9') {
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    } else {
        *err = (size_t)i;
        return 0;
    }
    if (i < n && p[i] == '.') {
        i++;
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    }
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i++;
        if (i < n && (p[i] == '+' || p[i] == '-')) i++;
        if (i >= n || p[i] < '0' || p[i] > '9') { *err = (size_t)i; return 0; }
        while (i < n && p[i] >= '0' && p[i] <= '9') i++;
    }
    if (i != n) { *err = (size_t)i; return 0; }
    return 1;
}

/* The walk's failure channel and its one counter.  `tokens` counts callbacks
   attempted, which is the no-event walk's own count. */
typedef struct {
    loads_error *err;
    const loads_sink *sink;
#ifdef TAPE_WALK_DIRECT
    void *tw;   /* the writer the direct calls take */
#endif
#ifdef TAPE_WALK_STREAM
    PosStream *ps;  /* the fused producer's position source */
#endif
    uint64_t tokens;
    uint64_t max_tokens;
} Walk;

static loads_result walk_invalid(Walk *w, loads_reason reason, uint64_t offset) {
    w->err->result = LOADS_INVALID;
    w->err->reason = reason;
    w->err->offset = offset;
    return LOADS_INVALID;
}

static loads_result walk_limit(Walk *w, loads_reason reason, uint64_t offset) {
    w->err->result = LOADS_LIMIT;
    w->err->reason = reason;
    w->err->offset = offset;
    return LOADS_LIMIT;
}

/* The sink's own failure: the walk stops and reports the transport result,
   with the event's offset.  No further callback is made. */
/* The entry-position source.  Staged, the walk indexes the whole document's
   `ep` array; fused, the positions arrive from `tape_pos.h`, one block at a
   time, and `k` is still the count consumed so a refusal path names the same
   next index.  `EP_GAP` gives `od_gap_recover` its one-position lookahead from
   the source instead of from `c.ix`. */
#ifdef TAPE_WALK_STREAM
#define EP_EMPTY(w)   (ps_left((w)->ps) == 0)
#define EP_PEEK(w)    (ps_peek((w)->ps))
#define EP_TAKE(w)    (k++, ps_take((w)->ps))
#define EP_SKIP(w)    (k++, ps_skip((w)->ps), (void)0)
#define EP_GAP(w, c, t)                                                       \
    do {                                                                      \
        (c)->ix = ps_nextslot((w)->ps);                                       \
        (c)->nix = 1;                                                         \
        (c)->k = 0;                                                           \
        od_gap_recover((c), (t));                                             \
    } while (0)
#else
/* The pipelined form: `ep` is a window whose slot 0 is absolute entry
   `ep->base`, so a position is `ep->buf[k - ep->base]` and the cursor `k`
   stays absolute, which is what a refusal path reports and what the
   consumer's own count is.  `ep->staged` is the producer's horizon; the
   walk may read up to it for lookahead but pauses at `ep->kend`. */
#define EP_EMPTY(w)   (k >= ep->staged)
#define EP_PEEK(w)    (ep->buf[k])
#define EP_TAKE(w)    (ep->buf[k++])
#define EP_SKIP(w)    (k++, (void)0)
#define EP_GAP(w, c, t)                                                       \
    do {                                                                      \
        (c)->ix = ep->buf;                                                    \
        (c)->nix = ep->staged;                                                \
        (c)->k = k;                                                           \
        od_gap_recover((c), (t));                                             \
    } while (0)
#endif

static loads_result walk_sink(Walk *w, loads_sink_status st, uint64_t offset) {
    if (st == LOADS_SINK_OK) return LOADS_OK;
    w->err->result =
        (st == LOADS_SINK_NO_MEMORY) ? LOADS_NO_MEMORY : LOADS_ABORTED;
    w->err->reason = (st == LOADS_SINK_NO_MEMORY) ? LOADS_REASON_NO_MEMORY
                                                  : LOADS_REASON_SINK_ABORT;
    w->err->offset = offset;
    return w->err->result;
}

/* Count one event against `max_tokens` before it is delivered: the callback
   that would be number `max_tokens + 1` is not made.  A limit refusal is an
   outcome of its own, not a validity verdict. */
#define EV(w, off)                                                            \
    do {                                                                      \
        if ((w)->tokens >= (w)->max_tokens)                                   \
            return walk_limit((w), LOADS_REASON_TOKEN_LIMIT, (off));          \
        (w)->tokens++;                                                        \
    } while (0)

/* Deliver one key or string body and return the walk's status.

   `quote` is the opening quote's document offset and `close` the closing
   quote's; `len` is the source body length.  The body is classified and, when
   it carries an escape or a control byte, decoded through the certified
   `s2_string_body` into `scratch`.  The decoding window is `win` because the
   expander's vector run copies read past the body; the plain form returns a
   span into `doc`, so nothing is copied for a body that needs no decoding. */
static loads_result walk_body(Walk *w, OdCur *c, const uint8_t *win,
                              uint8_t *scratch, uint64_t scratchcap,
                              const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                              uint32_t quote, uint32_t close, int is_key) {
    const uint8_t *body = win + quote + 1;
    const uint8_t *saved;
    uint64_t len = (uint64_t)close - quote - 1;
    size_t outn = 0;
    const uint8_t *p;
    size_t pn;
    loads_span span;
    int form;
    int nonchar = 0;
    size_t nonchar_at = 0;

    /* The caller stages `n + US_SLACK`; a body is at most `n - 2` bytes.  A
       violation would be a staging bug, and the sink's MemoryError channel is
       a truthful refusal for it rather than an overrun. */
    if (len + US_SLACK > scratchcap) {
        w->err->result = LOADS_NO_MEMORY;
        w->err->reason = LOADS_REASON_NO_MEMORY;
        w->err->offset = (uint64_t)quote + 1;
        return LOADS_NO_MEMORY;
    }

    saved = c->b;
    c->b = win;
#ifdef TAPE_WALK_STREAM
    /* The producer appends a block's escape positions when the grammar first
       needs that block, so the list's count at this body is its count now, not
       the value the walk was entered with. */
    nxp = *w->ps->nxp;
#endif
#ifdef TAPE_FUSED_ABLATE_EXPAND
    /* Diagnostic: deliver every body as source bytes, decoding none.  Valid
       documents keep the same event sequence; an escaped body is not expanded
       and the decoded-body scan does not run. */
    form = 1;
#else
    form = s2_string_body(c, body, len, scratch, &outn, xp, xj, nxp, NULL, NULL);
#endif
    c->b = saved;
    if (!form) {
        uint64_t off = c->e->off;
        /* The expander's refusal offset is the body-relative byte of the
           offending position: a control byte is that byte itself, while a
           malformed escape is refused at its backslash. */
        loads_reason reason = (off < c->n && c->b[off] < 0x20)
                                  ? LOADS_REASON_CONTROL_CHARACTER
                                  : LOADS_REASON_BAD_ESCAPE;
        return walk_invalid(w, reason, off);
    }
    if (form == 1) {
        p = c->b + quote + 1;
        pn = (size_t)len;
        span = LOADS_SPAN_INPUT;
    } else {
        /* The decoded body is the only place an escaped code point exists, and
           it is already scanned for the surrogate the expander may encode.  A
           lone surrogate is encoded as ED A0..BF by the expander; the raw
           document is RFC 3629-valid and every other decoded scalar is a
           well-formed encoding, so this three-byte shape is the only way a
           surrogate reaches the decoded body.  The same pass applies the
           noncharacter policy, which reads the same bytes. */
        size_t nc = 0, sur = 0;
        unsigned pol = tw_body_scan(scratch, outn, &nc, &sur);
        if (pol & TW_BODY_SURROGATE)
            return walk_invalid(w, LOADS_REASON_UNPAIRED_SURROGATE,
                               (uint64_t)quote + 1 + (uint64_t)sur);
        p = scratch;
        pn = outn;
        span = LOADS_SPAN_SCRATCH;
        nonchar = (pol & TW_BODY_NONCHARACTER) != 0;
        nonchar_at = nc;
    }
    EV(w, (uint64_t)quote + 1);
    /* After the token the walk would have counted: a body at the token limit
       is refused by the limit, exactly as a sink's policy refusal would be.
       The reported position is the source byte the expander read for the
       decoded one, which is the reference's position and not a decoded index. */
    if (nonchar)
        return walk_invalid(w, LOADS_REASON_NONCHARACTER,
                            tw_source_offset(win, quote, close, nonchar_at));
    if (is_key)
        return walk_sink(
            w,
            WALK_KEY(w, (uint64_t)quote + 1, (uint64_t)close, p, pn, span),
            (uint64_t)quote + 1);
    return walk_sink(
        w,
        WALK_STRING(w, (uint64_t)quote + 1, (uint64_t)close, p, pn, span),
        (uint64_t)quote + 1);
}

/* The pipelined walk's position window and its saved cursor.  `PipeEp` is
   the producer's view: the entry buffer is reused across blocks and rebased
   between calls, so every slot is addressed by absolute index and the walk
   holds nothing but `base`.  `PipeWalk` is the state a pause has to carry:
   the grammar's container stack, the entry and escape cursors, the token
   count, and which of the seven resume labels to re-enter. */
typedef struct {
    const uint32_t *buf;
    uint64_t staged;  /* entries readable at buf[0..staged) */
    uint64_t kend;    /* the index the walk pauses at; UINT64_MAX for the end */
} PipeEp;

typedef struct {
    uint32_t state;
    uint32_t sp;
    uint8_t frame;
    uint8_t stk[MAXD];
    uint64_t k, xj, tokens;
} PipeWalk;

enum {
    PP_ST_VALUE = 0,
    PP_ST_OBJ_FIRST,
    PP_ST_OBJ_KEY,
    PP_ST_EXPECT_COLON,
    PP_ST_ARR_FIRST,
    PP_ST_AFTER_VALUE
};

/* Not a loads_result: a call that reached the end of the staged window is
   neither a verdict nor a transport failure, and the driver is the only
   caller. */
#define PP_PAUSED ((loads_result)7)

/* The walk keeps its own register allocation and frame, as the measured
   producer's separate walk function does: each chunk is one call, and the
   driver's producer state does not compete with the grammar's.  `PP_INLINE`
   is the diagnostic build that flattens the two together. */
#ifdef PP_INLINE
#define PP_WALK_ATTR static __attribute__((always_inline)) inline
#else
#define PP_WALK_ATTR static __attribute__((noinline))
#endif
PP_WALK_ATTR loads_result
leanllvm_json_walk_pipe(PipeWalk *pw, const PipeEp *ep,
                        const uint8_t *doc, const uint8_t *win, uint64_t n,
                        const uint32_t *xp, uint64_t nxp,
                        uint8_t *scratch, uint64_t scratchcap,
                        const loads_limits *lim,
                        const loads_sink *sink, loads_error *err) {
    uint64_t k = pw->k, xj = pw->xj, tokens = pw->tokens;
    uint8_t *stk = pw->stk;
    uint32_t sp = pw->sp;
    uint8_t frame = pw->frame;
    uint32_t p = 0;
    OdCur c;
    Err e;
    Walk w;
    uint64_t depth_lim;
    const uint8_t *b = doc;

    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;

    w.err = err;
    w.sink = sink;
#ifdef TAPE_WALK_DIRECT
    w.tw = sink->ctx;
#endif
#ifdef TAPE_WALK_STREAM
    w.ps = ps;
#endif
    w.tokens = tokens;
    w.max_tokens = lim->max_tokens;
    /* The compiled container capacity bounds the request: a document deeper
       than min(max_depth, MAXD) is refused at the bracket that would exceed
       it (`loads.h`). */
    depth_lim = lim->max_depth < (uint64_t)MAXD ? lim->max_depth : (uint64_t)MAXD;

    e.ok = 1;
    e.off = 0;
    e.msg = "ok";
    memset(&c, 0, sizeof c);
    c.b = b;
    c.n = n;
    c.ix = ep->buf;
    c.nix = ep->staged;
    c.e = &e;

    /* Re-enter at the state the previous call paused in.  All six resume
       labels are state heads: nothing but `PipeWalk` is live across them, so
       a saved state is the whole resume information. */
    switch (pw->state) {
    case PP_ST_OBJ_FIRST:    goto obj_first;
    case PP_ST_OBJ_KEY:      goto obj_key;
    case PP_ST_EXPECT_COLON: goto expect_colon;
    case PP_ST_ARR_FIRST:    goto arr_first;
    case PP_ST_AFTER_VALUE:  goto after_value;
    default:                 goto value;
    }

#define PP_PAUSE(st)                                                          \
    do {                                                                      \
        pw->state = (st);                                                     \
        pw->k = k;                                                            \
        pw->xj = xj;                                                          \
        pw->tokens = tokens;                                                  \
        pw->sp = sp;                                                          \
        pw->frame = frame;                                                    \
        return PP_PAUSED;                                                     \
    } while (0)

/* A diagnostic build (`PP_NOCHECK`) prices the boundary tests by removing
   them: the walk then runs the whole staged window in one call, as the
   sequential producer does. */
#ifdef PP_NOCHECK
#define PP_CHECK(st) ((void)0)
#else
#define PP_CHECK(st) do { if (k >= ep->kend) PP_PAUSE(st); } while (0)
#endif

value:
    PP_CHECK(PP_ST_VALUE);
    /* A value position: with the entry stream exhausted the walk reaches its
       end-of-stream rule, which reports the document's length. */
    if (EP_EMPTY(&w)) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, n);
    p = EP_TAKE(&w);
    if (b[p] == '{') {
        if ((uint64_t)sp >= depth_lim)
            return walk_limit(&w, LOADS_REASON_DEPTH_EXCEEDED, p);
        if (sp) stk[sp - 1] = frame;
        frame = 0;
        sp++;
        EV(&w, p);
        {
            loads_result r =
                walk_sink(&w, WALK_OPEN_OBJECT(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto obj_first;
    }
    if (b[p] == '[') {
        if ((uint64_t)sp >= depth_lim)
            return walk_limit(&w, LOADS_REASON_DEPTH_EXCEEDED, p);
        if (sp) stk[sp - 1] = frame;
        frame = 1;
        sp++;
        EV(&w, p);
        {
            loads_result r =
                walk_sink(&w, WALK_OPEN_ARRAY(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto arr_first;
    }
    if (b[p] == '"') goto string_value;
    goto scalar;

obj_first:
    PP_CHECK(PP_ST_OBJ_FIRST);
    /* An object's first member: `}` closes it, a key opens it, and every other
       byte is a refusal at its own position. */
    if (EP_EMPTY(&w)) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, n);
    p = EP_PEEK(&w);
    if (b[p] == '}') {
        EP_SKIP(&w);
        EV(&w, p);
        {
            loads_result r =
                walk_sink(&w, WALK_CLOSE_OBJECT(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto close_obj;
    }
    if (b[p] != '"') return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, p);
    EP_SKIP(&w);
    goto key_body;

obj_key:
    PP_CHECK(PP_ST_OBJ_KEY);
    /* After a member's comma the next entry is a key. */
    if (EP_EMPTY(&w)) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, n);
    p = EP_PEEK(&w);
    if (b[p] != '"') return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, p);
    EP_SKIP(&w);
key_body:
    {
        uint32_t close;
        loads_result r;
        if (EP_EMPTY(&w))
            return walk_invalid(&w, LOADS_REASON_UNTERMINATED_STRING, p);
        close = EP_TAKE(&w);
        c.k = k;
        if (close >= n) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, p);
        r = walk_body(&w, &c, win, scratch, scratchcap, xp, &xj, nxp, p, close,
                      1);
        if (r != LOADS_OK) return r;
    }
    goto expect_colon;

string_value:
    {
        uint32_t close;
        loads_result r;
        if (EP_EMPTY(&w))
            return walk_invalid(&w, LOADS_REASON_UNTERMINATED_STRING, p);
        close = EP_TAKE(&w);
        c.k = k;
        if (close >= n) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, p);
        r = walk_body(&w, &c, win, scratch, scratchcap, xp, &xj, nxp, p, close,
                      0);
        if (r != LOADS_OK) return r;
    }
    goto after_value;

expect_colon:
    PP_CHECK(PP_ST_EXPECT_COLON);
    if (EP_EMPTY(&w)) return walk_invalid(&w, LOADS_REASON_EXPECTED_COLON, n);
    p = EP_TAKE(&w);
    if (b[p] != ':') return walk_invalid(&w, LOADS_REASON_EXPECTED_COLON, p);
    goto value;

arr_first:
    PP_CHECK(PP_ST_ARR_FIRST);
    /* An array's first value: `]` closes it, everything else is a value. */
    if (EP_EMPTY(&w)) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_END, n);
    p = EP_PEEK(&w);
    if (b[p] == ']') {
        EP_SKIP(&w);
        EV(&w, p);
        {
            loads_result r =
                walk_sink(&w, WALK_CLOSE_ARRAY(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto close_arr;
    }
    goto value;

close_obj:
    sp--;
    if (sp) frame = stk[sp - 1];
    goto after_value;
close_arr:
    sp--;
    if (sp) frame = stk[sp - 1];
    goto after_value;

after_value:
    PP_CHECK(PP_ST_AFTER_VALUE);
    if (sp == 0) {
        /* The root value is complete: any further entry is a refusal at that
           entry's position, and an exhausted stream accepts. */
        if (!EP_EMPTY(&w))
            return walk_invalid(&w, LOADS_REASON_TRAILING_DATA, EP_PEEK(&w));
        goto accept;
    }
    if (EP_EMPTY(&w))
        return walk_invalid(&w,
                            frame ? LOADS_REASON_EXPECTED_CLOSE_BRACKET
                                  : LOADS_REASON_EXPECTED_CLOSE_BRACE,
                            n);
    p = EP_TAKE(&w);
    if (frame == 0) {
        if (b[p] == '}') {
            EV(&w, p);
            {
                loads_result r =
                    walk_sink(&w, WALK_CLOSE_OBJECT(&w, p), p);
                if (r != LOADS_OK) return r;
            }
            goto close_obj;
        }
        if (b[p] != ',') return walk_invalid(&w, LOADS_REASON_EXPECTED_COMMA, p);
        goto obj_key;
    }
    if (b[p] == ']') {
        EV(&w, p);
        {
            loads_result r =
                walk_sink(&w, WALK_CLOSE_ARRAY(&w, p), p);
            if (r != LOADS_OK) return r;
        }
        goto close_arr;
    }
    if (b[p] != ',') return walk_invalid(&w, LOADS_REASON_EXPECTED_COMMA, p);
    goto value;

scalar:
    {
        uint64_t ip = EP_EMPTY(&w) ? n : (uint64_t)EP_PEEK(&w);
        uint64_t ee = p;
        OdTok tok;
        tok.pos = p;
        tok.gap = 1;
        if (ip > p && !is_ws(b[ip - 1])) ee = ip;
        else while (ee < ip && !is_ws(b[ee])) ee++;
        tok.end = ee;
        c.k = k;
        {
            uint8_t c0 = b[p];
            if (c0 == '-' || (c0 >= '0' && c0 <= '9')) {
                size_t ei = 0;
                if (!num_grammar(b + p, ee - p, &ei)) {
                    e.off = p + ei;
                    EP_GAP(&w, &c, &tok);
                    return walk_invalid(&w, LOADS_REASON_BAD_NUMBER, e.off);
                }
                /* The sink receives the source lexeme; no value has been
                   computed here. */
                EV(&w, p);
                {
                    loads_result r = walk_sink(
                        &w, WALK_NUMBER(&w, p, b + p, (size_t)(ee - p)),
                        p);
                    if (r != LOADS_OK) return r;
                }
            } else {
                uint64_t lit;
                uint32_t ln;
                int is_bool;
                int val = 0;
                size_t ei = 0;
                if (c0 == 't')      { lit = NE_LIT_TRUE;  ln = 4; is_bool = 1; val = 1; }
                else if (c0 == 'f') { lit = NE_LIT_FALSE; ln = 5; is_bool = 1; val = 0; }
                else if (c0 == 'n') { lit = NE_LIT_NULL;  ln = 4; is_bool = 0; }
                else {
                    e.off = p;
                    EP_GAP(&w, &c, &tok);
                    return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, e.off);
                }
                if (!ne_lit(b + p, ee - p, lit, ln, &ei)) {
                    e.off = p + ei;
                    EP_GAP(&w, &c, &tok);
                    return walk_invalid(&w, LOADS_REASON_BAD_LITERAL, e.off);
                }
                EV(&w, p);
                {
                    loads_result r =
                        is_bool
                            ? walk_sink(&w,
                                        WALK_BOOLEAN(&w, p, val), p)
                            : walk_sink(&w, WALK_NULL(&w, p), p);
                    if (r != LOADS_OK) return r;
                }
            }
        }
        /* Anything between the scalar's first-whitespace end and the next entry
           is a second token in the same gap; the certified walk reaches it as
           another scalar and refuses it at that byte. */
        if (ee < ip) {
            uint64_t q = ee;
            while (q < ip && is_ws(b[q])) q++;
            if (q < ip) return walk_invalid(&w, LOADS_REASON_UNEXPECTED_BYTE, q);
        }
    }
    goto after_value;

accept:
    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;
    return LOADS_OK;
}
