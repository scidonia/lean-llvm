/* s1par.c -- stage 1 on a producer thread, the measured walk consuming batches.

   The measured producer (`kernel/json/tape_native.c`) classifies every 64-byte
   block, writes the document's whole entry-position array and escape list,
   validates UTF-8, and only then walks the positions.  This probe keeps the
   same stage-1 units, the same walk text and the same packed sink, and changes
   only where stage 1 runs and how its positions reach the walk:

     S    the staged control: the same batched producer runs to the end on the
          calling thread, then the same walk consumes the batches;
     T    a pthread runs the producer while the calling thread walks, over a
          bounded ring of batches; the ring's release/acquire handoffs and the
          producer's spin while the ring is full are inside the call;
     W    the same as T with one producer thread created before the timed
          region and reused across calls, so only the per-call handoff is paid;
     S1   the producer alone, UTF-8 included and no walk: the direct bracket on
          the stage term this lane asks about.

   Every arm writes `tape_native.c`'s records through `tape_walk.c`'s own walk,
   compiled here with `TAPE_WALK_STREAM` over `s1par_pos.h`'s position source.
   The stage-1 units and UTF-8 are the committed ones; the window, scratch and
   escape-list staging is `tape_native.c`'s.  Nothing in this file is used by
   the product entry. */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif

#include "s1par.h"

#include "s1par_pos.h"

#include "tape_bodyscan.h"
#include "tape_sink.h"
#include "utf8.h"

#include <pthread.h>
#include <sched.h>
#include <stdlib.h>
#include <string.h>

/* `stage2.c`'s decoder slack, `tape_native.c`'s staging bound. */
#define S1PAR_US_SLACK 64
#define S1PAR_PAD_BEFORE 3
#define S1PAR_PAD_AFTER 128

/* ------------------------------------------------------------- the sink -- */

typedef struct {
    uint64_t *rec;
    uint64_t cap;
    uint64_t count;
    const uint8_t *doc;
    uint64_t n;
    uint64_t prev_stop;
    uint64_t refuse_reason;
    uint64_t refuse_offset;
    int any_hi;
} TapeWriter;

#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))

static loads_sink_status tw_push(TapeWriter *t, uint64_t w) {
    if (t->count >= t->cap) return LOADS_SINK_ABORT;
    t->rec[t->count++] = w;
    return LOADS_SINK_OK;
}

static loads_sink_status tw_gap(TapeWriter *t, uint64_t start) {
    uint64_t q = t->prev_stop;
    while (q < start) {
        uint8_t c = t->doc[q];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { q++; continue; }
        if (c == ',') {
            if (tw_push(t, TW_REC(4, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else if (c == ':') {
            if (tw_push(t, TW_REC(5, q, q + 1)) != LOADS_SINK_OK)
                return LOADS_SINK_ABORT;
        } else {
            break;
        }
        q++;
    }
    return LOADS_SINK_OK;
}

static loads_sink_status tw_rec(TapeWriter *t, uint64_t tag, uint64_t start,
                                uint64_t stop) {
    loads_sink_status s = tw_gap(t, start);
    if (s != LOADS_SINK_OK) return s;
    s = tw_push(t, TW_REC(tag, start, stop));
    if (s != LOADS_SINK_OK) return s;
    t->prev_stop = stop;
    return LOADS_SINK_OK;
}

static loads_sink_status tw_open_object(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 2, o, o + 1);
}
static loads_sink_status tw_close_object(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 3, o, o + 1);
}
static loads_sink_status tw_open_array(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 0, o, o + 1);
}
static loads_sink_status tw_close_array(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 1, o, o + 1);
}

static loads_sink_status tw_policy(TapeWriter *t, uint64_t o, const uint8_t *p,
                                   size_t n) {
    size_t at, sur;
    if (t->any_hi <= 0) return LOADS_SINK_OK;
    if (tw_body_scan(p, n, &at, &sur) & TW_BODY_NONCHARACTER) {
        t->refuse_reason = TAPE_REJECT_NONCHARACTER;
        t->refuse_offset = o + (uint64_t)at;
        return LOADS_SINK_ABORT;
    }
    return LOADS_SINK_OK;
}

static loads_sink_status tw_body(TapeWriter *t, uint64_t o, uint64_t close,
                                 const uint8_t *p, size_t n, loads_span span) {
    /* `tape_native.c` runs the document prefilter only when a quote exists.
       The first body callback is the first moment the walk knows a quote does;
       running it here keeps the gate and its cost, and lets the producer's
       block loop occupy the other core meanwhile. */
    if (t->any_hi < 0) t->any_hi = tw_has_nonchar_byte(t->doc, t->n);
    if (span == LOADS_SPAN_INPUT) {
        loads_sink_status s = tw_policy(t, o, p, n);
        if (s != LOADS_SINK_OK) return s;
    }
    return tw_rec(t, 10, o - 1, close + 1);
}

static loads_sink_status tw_key(void *ctx, uint64_t o, uint64_t close,
                                const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status tw_string(void *ctx, uint64_t o, uint64_t close,
                                   const uint8_t *p, size_t n, loads_span span) {
    return tw_body((TapeWriter *)ctx, o, close, p, n, span);
}
static loads_sink_status tw_number(void *ctx, uint64_t o, const uint8_t *p,
                                   size_t n) {
    (void)p;
    return tw_rec((TapeWriter *)ctx, 9, o, o + (uint64_t)n);
}
static loads_sink_status tw_boolean(void *ctx, uint64_t o, int value) {
    return tw_rec((TapeWriter *)ctx, value ? 7 : 8, o, o + (value ? 4 : 5));
}
static loads_sink_status tw_null(void *ctx, uint64_t o) {
    return tw_rec((TapeWriter *)ctx, 6, o, o + 4);
}

static const loads_sink tape_writer_sink = {
    NULL,
    tw_open_object, tw_close_object, tw_open_array, tw_close_array,
    tw_key, tw_string, tw_number, tw_boolean, tw_null
};

/* The walk includes `tape_pos.h` under `TAPE_WALK_STREAM`; the guard makes it
   take this file's source instead. */
#define LEANLLVM_KERNEL_JSON_TAPE_POS_H 1
#define TAPE_WALK_DIRECT 1
#define TAPE_WALK_STREAM 1
#ifndef TAPE_WALK_STAGE2_NAME
#define TAPE_WALK_STAGE2_NAME s1par_stage2_lib
#endif
#include "s1par_walk_array.c"

/* --------------------------------------------------------------- staging -- */

static uint64_t s1par_reject_of(loads_reason r) {
    switch (r) {
    case LOADS_REASON_UNEXPECTED_END:        return TAPE_REJECT_UNEXPECTED_END;
    case LOADS_REASON_UNEXPECTED_BYTE:       return TAPE_REJECT_UNEXPECTED_BYTE;
    case LOADS_REASON_BAD_LITERAL:           return TAPE_REJECT_BAD_LITERAL;
    case LOADS_REASON_BAD_NUMBER:            return TAPE_REJECT_BAD_NUMBER;
    case LOADS_REASON_UNTERMINATED_STRING:   return TAPE_REJECT_UNTERMINATED_STRING;
    case LOADS_REASON_BAD_ESCAPE:            return TAPE_REJECT_BAD_ESCAPE;
    case LOADS_REASON_BAD_UTF8:              return TAPE_REJECT_BAD_UTF8;
    case LOADS_REASON_UNPAIRED_SURROGATE:    return TAPE_REJECT_UNPAIRED_SURROGATE;
    case LOADS_REASON_CONTROL_CHARACTER:     return TAPE_REJECT_CONTROL_CHARACTER;
    case LOADS_REASON_EXPECTED_COLON:        return TAPE_REJECT_EXPECTED_COLON;
    case LOADS_REASON_EXPECTED_COMMA:        return TAPE_REJECT_EXPECTED_COMMA;
    case LOADS_REASON_EXPECTED_CLOSE_BRACKET:return TAPE_REJECT_EXPECTED_CLOSE_BRACKET;
    case LOADS_REASON_EXPECTED_CLOSE_BRACE:  return TAPE_REJECT_EXPECTED_CLOSE_BRACE;
    case LOADS_REASON_TRAILING_DATA:         return TAPE_REJECT_TRAILING_DATA;
    case LOADS_REASON_BYTE_ORDER_MARK:       return TAPE_REJECT_BYTE_ORDER_MARK;
    case LOADS_REASON_NONCHARACTER:          return TAPE_REJECT_NONCHARACTER;
    default:                                 return TAPE_REJECT_NONE;
    }
}

static uint64_t s1par_literal_of(const uint8_t *b, uint64_t n, uint64_t off) {
    uint64_t i = off;
    if (n == 0) return 0;
    if (i >= n) i = n - 1;
    while (i > 0) {
        uint8_t c = b[i - 1];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) i--;
        else break;
    }
    if (b[i] == 'n') return 0;
    if (b[i] == 't') return 1;
    if (b[i] == 'f') return 2;
    return 0;
}

static int s1par_utf8_tail_complete(const uint8_t *b, uint64_t n) {
    uint64_t i, need, cont = 0;
    uint8_t c;
    if (n == 0) return 1;
    i = n - 1;
    while (i > 0 && (b[i] & 0xC0) == 0x80 && cont < 3) {
        i--;
        cont++;
    }
    c = b[i];
    if (c < 0x80) need = 1;
    else if (c >= 0xC2 && c <= 0xDF) need = 2;
    else if (c >= 0xE0 && c <= 0xEF) need = 3;
    else if (c >= 0xF0 && c <= 0xF4) need = 4;
    else return 0;
    return (n - i) == need;
}

/* --------------------------------------------------------- the producer -- */

/* One batch's stage-1 work, then the producer's own UTF-8 stage.  `q` NULL is
   the staged form, which writes each batch into its own `seq_slots` entry. */
static void s1par_producer_body(PosStream *ps, S1ParQueue *q) {
    uint64_t idx = 0, b = 0;

    while (b < ps->nblk) {
        S1ParSlot *s;
        uint64_t nb;
        if (q) {
            for (;;) {
                uint64_t tail;
                if (atomic_load_explicit(&q->stop, memory_order_acquire))
                    goto stopped;
                tail = atomic_load_explicit(&q->tail, memory_order_acquire);
                if (idx - tail < q->nslots) break;
                S1PAR_RELAX();
            }
            s = &q->slots[idx % q->nslots];
        } else {
            s = &ps->seq_slots[idx];
        }
        nb = ps->batch;
        if (nb > ps->nblk - b) nb = ps->nblk - b;
        if (ps->ent_mode)
            s1par_produce_ent(ps, s, b, nb, &ps->xp_count);
        else
            s1par_produce(ps, s, b, nb, &ps->xp_count);
        b += nb;
        if (q) atomic_store_explicit(&q->head, idx + 1, memory_order_release);
        idx++;
    }
    if (q) {
        atomic_store_explicit(&q->head, q->nbatches + 1, memory_order_release);
        atomic_store_explicit(&q->eof, 1, memory_order_release);
    }

    /* The UTF-8 stage is stage 1's and runs on the producer's core.  In the
       threaded forms the consumer is already walking; in the staged form it
       runs before the walk, as in `tape_native.c`. */
    ps->utf8_bad =
        (leanllvm_json_utf8(ps->win, ps->n, 0) != 0) ||
        !s1par_utf8_tail_complete(ps->win, ps->n);
    return;

stopped:
    if (q) {
        atomic_store_explicit(&q->eof, 1, memory_order_release);
        atomic_store_explicit(&q->head, q->nbatches + 1, memory_order_release);
    }
}

/* ---------------------------------------------------------- thread arms -- */


static void s1par_pin_cpu(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    (void)pthread_setaffinity_np(pthread_self(), sizeof set, &set);
}

typedef struct {
    PosStream *ps;
    S1ParQueue *q;
    int cpu;
} S1ParThreadArg;

static void *s1par_thread_main(void *p) {
    S1ParThreadArg *a = (S1ParThreadArg *)p;
    if (a->cpu >= 0) s1par_pin_cpu(a->cpu);
    s1par_producer_body(a->ps, a->q);
    return NULL;
}

/* The warm pair: one producer thread for the process, one handoff per call. */
typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t job_cv;
    pthread_cond_t done_cv;
    int have_job;
    int done;
    int quit;
    int pcpu;
    PosStream *ps;
    S1ParQueue *q;
} S1ParWarm;

static S1ParWarm s1par_warm;
static pthread_t s1par_warm_tid;
static int s1par_warm_started;

static void *s1par_warm_main(void *unused) {
    (void)unused;
    s1par_pin_cpu(s1par_warm.pcpu);
    pthread_mutex_lock(&s1par_warm.mu);
    for (;;) {
        while (!s1par_warm.have_job && !s1par_warm.quit)
            pthread_cond_wait(&s1par_warm.job_cv, &s1par_warm.mu);
        if (s1par_warm.quit) break;
        {
            PosStream *ps = s1par_warm.ps;
            S1ParQueue *q = s1par_warm.q;
            s1par_warm.have_job = 0;
            pthread_mutex_unlock(&s1par_warm.mu);
            s1par_producer_body(ps, q);
            pthread_mutex_lock(&s1par_warm.mu);
            s1par_warm.done = 1;
            pthread_cond_signal(&s1par_warm.done_cv);
        }
    }
    pthread_mutex_unlock(&s1par_warm.mu);
    return NULL;
}

int s1par_warm_start(int pcpu) {
    if (s1par_warm_started) return 0;
    s1par_warm.pcpu = pcpu;
    if (pthread_mutex_init(&s1par_warm.mu, NULL) != 0) return -1;
    if (pthread_cond_init(&s1par_warm.job_cv, NULL) != 0) return -1;
    if (pthread_cond_init(&s1par_warm.done_cv, NULL) != 0) return -1;
    if (pthread_create(&s1par_warm_tid, NULL, s1par_warm_main, NULL) != 0)
        return -1;
    s1par_warm_started = 1;
    return 0;
}

void s1par_warm_stop(void) {
    if (!s1par_warm_started) return;
    pthread_mutex_lock(&s1par_warm.mu);
    s1par_warm.quit = 1;
    pthread_cond_signal(&s1par_warm.job_cv);
    pthread_mutex_unlock(&s1par_warm.mu);
    pthread_join(s1par_warm_tid, NULL);
    pthread_cond_destroy(&s1par_warm.done_cv);
    pthread_cond_destroy(&s1par_warm.job_cv);
    pthread_mutex_destroy(&s1par_warm.mu);
    s1par_warm_started = 0;
}

static void s1par_warm_submit(PosStream *ps, S1ParQueue *q) {
    pthread_mutex_lock(&s1par_warm.mu);
    s1par_warm.ps = ps;
    s1par_warm.q = q;
    s1par_warm.done = 0;
    s1par_warm.have_job = 1;
    pthread_cond_signal(&s1par_warm.job_cv);
    pthread_mutex_unlock(&s1par_warm.mu);
}

static void s1par_warm_join(void) {
    pthread_mutex_lock(&s1par_warm.mu);
    while (!s1par_warm.done) pthread_cond_wait(&s1par_warm.done_cv, &s1par_warm.mu);
    pthread_mutex_unlock(&s1par_warm.mu);
}

/* --------------------------------------------------------------- the run -- */

static void s1par_out_clear(tape_outcome *out) {
    out->status = TAPE_STATUS_OK;
    out->reason = TAPE_REJECT_NONE;
    out->found = 0;
    out->lit = 0;
    out->offset = 0;
    out->count = 0;
}

static uint64_t s1par_walk_outcome(loads_result r, TapeWriter *tw,
                                   loads_error *err, const uint8_t *data,
                                   uint64_t n, PosStream *ps,
                                   tape_outcome *out) {
    if (ps && ps->q && r != LOADS_OK &&
        atomic_load_explicit(&ps->q->stop, memory_order_acquire) == 0)
        atomic_store_explicit(&ps->q->stop, 1, memory_order_release);
    if (r == LOADS_OK) {
        out->status = TAPE_STATUS_OK;
        out->count = tw->count;
    } else if (r == LOADS_INVALID) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = s1par_reject_of(err->reason);
        out->offset = err->offset;
        if (out->reason == TAPE_REJECT_UNEXPECTED_BYTE)
            out->found = err->offset < n ? data[err->offset] : 0;
        else if (out->reason == TAPE_REJECT_BAD_LITERAL)
            out->lit = s1par_literal_of(data, n, err->offset);
    } else if (r == LOADS_LIMIT) {
        if (err->reason == LOADS_REASON_DEPTH_EXCEEDED) {
            out->status = TAPE_STATUS_DEPTH_EXCEEDED;
            out->offset = err->offset;
        } else {
            out->status = TAPE_STATUS_OUT_OF_CAPACITY;
            out->offset = err->offset;
        }
    } else if (r == LOADS_ABORTED) {
        if (tw->refuse_reason != 0) {
            out->status = TAPE_STATUS_INVALID;
            out->reason = tw->refuse_reason;
            out->offset = tw->refuse_offset;
        } else {
            out->status = TAPE_STATUS_OUT_OF_CAPACITY;
            out->offset = err->offset;
        }
    } else {
        out->status = TAPE_STATUS_NO_MEMORY;
    }
    return out->status;
}

/* Allocate the ring's slot structs and position storage as one block. */
static S1ParSlot *s1par_slots_alloc(uint64_t nslots, uint64_t batch,
                                   int ent_mode, void **base) {
    S1ParSlot *slots;
    uint64_t i;

    slots = (S1ParSlot *)calloc((size_t)nslots, sizeof *slots);
    if (!slots) return NULL;
    if (ent_mode) {
        uint64_t *ent = (uint64_t *)malloc((size_t)(nslots * batch) *
                                           sizeof *ent);
        if (!ent) {
            free(slots);
            return NULL;
        }
        for (i = 0; i < nslots; i++) slots[i].ent = ent + i * batch;
        *base = ent;
    } else {
        uint64_t words = nslots * (batch * 64 + 8);
        uint32_t *pos = (uint32_t *)malloc((size_t)words * sizeof *pos);
        if (!pos) {
            free(slots);
            return NULL;
        }
        for (i = 0; i < nslots; i++)
            slots[i].pos = pos + i * (batch * 64 + 8);
        *base = pos;
    }
    return slots;
}

uint64_t s1par_run(int arm, const uint8_t *data, uint64_t n,
                   uint64_t max_input, uint64_t max_depth, uint64_t max_tokens,
                   uint64_t *rec, uint64_t cap, tape_outcome *out,
                   const s1par_cfg *cfg) {
    uint64_t nblk, xp_words, scratch_bytes, window_bytes, bytes;
    uint64_t nbatches, nslots, batch;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    S1ParSlot *slots = NULL;
    void *slot_base = NULL;
    uint32_t *expbuf = NULL;
    S1ParQueue q;
    PosStream ps;
    TapeWriter tw;
    loads_limits lim;
    loads_error err;
    pthread_t tid;
    S1ParThreadArg targ;
    loads_result r;
    int walked = 0;

    s1par_out_clear(out);

    if (n > max_input || n > TAPE_INPUT_BOUND) {
        out->status = TAPE_STATUS_INPUT_TOO_LONG;
        out->offset = n;
        return out->status;
    }
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BYTE_ORDER_MARK;
        return out->status;
    }

    batch = cfg->batch ? cfg->batch : 64;
    nblk = (n + 63) >> 6;
    nbatches = nblk ? (nblk + batch - 1) / batch : 0;

    /* `tape_native.c`'s staging bounds, plus the ring. */
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + S1PAR_US_SLACK;
    window_bytes = S1PAR_PAD_BEFORE + n + S1PAR_PAD_AFTER;
    bytes = xp_words * 4 + scratch_bytes + window_bytes + 64;
    if (bytes > (uint64_t)SIZE_MAX) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    mem = (unsigned char *)malloc((size_t)bytes);
    if (!mem) {
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }
    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    scratch = (uint8_t *)at;
    at += scratch_bytes;
    window = (uint8_t *)at;
    win = window + S1PAR_PAD_BEFORE;

    memset(window, 0, S1PAR_PAD_BEFORE);
    memset((uint8_t *)win + n, 0, S1PAR_PAD_AFTER);
    memcpy(window + S1PAR_PAD_BEFORE, data, (size_t)n);

    memset(&ps, 0, sizeof ps);
    ps.win = win;
    ps.n = n;
    ps.nblk = nblk;
    ps.batch = batch;
    ps.xp = xp;
    ps.nxp = &ps.xp_pub;
    ps.xp_pub = 0;

    ps.ent_mode = (arm == S1PAR_E || arm == S1PAR_ES);
    if (ps.ent_mode) {
        expbuf = (uint32_t *)malloc((size_t)(batch * 64 + 8) *
                                    sizeof *expbuf);
        if (!expbuf) {
            free(mem);
            out->status = TAPE_STATUS_NO_MEMORY;
            return out->status;
        }
        ps.expbuf = expbuf;
    }

    if (arm == S1PAR_S1 || arm == S1PAR_S || arm == S1PAR_ES) {
        nslots = (arm == S1PAR_S1) ? 1 : nbatches;
        if (nslots == 0) nslots = 1;
        slots = s1par_slots_alloc(nslots, batch, ps.ent_mode, &slot_base);
        if (!slots) {
            free(expbuf);
            free(mem);
            out->status = TAPE_STATUS_NO_MEMORY;
            return out->status;
        }
        if (arm == S1PAR_S1) {
            uint64_t b = 0;
            while (b < nblk) {
                uint64_t nb = batch;
                if (nb > nblk - b) nb = nblk - b;
                s1par_produce(&ps, &slots[0], b, nb, &ps.xp_count);
                b += nb;
            }
            ps.utf8_bad =
                (leanllvm_json_utf8(win, n, 0) != 0) ||
                !s1par_utf8_tail_complete(win, n);
            out->status = TAPE_STATUS_OK;
            out->count = 0;
            free(expbuf);
            free(slot_base);
            free(slots);
            free(mem);
            return out->status;
        }
        ps.seq_slots = slots;
        ps.seq_n = nbatches;
        ps.next_blk = 0;
    } else {
        nslots = cfg->slots ? cfg->slots : 8;
        if (nslots > nbatches) nslots = nbatches;
        if (nslots < 1) nslots = 1;
        slots = s1par_slots_alloc(nslots, batch, ps.ent_mode, &slot_base);
        if (!slots) {
            free(expbuf);
            free(mem);
            out->status = TAPE_STATUS_NO_MEMORY;
            return out->status;
        }
        q.slots = slots;
        q.nslots = nslots;
        q.nbatches = nbatches;
        atomic_init(&q.head, 0);
        atomic_init(&q.tail, 0);
        atomic_init(&q.eof, 0);
        atomic_init(&q.stop, 0);
        ps.q = &q;
    }

    lim.max_input_bytes = max_input;
    lim.max_depth = max_depth;
    lim.max_tokens = max_tokens;

    tw.rec = rec;
    tw.cap = cap;
    tw.count = 0;
    tw.doc = data;
    tw.n = n;
    tw.prev_stop = 0;
    tw.refuse_reason = 0;
    tw.refuse_offset = 0;
    tw.any_hi = -1;

    if (arm == S1PAR_S || arm == S1PAR_ES) {
        s1par_producer_body(&ps, NULL);
    } else if (arm == S1PAR_T || arm == S1PAR_E) {
        targ.ps = &ps;
        targ.q = &q;
        targ.cpu = cfg->pcpu;
        if (pthread_create(&tid, NULL, s1par_thread_main, &targ) != 0) {
            free(expbuf);
            free(slot_base);
            free(slots);
            free(mem);
            out->status = TAPE_STATUS_NO_MEMORY;
            return out->status;
        }
    } else if (arm == S1PAR_W) {
        s1par_warm_submit(&ps, &q);
    } else {
        free(expbuf);
        free(slot_base);
        free(slots);
        free(mem);
        out->status = TAPE_STATUS_NO_MEMORY;
        return out->status;
    }

    {
        loads_sink sink = tape_writer_sink;
        sink.ctx = &tw;
        r = leanllvm_json_walk_array(&ps, data, win, n, NULL, 0, scratch,
                                      scratch_bytes, &lim, &sink, &err);
        walked = 1;
        s1par_walk_outcome(r, &tw, &err, data, n, &ps, out);
    }

    if (arm == S1PAR_T) {
        pthread_join(tid, NULL);
    } else if (arm == S1PAR_W) {
        s1par_warm_join();
    }

    /* UTF-8 is stage 1's and its refusal wins over an acceptance, exactly as
       `tape_native.c` returns before the walk when the stage rejects. */
    if (walked && ps.utf8_bad) {
        out->status = TAPE_STATUS_INVALID;
        out->reason = TAPE_REJECT_BAD_UTF8;
        out->offset = n;
        out->count = 0;
    }

    free(expbuf);
    free(slot_base);
    free(slots);
    free(mem);
    return out->status;
}
