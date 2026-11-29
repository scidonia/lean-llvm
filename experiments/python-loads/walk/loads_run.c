/* loads_run.c -- the frozen C entry of `loads.h`, staged over the derivative
   walk.

   This is the caller the walk never was: it applies the input limits, stages
   the two windows and the stage-1 buffers, runs the stage-1 validity units,
   and hands the entry stream to `leanllvm_json_walk`.  The walk itself still
   allocates nothing; every buffer below is this entry's and is released on
   every return.

   The document is never written and never becomes an owned copy for its own
   sake.  `win` is a zero-padded copy of it, because the stage-1 units and the
   escape expander read past the bytes they name (`utf8.h`, `escape.h`); the
   walk reads plain lexemes and bodies from `doc`, so the sink's INPUT spans
   borrow the caller's bytes and `win` is never an output surface.

   Refusal order is `loads.h`'s: the length checks come before any byte is
   examined, a byte-order mark at offset 0 is `byte_order_mark`, the
   document-level UTF-8 verdict is `bad_utf8` with offset `n`, and every other
   refusal is the walk's.

   The UTF-8 tail.  `leanllvm_json_utf8` scans zero padding past the document,
   so with `n % 64 != 0` a truncated final character is rejected there.  With
   `n % 64 == 0` that position does not exist, and the unit states the
   document-level rule as finalisation's, not its own; `utf8_tail_complete`
   applies it.  The rest of the document is the unit's verdict, and a complete
   final sequence is the one thing its block scan cannot see at that boundary. */
#include "loads.h"

#include "entry.h"
#include "escape.h"
#include "s1_block.h"
#include "stage2_noevent.h"
#include "utf8.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* `stage2.c`'s decoder slack, which the walk's scratch capacity must cover for
   every body: the expander's run copies write at most this far past the
   decoded extent (`stage2.h`). */
#define LOADS_US_SLACK 64

/* Three zero bytes before the document (the UTF-8 DFA and the escape list read
   `p - 1 .. p - 3`) and enough zero bytes after it for the widest read of any
   unit: the UTF-8 stage reads to the 64-byte block boundary (`n + 63` bytes)
   and the escape expander reads 32 bytes past a body (`n + 30`). */
#define LOADS_PAD_BEFORE 3
#define LOADS_PAD_AFTER  128

/* The document's final character is complete.  Called only after the block
   scan accepted, so the bytes before the final lead are valid; this checks the
   one sequence the `n % 64 == 0` boundary can hide. */
static int utf8_tail_complete(const uint8_t *b, uint64_t n) {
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

static loads_result loads_fail(loads_error *err, loads_result result,
                               loads_reason reason, uint64_t offset) {
    err->result = result;
    err->reason = reason;
    err->offset = offset;
    return result;
}

loads_result loads_run(const uint8_t *data, size_t length,
                       const loads_limits *limits, const loads_sink *sink,
                       loads_error *err) {
    loads_limits lim = limits ? *limits : loads_limits_default;
    uint64_t n = (uint64_t)length;
    uint64_t nblk, ep_words, xp_words, scratch_bytes, window_bytes;
    uint64_t bytes;
    unsigned char *mem;
    uintptr_t at;
    uint32_t *ep;
    uint32_t *xp;
    uint8_t *scratch;
    uint8_t *window;
    const uint8_t *win;
    loads_result result;

    err->result = LOADS_OK;
    err->reason = LOADS_REASON_NONE;
    err->offset = 0;

    if (n >= (1ULL << 32))
        return loads_fail(err, LOADS_LIMIT, LOADS_REASON_INPUT_TOO_LONG, n);
    if (n > lim.max_input_bytes)
        return loads_fail(err, LOADS_LIMIT, LOADS_REASON_INPUT_TOO_LONG, n);
    if (n && data == NULL)
        return loads_fail(err, LOADS_INVALID, LOADS_REASON_UNEXPECTED_BYTE, 0);
    if (n >= 3 && data[0] == 0xEF && data[1] == 0xBB && data[2] == 0xBF)
        return loads_fail(err, LOADS_INVALID, LOADS_REASON_BYTE_ORDER_MARK, 0);

    /* Stage-1 capacities.  The entry emitters write up to seven slots past
       their counted stream in the last block (`entry.h`), and the escape list
       requires `*xn + 64 + 8` writable entries at every block (`escape.h`);
       one 64-byte block contributes at most 64 entries to either stream. */
    nblk = (n + 63) >> 6;
    ep_words = nblk * 64 + 8;
    xp_words = nblk * 64 + 72;
    scratch_bytes = n + LOADS_US_SLACK;
    window_bytes = LOADS_PAD_BEFORE + n + LOADS_PAD_AFTER;
    bytes = (ep_words + xp_words) * 4 + scratch_bytes + window_bytes + 32;
    if (bytes > (uint64_t)SIZE_MAX)
        return loads_fail(err, LOADS_NO_MEMORY, LOADS_REASON_NO_MEMORY, 0);

    mem = (unsigned char *)malloc((size_t)bytes);
    if (!mem)
        return loads_fail(err, LOADS_NO_MEMORY, LOADS_REASON_NO_MEMORY, 0);

    at = ((uintptr_t)mem + 15) & ~(uintptr_t)15;
    ep = (uint32_t *)at;
    at += (uintptr_t)ep_words * sizeof(uint32_t);
    at = (at + 15) & ~(uintptr_t)15;
    xp = (uint32_t *)at;
    at += (uintptr_t)xp_words * sizeof(uint32_t);
    scratch = (uint8_t *)at;
    at += (uintptr_t)scratch_bytes;
    window = (uint8_t *)at;
    win = window + LOADS_PAD_BEFORE;

    /* The padded window: zero before and after, the caller's bytes unchanged in
       the middle. */
    memset(window, 0, (size_t)window_bytes);
    if (n) memcpy(window + LOADS_PAD_BEFORE, data, (size_t)n);

    /* Stage 1, the assembled pipeline's block loop at arm b8 + escape list +
       the gated UTF-8 path (`pipeline.h`). */
    {
        s1_carry sc;
        s1_masks m;
        uint64_t prevS = 0, k = 0, nxp = 0, entw;
        uint64_t xcarry[2] = {0, 0}, i;

        memset(&sc, 0, sizeof sc);
        for (i = 0; i < nblk; i++) {
            const uint8_t *p = win + (i << 6);
            uint64_t S, ent, lim64;
            leanllvm_json_s1_masks(p, &sc, &m);
            S = ~(m.quote | m.delim | m.in_string | m.ws);
            ent = m.quote | (m.delim & ~m.in_string);
            ent |= S & ~((S << 1) | prevS);
            prevS = S >> 63;
            lim64 = n - (i << 6);
            if (lim64 < 64) ent &= (1ULL << lim64) - 1ULL;
            entw = ent;
            k = leanllvm_json_entry_b8(&entw, i, 1, ep, k);
            leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp,
                                      &nxp, xcarry);
        }

        if (leanllvm_json_utf8(win, n, 0) != 0 ||
            !utf8_tail_complete(win, n)) {
            free(mem);
            return loads_fail(err, LOADS_INVALID, LOADS_REASON_BAD_UTF8, n);
        }

        result = leanllvm_json_walk(data, win, n, ep, k, xp, nxp, scratch,
                                    scratch_bytes, &lim, sink, err);
    }

    free(mem);
    return result;
}
