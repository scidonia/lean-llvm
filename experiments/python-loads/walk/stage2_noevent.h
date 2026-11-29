/* stage2_noevent.h -- the sink-driven stage-2 entry point.

   This unit is the experiment's derivative of the pinned no-event walk
   (`kernel/json/stage2_noevent.c`, blob f69366061255b01f9072ea49f9ae584e1e174217).
   The entry stream, the grammar, the number and literal rules and the first
   refusal offset of each are that unit's; what changes is the output surface.
   The walk no longer folds the event stream into three words.  It delivers one
   callback per container, key and value through the sink of `loads_sink.h`,
   before any value is aggregated, and it stops on the sink's failure channel.

   Two windows of the same document, both `n` bytes:

     doc  the caller's immutable bytes.  Plain string and key bodies and number
          lexemes are handed to the sink as spans borrowing this window
          (`LOADS_SPAN_INPUT`).  The walk never writes it.
     win  a private copy of `doc` with three zero bytes before it and at least
          96 zero bytes after it.  The stage-1 SIMD units and the escape
          expander read past the bytes they name (`utf8.h`, `escape.h`), so
          they run on this window.  The copy is byte-identical, so a position
          in either window is the same document offset.  An escaped body is
          decoded from this window because the expander's run copies read past
          the body; the decoded bytes are handed over as
          `LOADS_SPAN_SCRATCH`, valid only until the callback returns.

   The value layer is not here.  An integer lexeme and a fraction/exponent
   lexeme are the same event to this walk (a `number` callback with the source
   lexeme), and the sink decides between an exact integer and a binary64 and
   refuses overflow (README.md §3.3-§3.4).  Consequently this walk accepts the
   document `1e400`; the refusal is the sink's `float_overflow`.

   Policy deltas from the pinned walk that this unit owns:

     - an escaped surrogate is refused as `unpaired_surrogate` before its
       callback, because the expander encodes a lone surrogate rather than
       refusing it and README.md §3.1 forbids a surrogate in a result;
     - `max_depth` is the caller's bound clamped to the compiled container
       capacity, and the opening bracket that would exceed it is
       `depth_exceeded`;
     - `max_tokens` is checked before each callback, so the event that would be
       number `max_tokens + 1` is not delivered;
     - skipping the close callbacks of open containers on every refusal is
       ordinary here: a refusal returns, and the sink unwinds its own stack.

   On return `*err` is written and its `result` equals the return value. */
#ifndef LEANLLVM_PYLOADS_STAGE2_NOEVENT_H
#define LEANLLVM_PYLOADS_STAGE2_NOEVENT_H

#include <stdint.h>

#include "loads.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Walk `doc` using the entry stream `ep[0 .. nep)` and the stage-1 escape list
   `xp[0 .. nxp)` that `win` produced.  `scratch` carries `scratchcap` writable
   bytes; every reached body with source length `len` needs `len + US_SLACK`,
   and a caller that stages `n + US_SLACK` satisfies every body.  The walk
   allocates nothing, releases the GIL never, and enters Python never. */
loads_result leanllvm_json_walk(const uint8_t *doc, const uint8_t *win,
                                uint64_t n, const uint32_t *ep, uint64_t nep,
                                const uint32_t *xp, uint64_t nxp,
                                uint8_t *scratch, uint64_t scratchcap,
                                const loads_limits *lim,
                                const loads_sink *sink, loads_error *err);

#ifdef __cplusplus
}
#endif

#endif /* LEANLLVM_PYLOADS_STAGE2_NOEVENT_H */
