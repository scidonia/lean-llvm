/* ll_num_lexeme.c -- the shared materialiser's number read.

   The materialiser reads a number record's span once, and that read is where
   the RFC 8259 grammar belongs: both arms of the pair go through it, so the
   lexeme is validated once by the same code whichever parser produced the
   span.  The grammar is `tape_delivery.h`'s, the form the certified producer
   uses, so the language is `numLexB`'s by construction.

   The copy and the check share the read: the lexeme is copied into the value's
   bytes, and the grammar runs over those bytes.  The allocation's capacity is
   at least sixteen bytes so the bitmap form's one 16-byte load is always
   inside the object; a lexeme longer than sixteen takes the scalar form over
   exactly its own bytes.  Nothing here reads past the source span.

   A number token's span is non-empty, so an invalid lexeme is reported as the
   empty byte array.  The materialiser reads that as its refusal marker and
   abandons the walk; the pair then returns the certified parser's refusal of
   the same input. */
#include <lean/lean.h>

#include <stdint.h>
#include <string.h>

#include "tape_delivery.h"

LEAN_EXPORT lean_obj_res leanllvm_json_num_lexeme(b_lean_obj_arg arena,
                                                  uint64_t start,
                                                  uint64_t stop) {
    size_t n = (size_t)(stop - start);
    const uint8_t *src = lean_sarray_cptr(arena) + (size_t)start;
    size_t cap = n < 16 ? 16 : n;
    lean_object *out = lean_alloc_sarray(1, n, cap);
    uint8_t *dst = lean_sarray_cptr(out);

    memcpy(dst, src, n);
#ifndef NUMLEX_ABLATE
    if (!tape_num_ok(dst, (uint64_t)n))
        lean_sarray_set_size(out, 0);
#endif
    return out;
}

/* `-DNUMLEX_ABLATE` compiles the read without the grammar so the validated and
   unvalidated materialiser can be timed against each other; it is a diagnostic
   build only and every measured row uses the validated form. */
