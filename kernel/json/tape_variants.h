/* tape_variants.h -- output-ownership variants over `leanllvm_json_tape`.

   The producer is unchanged: every entry writes the same packed tape and the
   same outcome words.  See `tape_variants.c` for the ownership each one
   expresses and for the attribution arms' purpose.

   Both V1 and V2 return `status | count << 8`, because a document of `n` bytes
   has at most `n` records and `n` is below `2^30`, so the status and the count
   fit in one word.  The record count is explicit: neither entry changes a
   buffer's size.  A refusal's count is zero.

   ## V1 -- producer-retained

   The entry owns one buffer, grown to the largest tape seen so far and
   allocated at its full size.  A call returns the packed status and count, and
   `v1_view` hands back the buffer the records are in: the caller's reference is
   one of the object's owners, but the buffer is shared with the entry.  Its
   contents are valid only until the next V1 call on any document.  The producer
   is called with the document length as the record capacity, which
   `tape_native.h` guarantees is sufficient.

   ## V2 -- caller-owned

   `v2_alloc` returns a buffer allocated at `16 + 8 * n` bytes for an `n`-byte
   document; the caller keeps it and passes it borrowed to the entry.  The entry
   writes the header and the records into it and returns the packed status and
   count.  It does not change the buffer's size, so no shared object is mutated
   beyond the record bytes the contract grants.  The caller owns the buffer and
   may read it after the call.

   ## V3 -- session arena

   One C-owned arena, grown to the largest tape seen so far.  The entry writes
   the header and records there and returns the producer's status; the record
   count is read with `v3_count`, the structural fold with `v3_fold` (which
   stores the tag count) and `v3_tags`.  The document and the preceding value
   are ordering arguments each call, so a Lean compiler cannot evaluate these
   pure-looking externs once for the process.  Nothing is returned as a Lean
   object and no Lean-side structure is built.  The arena's contents are valid
   only until the next V3 call.
*/
#ifndef LEANLLVM_KERNEL_JSON_TAPE_VARIANTS_H
#define LEANLLVM_KERNEL_JSON_TAPE_VARIANTS_H

#include <lean/lean.h>
#include <stdint.h>

LEAN_EXPORT uint64_t leanllvm_json_tape_v1(lean_obj_arg input,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens);
LEAN_EXPORT lean_obj_res leanllvm_json_tape_v1_view(b_lean_obj_arg doc,
                                                    uint64_t packed);

LEAN_EXPORT lean_obj_res leanllvm_json_tape_v2_alloc(lean_obj_arg input);
LEAN_EXPORT uint64_t leanllvm_json_tape_v2(lean_obj_arg input,
                                           b_lean_obj_arg buf,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens);

LEAN_EXPORT uint64_t leanllvm_json_tape_v3(lean_obj_arg input,
                                           uint64_t max_input,
                                           uint64_t max_depth,
                                           uint64_t max_tokens);
LEAN_EXPORT uint64_t leanllvm_json_tape_v3_count(b_lean_obj_arg doc,
                                                  uint64_t status);
LEAN_EXPORT uint64_t leanllvm_json_tape_v3_fold(b_lean_obj_arg doc,
                                                uint64_t count,
                                                uint64_t status);
LEAN_EXPORT uint64_t leanllvm_json_tape_v3_tags(b_lean_obj_arg doc,
                                                uint64_t digest);
LEAN_EXPORT size_t leanllvm_json_tape_v3_addr(b_lean_obj_arg doc);

/* Attribution arms.  Not a contract. */
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_nop(lean_obj_arg input);
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_raw(lean_obj_arg input);
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_hdr(lean_obj_arg input);
LEAN_EXPORT lean_obj_res leanllvm_json_alloc_copy(lean_obj_arg input,
                                                  b_lean_obj_arg src);

#endif /* LEANLLVM_KERNEL_JSON_TAPE_VARIANTS_H */
