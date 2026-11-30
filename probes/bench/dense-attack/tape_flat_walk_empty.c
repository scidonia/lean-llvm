/* tape_flat_walk_empty.c -- the empty-escape-list walk, built alone.

   The caller dispatches here when stage 1 found no escape-list position
   (`nxp == 0`): every string body then holds neither a backslash nor a
   control byte, so the list cursor cannot move and the body needs no
   validation.  The grammar, the records and the refusals are
   `tape_flat_walk.c`'s; this translation unit compiles that file once, with
   `FLAT_NO_ESCLIST` and nothing else in it.

   Its own translation unit and its own page-aligned section make the
   function's address fixed modulo the alignment: adding or removing unrelated
   code elsewhere in the producer cannot move it, and a dead-code change in
   the entry cannot change its code.  That is the property the previous
   measurement lacked -- its dense win tracked where the linker happened to
   place this machine.

   The empty list makes the validate-only body path constant: `form` is one
   and the decoded-body scan is dead, so the compiler folds it away.  The walk
   is built policy-free; the caller sends a document that holds a byte the
   noncharacter scan must see (`any_hi`) to the guarding walk instead. */
#define FLAT_WALK_NAME leanllvm_json_walk_flat_empty
#define FLAT_STAGE2_NAME stage2_flat_empty
#define FLAT_NO_ESCLIST 1
#ifndef FLAT_WALK_SECTION
#define FLAT_WALK_SECTION 1
#endif
#ifndef FLAT_WALK_ALIGN
#define FLAT_WALK_ALIGN 4096
#endif
#ifndef FLAT_POLICY
#define FLAT_POLICY 1
#endif
#include "tape_flat_walk.c"
