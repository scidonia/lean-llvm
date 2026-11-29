/* ll_simdjson_summary.h -- the simdjson 5.0.5 arm of the competitive benchmark.

   One call validates one whole JSON document and returns the agreed structural
   summary.  `ll_simdjson_lean.cc` exports it to Lean as
   `leanllvm_json_simdjson_summary` (and the parse-only entry as
   `leanllvm_json_simdjson_parse_only`), a single `@[extern]` call per document.

   ## The summary

   In document order, one tag per structural event, separators ignored:

     object open   0x7B
     object close  0x7D
     array open    0x5B
     array close   0x5D
     object key    0x6B
     string value  0x22
     number        0x23
     true          0x74
     false         0x66
     null          0x6E

   The digest is FNV-1a 64 over exactly those tag bytes, seeded at
   0xcbf29ce484222325 with multiplier 0x100000001B3; the event count is the
   number of tags (a container contributes two).  No span, string body or
   numeric value enters the digest.

   ## The call

     uint32_t ll_simdjson_summary(const uint8_t *bytes, size_t len,
                                  uint64_t *count, uint64_t *digest,
                                  uint32_t *error, uint64_t *offset);

   `bytes` is borrowed for the duration of the call.  `count`, `digest`,
   `error` and `offset` are written in every case; only status 0 has a summary.
   `error` is simdjson's raw `error_code`.  `offset` is 0 on success; on a
   refusal it is `UINT64_MAX` because the DOM API does not expose a byte
   offset.  The Lean wrapper (`ll_simdjson_lean.cc`) exports
   `leanllvm_json_simdjson_summary` with a borrowed input, per
   `StructuralArmB.lean`.

   Statuses are `ParseError`'s four outcomes in its own order, so the Lean
   wrapper decodes them without a translation table:

     0 ok            1 invalid         2 inputTooLong
     3 depthExceeded 4 outOfCapacity

   Limits are `Limits.default`: input over 1,048,576 bytes is refused before
   parsing (status 2); a leading UTF-8 BOM is refused (status 1, as Lean's
   `parseBytes` does and simdjson does not); the traversal refuses a value
   nested more than 128 deep (status 3); simdjson's own
   `CAPACITY`/`MEMALLOC` become status 4.  The parse is simdjson's full
   `dom::parser::parse`, so UTF-8 validity, escapes, numbers and trailing
   non-whitespace are checked, and the DOM is traversed to the last value.
   `number_as_string` keeps a big integer a number tag instead of
   `BIGINT_ERROR`.  One adapter limitation remains: a valid JSON number whose
   value is outside the binary64 range (for example `1e400`) is refused by
   simdjson's number conversion, where the reference parser accepts the token.
   No priority document contains one.

   ## Reuse and ownership

   One process-wide state: a retained `dom::parser` and a retained input buffer
   grown to the high-water mark.  Every call copies the caller's bytes into
   that buffer and zeroes `SIMDJSON_PADDING` bytes after them, then parses the
   padded view.  The copy and the padding are inside this call and therefore
   inside the timed region; nothing is parsed at load time.  Capacity is kept
   between calls (a reusable parser and scratch, as the arm may ship).
   `ll_simdjson_summary_release` drops the parser and the buffer; a process that
   exits needs no explicit teardown.  The adapter is single-threaded and takes
   no lock.
*/
#ifndef LL_SIMDJSON_SUMMARY_H
#define LL_SIMDJSON_SUMMARY_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
  LL_SIMDJSON_OK = 0,
  LL_SIMDJSON_INVALID = 1,
  LL_SIMDJSON_INPUT_TOO_LONG = 2,
  LL_SIMDJSON_DEPTH_EXCEEDED = 3,
  LL_SIMDJSON_OUT_OF_CAPACITY = 4
};

#define LL_SIMDJSON_MAX_INPUT 1048576u
#define LL_SIMDJSON_MAX_DEPTH 128u

#define LL_SIMDJSON_TAG_OBJECT_OPEN 0x7Bu
#define LL_SIMDJSON_TAG_OBJECT_CLOSE 0x7Du
#define LL_SIMDJSON_TAG_ARRAY_OPEN 0x5Bu
#define LL_SIMDJSON_TAG_ARRAY_CLOSE 0x5Du
#define LL_SIMDJSON_TAG_KEY 0x6Bu
#define LL_SIMDJSON_TAG_STRING 0x22u
#define LL_SIMDJSON_TAG_NUMBER 0x23u
#define LL_SIMDJSON_TAG_TRUE 0x74u
#define LL_SIMDJSON_TAG_FALSE 0x66u
#define LL_SIMDJSON_TAG_NULL 0x6Eu

#define LL_SIMDJSON_FNV_SEED 0xcbf29ce484222325ull
#define LL_SIMDJSON_FNV_PRIME 0x100000001b3ull

uint32_t ll_simdjson_summary(const uint8_t *bytes, size_t len,
                             uint64_t *count, uint64_t *digest,
                             uint32_t *error, uint64_t *offset);

/* Parse-only: the same copy, padding and parse, no walk.  On success
   `tape_bytes` is the DOM tape's size in bytes.  The traversal's 128-level
   policy is not applied here (the parse-only row is taken over the priority
   documents, all within it); simdjson's own depth error is still status 3. */
uint32_t ll_simdjson_parse_only(const uint8_t *bytes, size_t len,
                                uint64_t *tape_bytes, uint32_t *error,
                                uint64_t *offset);

void ll_simdjson_summary_release(void);

#ifdef __cplusplus
}
#endif

#endif /* LL_SIMDJSON_SUMMARY_H */
