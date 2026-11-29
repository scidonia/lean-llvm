/* TapeBaseline.cpp -- a native producer of the public entry's observation.

   The Lean entry `parseBytes Limits.default bs` returns a `Tape`: the caller's
   bytes and a `List Token`, where a token is a kind and a half-open byte span

     punct k [s,s+1)   null [s,s+4)   bool [s,s+4) / [s,s+5)
     number [s,e)      string [s,e)   -- the span carries the quotes

   and no payload: `docs/json-pipeline-performance.md` prices `decodeTape`
   outside the entry.  This binary produces that same observation natively, so
   the two arms can be compared on one measurement rather than on two APIs'
   different outputs.

   The scanner is simdjson 5.0.5's stage 1 (`dom_parser_implementation::stage1`
   in `stage1_mode::regular`), whose structural index is exactly the entry
   stream `kernel/json/stage2.h` describes: the six structural bytes, the
   opening quote of every string, and the first byte of every scalar.  It
   carries no closing quote and no scalar extent, so the tape is assembled by
   the second half of this file: a closing-quote scan per string, a number
   constituent run per number, and the literal's fixed length.  That split is
   the same one `docs/json-pipeline-performance.md`'s `s1w` row makes -- raw
   stage 1 plus the entry writer -- carried one step further to the spans the
   tape needs.

   What each arm materialises:

     stage1   the library's structural-index array, 4 bytes per token, inside
              the parser; the row counts it and discards it.
     tape     `stage1` plus a caller-staged array of 12 bytes per token
              (tag, start, stop), written in document order; the array is
              allocated once, outside the clock, and the tagged spans are the
              tape the Lean entry returns.
     tape-alloc
              the same, with the 12-bytes-per-token array allocated inside the
              timed call and freed after it, for a client that cannot stage a
              buffer across calls.

   Neither arm decodes a string body, converts a number, or builds a value
   tree: those are a client's `decodeTape`, which the Lean row also excludes.
   Neither arm validates the grammar the way `parseBytes` does; the refusals
   that a tape-only producer cannot make are stated in the transcript.

   The digest is `PublicProfile.lean`'s `tokenDigestOf`, byte for byte: FNV-1a
   over the document, then the marker byte 0x01, then each token's start and
   stop as four little-endian bytes followed by a kind byte (punct's own byte,
   `n`, `t`/`f`, `#`, `"`).  A row's `tape_fnv` is therefore comparable with
   the Lean instrument's `out_fnv`, and the harness refuses to report a timing
   row unless the two agree.

     tape-baseline [--reps N] [--scenario NAME] [--write-docs DIR]

   Exit status: 0 when every measured row was produced and every gate held;
   2 on a bad argument; 3 when a gate fails (header/implementation not the
   pinned release, a document of the wrong size, a tape that disagrees with
   itself across repetitions, or a token count that is not the structural-index
   count). */
#include "simdjson.h"

#include <cerrno>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <algorithm>
#include <vector>

#include <sys/stat.h>

#define PINNED_VERSION "5.0.5"

/* ------------------------------------------------------------- digests -- */
/* PublicProfile.lean's `fnvByte`, `fnvNat`, `fnvBytes`, `seed` and
   `tokenDigestOf`, transcribed.  They are comparison keys, not hashes. */
static const uint64_t seed = 14695981039346656037ull;

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
  return (h ^ (uint64_t)b) * 1099511628211ull;
}

static inline uint64_t fnv_nat(uint64_t h, uint32_t n) {
  h = fnv_byte(h, (uint8_t)(n & 0xFF));
  h = fnv_byte(h, (uint8_t)((n >> 8) & 0xFF));
  h = fnv_byte(h, (uint8_t)((n >> 16) & 0xFF));
  h = fnv_byte(h, (uint8_t)((n >> 24) & 0xFF));
  return h;
}

static uint64_t fnv_bytes(uint64_t h, const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) h = fnv_byte(h, p[i]);
  return h;
}

static void die(int code, const char *fmt, const char *a, const char *b) {
  std::fprintf(stderr, "tape-baseline: ");
  std::fprintf(stderr, fmt, a, b);
  std::fprintf(stderr, "\n");
  std::exit(code);
}

/* --------------------------------------------------------------- corpus -- */
/* PublicBench.lean's `arrayDoc`, `denseElem`, `escapedElem`, `numericElem` and
   `nestedElem`, transcribed so the documents are the same bytes: the rows'
   `doc_fnv` is the gate that says so. */
static std::string array_doc(const std::string &elem, size_t size) {
  size_t per = elem.size() + 1;
  size_t k = (size - 1) / per;
  size_t pad = size - (k * per + 1);
  std::string out;
  out.reserve(size);
  out.push_back('[');
  for (size_t i = 0; i + 1 < k; i++) {
    out += elem;
    out.push_back(',');
  }
  out += elem;
  out.append(pad, ' ');
  out.push_back(']');
  return out;
}

static const char *dense_elem = "{\"id\":123,\"ok\":true,\"n\":null}";
/* "a\u00E9\n\t\"\\b" as the Lean literal spells it: the backslashes are part of
   the document and are what the string scan has to step over. */
static const char *escaped_elem = "\"a\\u00E9\\n\\t\\\"\\\\b\"";
static const char *numeric_elem = "-12345678901234567890.5e-12";

static std::string nested_elem() {
  std::string s;
  s.append(64, '[');
  s.push_back('0');
  s.append(64, ']');
  return s;
}

static const size_t kMaxInput = 1048576; /* Limits.default.maxInput */

struct doc {
  const char *name;
  std::vector<uint8_t> bytes;
};

static std::vector<doc> corpus() {
  std::vector<doc> ds;
  {
    doc d{"dense-1m", {}};
    std::string s = array_doc(dense_elem, kMaxInput);
    d.bytes.assign(s.begin(), s.end());
    ds.push_back(std::move(d));
  }
  {
    doc d{"escaped-1m", {}};
    std::string s = array_doc(escaped_elem, kMaxInput);
    d.bytes.assign(s.begin(), s.end());
    ds.push_back(std::move(d));
  }
  {
    doc d{"numeric-1m", {}};
    std::string s = array_doc(numeric_elem, kMaxInput);
    d.bytes.assign(s.begin(), s.end());
    ds.push_back(std::move(d));
  }
  {
    doc d{"nested-1m", {}};
    std::string s = array_doc(nested_elem(), kMaxInput);
    d.bytes.assign(s.begin(), s.end());
    ds.push_back(std::move(d));
  }
  return ds;
}

/* ---------------------------------------------------------------- tape -- */
/* `NumConstituent` from LeanLLVM/JSON/Bytes.lean. */
static inline bool num_constituent(uint8_t b) {
  return (b >= '0' && b <= '9') || b == '.' || b == 'e' || b == 'E' ||
         b == '+' || b == '-';
}

/* Assemble one token per structural index into `out` as (tag, start, stop),
   in document order, and return the token count.  The index carries the
   opening quote of a string but neither its closing quote nor a scalar's end,
   so each is recovered here.  The documents this harness measures are valid,
   so a scan always finds its terminator; a malformed document is out of this
   arm's domain and the closing-quote scan would run to the end. */
static inline size_t build_tape(const uint8_t *doc, size_t n,
                                const uint32_t *idx, uint32_t nidx,
                                uint32_t *out) {
  size_t k = 0;
  for (uint32_t i = 0; i < nidx; i++) {
    uint32_t p = idx[i];
    uint8_t c = doc[p];
    uint8_t tag;
    uint32_t stop;
    switch (c) {
    case '{':
    case '}':
    case '[':
    case ']':
    case ',':
    case ':':
      tag = c;
      stop = p + 1;
      break;
    case '"': {
      size_t j = (size_t)p + 1;
      while (j < n) {
        if (doc[j] == '\\')
          j += 2;
        else if (doc[j] == '"') {
          j++;
          break;
        } else
          j++;
      }
      tag = 0x22;
      stop = (uint32_t)j;
      break;
    }
    case 't':
      tag = 0x74; /* 't' */
      stop = p + 4;
      break;
    case 'f':
      tag = 0x66; /* 'f' */
      stop = p + 5;
      break;
    case 'n':
      tag = 0x6E; /* 'n' */
      stop = p + 4;
      break;
    default: {
      size_t j = p;
      while (j < n && num_constituent(doc[j])) j++;
      tag = 0x23; /* '#' */
      stop = (uint32_t)j;
      break;
    }
    }
    out[3 * k + 0] = tag;
    out[3 * k + 1] = p;
    out[3 * k + 2] = stop;
    k++;
  }
  return k;
}

/* `tokenDigestOf`: FNV over the document, the 0x01 marker, then each token's
   start, stop and kind.  Read after the clock, exactly as the Lean instrument
   reads its digest. */
static uint64_t tape_digest(const uint8_t *doc, size_t n,
                            const uint32_t *tape, size_t ntok) {
  uint64_t h = fnv_byte(fnv_bytes(seed, doc, n), 0x01);
  for (size_t i = 0; i < ntok; i++) {
    h = fnv_nat(h, tape[3 * i + 1]);
    h = fnv_nat(h, tape[3 * i + 2]);
    h = fnv_byte(h, (uint8_t)tape[3 * i + 0]);
  }
  return h;
}

/* --------------------------------------------------------------- timing -- */
static inline uint64_t now_ns() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

struct stat_row {
  std::vector<uint64_t> t;
  uint64_t median() const { return pct(50); }
  uint64_t pct(int p) const {
    if (t.empty()) return 0;
    std::vector<uint64_t> s = t;
    std::sort(s.begin(), s.end());
    return s[(size_t)(p * (s.size() - 1)) / 100];
  }
  uint64_t lo() const {
    if (t.empty()) return 0;
    return *std::min_element(t.begin(), t.end());
  }
  uint64_t hi() const {
    if (t.empty()) return 0;
    return *std::max_element(t.begin(), t.end());
  }
};

static void print_row(const char *scenario, const char *variant,
                      const std::string &artifact, size_t bytes, size_t tokens,
                      const stat_row &st, const char *fnv_part,
                      const char *extra) {
  std::printf("scenario=%s variant=%s bytes=%zu tokens=%zu artifact_sha256=%s"
              " reps=%zu median_ns=%" PRIu64 " p25_ns=%" PRIu64
              " p75_ns=%" PRIu64 " min_ns=%" PRIu64 " max_ns=%" PRIu64
              " spread_ns=%" PRIu64 "%s%s\n",
              scenario, variant, bytes, tokens, artifact.c_str(), st.t.size(),
              st.median(), st.pct(25), st.pct(75), st.lo(), st.hi(),
              st.hi() - st.lo(), fnv_part, extra);
}

/* --------------------------------------------------------------- driver -- */
int main(int argc, char **argv) {
  int reps = 9;
  const char *only = NULL;
  const char *write_docs = NULL;

  for (int i = 1; i < argc; i++) {
    if (!std::strcmp(argv[i], "--reps") && i + 1 < argc) {
      reps = std::atoi(argv[++i]);
      if (reps < 1 || reps > 100000) die(2, "reps out of range %s%s", "", "");
    } else if (!std::strcmp(argv[i], "--scenario") && i + 1 < argc) {
      only = argv[++i];
    } else if (!std::strcmp(argv[i], "--write-docs") && i + 1 < argc) {
      write_docs = argv[++i];
    } else {
      die(2, "bad argument %s%s", argv[i], "");
    }
  }

  if (std::strcmp(SIMDJSON_VERSION, PINNED_VERSION) != 0) {
    std::fprintf(stderr, "tape-baseline: header is simdjson %s, not %s\n",
                 SIMDJSON_VERSION, PINNED_VERSION);
    return 3;
  }
  std::string impl(simdjson::get_active_implementation()->name());

  std::printf("instrument bench=tape-baseline reps=%d simdjson=%s"
              " implementation=%s\n",
              reps, SIMDJSON_VERSION, impl.c_str());
  std::printf("entry=parseBytes-equivalent observation=\"token (kind, start,"
              " stop) in document order\" maxInput=%zu reps=%d\n",
              kMaxInput, reps);

  std::vector<doc> docs = corpus();
  if (write_docs) {
    mkdir(write_docs, 0755);
    for (auto &d : docs) {
      std::string path = std::string(write_docs) + "/" + d.name + ".json";
      FILE *f = std::fopen(path.c_str(), "wb");
      if (!f) die(3, "cannot write %s%s", path.c_str(), std::strerror(errno));
      if (std::fwrite(d.bytes.data(), 1, d.bytes.size(), f) != d.bytes.size())
        die(3, "short write %s%s", path.c_str(), "");
      std::fclose(f);
    }
  }

  for (auto &d : docs) {
    if (only && std::strcmp(only, d.name) != 0) continue;
    const uint8_t *bytes = d.bytes.data();
    size_t n = d.bytes.size();
    if (n != kMaxInput) {
      std::fprintf(stderr, "tape-baseline: %s is %zu bytes, not the input limit\n",
                   d.name, n);
      return 3;
    }

    uint64_t doc_fnv = fnv_bytes(seed, bytes, n);

    /* simdjson's staging, outside the clock: the padded copy the stage-1 call
       requires.  It is not stage-1 work and it is not the tape's. */
    simdjson::padded_string ps(reinterpret_cast<const char *>(d.bytes.data()), d.bytes.size());
    simdjson::dom::parser parser;
    if (auto e = parser.allocate(ps.size(), parser.max_depth())) {
      std::fprintf(stderr, "tape-baseline: %s: allocate: %s\n", d.name,
                   simdjson::error_message(e));
      return 3;
    }

    /* Warm-up and the reference index every timed pass is gated against. */
    if (parser.implementation->stage1(
            reinterpret_cast<const uint8_t *>(ps.data()), ps.size(),
            simdjson::stage1_mode::regular) != simdjson::SUCCESS) {
      std::fprintf(stderr, "tape-baseline: %s: stage 1 refused the document\n",
                   d.name);
      return 3;
    }
    uint32_t nidx = parser.implementation->n_structural_indexes;
    const uint32_t *idx = parser.implementation->structural_indexes.get();

    /* The tape is at most one token per structural index; stage exactly that
       much for the caller-staged arm. */
    std::vector<uint32_t> staged((size_t)nidx * 3);
    size_t ntok = build_tape(bytes, n, idx, nidx, staged.data());
    if (ntok != nidx)
      die(3, "%s: token count disagrees with the structural index%s", d.name, "");
    uint64_t ref_fnv = tape_digest(bytes, n, staged.data(), ntok);

    /* Row: stage 1 alone. */
    stat_row s1;
    for (int r = 0; r < reps; r++) {
      uint64_t t0 = now_ns();
      auto e = parser.implementation->stage1(
          reinterpret_cast<const uint8_t *>(ps.data()), ps.size(),
          simdjson::stage1_mode::regular);
      uint32_t k = parser.implementation->n_structural_indexes;
      uint64_t t1 = now_ns();
      if (e != simdjson::SUCCESS || k != nidx)
        die(3, "%s: a timed stage-1 pass disagreed with the warm-up%s", d.name, "");
      s1.t.push_back(t1 - t0);
    }

    /* Row: stage 1 plus the caller-staged tape. */
    stat_row tap;
    for (int r = 0; r < reps; r++) {
      uint64_t t0 = now_ns();
      auto e = parser.implementation->stage1(
          reinterpret_cast<const uint8_t *>(ps.data()), ps.size(),
          simdjson::stage1_mode::regular);
      size_t k = build_tape(bytes, n, parser.implementation->structural_indexes.get(),
                            parser.implementation->n_structural_indexes,
                            staged.data());
      uint64_t t1 = now_ns();
      if (e != simdjson::SUCCESS || k != ntok)
        die(3, "%s: a timed tape pass disagreed with the warm-up%s", d.name, "");
      tap.t.push_back(t1 - t0);
    }
    /* The timed passes wrote the same tape: one digest over it, and the gate
       that makes the row comparable with the Lean instrument's `out_fnv`. */
    if (tape_digest(bytes, n, staged.data(), ntok) != ref_fnv)
      die(3, "%s: the timed tape differs from the reference tape%s", d.name, "");

    /* Row: stage 1 plus a tape allocated inside the call. */
    stat_row alloc;
    for (int r = 0; r < reps; r++) {
      uint64_t t0 = now_ns();
      auto e = parser.implementation->stage1(
          reinterpret_cast<const uint8_t *>(ps.data()), ps.size(),
          simdjson::stage1_mode::regular);
      uint32_t m = parser.implementation->n_structural_indexes;
      uint32_t *buf = (uint32_t *)std::malloc((size_t)m * 3 * sizeof(uint32_t));
      if (!buf) die(3, "%s: tape allocation failed%s", d.name, "");
      size_t k = build_tape(bytes, n, parser.implementation->structural_indexes.get(),
                            m, buf);
      uint64_t t1 = now_ns();
      std::free(buf);
      if (e != simdjson::SUCCESS || k != ntok)
        die(3, "%s: a timed allocated pass disagreed with the warm-up%s", d.name,
            "");
      alloc.t.push_back(t1 - t0);
    }

    char fnv_part[64];
    /* Sixteen digits, leading zeros included: `PublicProfile.lean`'s `hex`
       runs a fixed sixteen steps, so `refDigest` prints the same width.  The
       runner compares the two arms' digests as text. */
    std::snprintf(fnv_part, sizeof fnv_part, " out_fnv=%016" PRIx64, ref_fnv);
    std::printf("scenario_doc=%s bytes=%zu doc_fnv=%016" PRIx64
                " structurals=%u tokens=%zu tape_fnv=%016" PRIx64 "\n",
                d.name, n, doc_fnv, nidx, ntok, ref_fnv);

    print_row(d.name, "stage1", "tape-baseline", n, ntok, s1, "", "");
    print_row(d.name, "native-tape", "tape-baseline", n, ntok, tap, fnv_part, "");
    print_row(d.name, "native-tape-alloc", "tape-baseline", n, ntok, alloc,
              fnv_part, "");
    std::fflush(stdout);
  }
  return 0;
}
