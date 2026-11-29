/* diag_simdjson.cc -- the phase probe's arm-B driver.

   A copy of `probes/bench/simdjson-adapter/ll_simdjson_summary.cc`'s state,
   copy, parse and walk, with three brackets and one ablation: the padded
   input buffer is retained (the measured adapter) or allocated per call
   (`SF`/`POF`), which is the same reuse question the native arm is asked.

   Treatments
     S     the measured arm B: retained parser and padded buffer, copy, parse,
           DOM walk
     SF    the same with the padded buffer allocated and freed per call
     PO    copy and parse, no walk (the parse-only row)
     POF   copy and parse with the fresh padded buffer

   The parser's internal DOM buffers are retained in every treatment, as they
   are in the adapter: `simdjson::dom::parser` grows them on demand and never
   returns them between documents. */
#include "diag_phases.h"

#include "simdjson.h"

#include <algorithm>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <memory>
#include <optional>
#include <string_view>
#include <sys/resource.h>
#include <vector>

/* The three brackets this driver reads. */
struct PhasesOut {
  uint64_t copy, parse, walk, total;
};

namespace {

constexpr uint64_t kMaxInput = 1048576;
constexpr uint32_t kMaxDepth = 128;
constexpr uint64_t kSeed = 0xcbf29ce484222325ULL;
constexpr uint64_t kPrime = 1099511628211ULL;

constexpr uint8_t kObjOpen = 0x7B, kObjClose = 0x7D;
constexpr uint8_t kArrOpen = 0x5B, kArrClose = 0x5D;
constexpr uint8_t kKey = 0x6B, kString = 0x22, kNumber = 0x23;
constexpr uint8_t kTrue = 0x74, kFalse = 0x66, kNull = 0x6E;

struct State {
  std::optional<simdjson::dom::parser> parser;
  std::unique_ptr<char[]> padded;
  size_t capacity = 0;
  uint64_t sink = 0;
};

State &state() {
  static State s;
  return s;
}

struct Summary {
  uint64_t digest = kSeed;
  uint64_t count = 0;
  uint32_t status = 0;
  uint64_t sink = 0;

  void tag(uint8_t t) {
    digest = (digest ^ (uint64_t)t) * kPrime;
    ++count;
  }
};

bool walk(simdjson::dom::element value, uint32_t remaining, Summary &out) {
  using simdjson::dom::array;
  using simdjson::dom::element_type;
  using simdjson::dom::object;

  if (remaining == 0) return false;

  switch (value.type()) {
  case element_type::NULL_VALUE:
    out.tag(kNull);
    return true;
  case element_type::BOOL: {
    bool b;
    if (value.get_bool().get(b)) return false;
    out.tag(b ? kTrue : kFalse);
    return true;
  }
  case element_type::INT64:
  case element_type::UINT64:
  case element_type::DOUBLE:
  case element_type::BIGINT:
    out.tag(kNumber);
    return true;
  case element_type::STRING: {
    std::string_view s;
    if (value.get_string().get(s)) return false;
    out.sink += (uint64_t)s.size() + (unsigned char)s.empty();
    out.tag(kString);
    return true;
  }
  case element_type::ARRAY: {
    array a;
    if (value.get_array().get(a)) return false;
    out.tag(kArrOpen);
    for (auto child : a) {
      if (!walk(child, remaining - 1, out)) return false;
    }
    out.tag(kArrClose);
    return true;
  }
  case element_type::OBJECT: {
    object o;
    if (value.get_object().get(o)) return false;
    out.tag(kObjOpen);
    for (auto field : o) {
      std::string_view key = field.key;
      out.sink += (uint64_t)key.size() + (unsigned char)key.empty();
      out.tag(kKey);
      if (!walk(field.value, remaining - 1, out)) return false;
    }
    out.tag(kObjClose);
    return true;
  }
  }
  return false;
}

} // namespace

/* The four treatments' one call.  `ph->copy/parse/walk` are filled; the rest
   of `diag_phases` stays zero because the brackets here are the three the
   adapter has. */
uint32_t diag_simdjson(const uint8_t *bytes, size_t len, int fresh, int do_walk,
                       uint64_t *count, uint64_t *digest, PhasesOut *ph) {
  State &s = state();
  simdjson::dom::element root;

  if (!s.parser) {
    s.parser.emplace();
    s.parser->threaded = false;
    s.parser->number_as_string(true);
    s.parser->set_max_capacity(kMaxInput + simdjson::SIMDJSON_PADDING);
  }

  const size_t needed = len + simdjson::SIMDJSON_PADDING;
  char *buf;

  uint64_t t0 = diag_tsc();
  if (fresh) {
    buf = new (std::nothrow) char[needed];
    if (!buf) return 3;
  } else {
    if (s.capacity < needed) {
      std::unique_ptr<char[]> freshbuf(new (std::nothrow) char[needed]);
      if (!freshbuf) return 3;
      s.padded = std::move(freshbuf);
      s.capacity = needed;
    }
    buf = s.padded.get();
  }
  if (len) std::memcpy(buf, bytes, len);
  std::memset(buf + len, 0, simdjson::SIMDJSON_PADDING);
  uint64_t t1 = diag_tsc();

  const simdjson::padded_string_view input(buf, len, needed);
  if (auto e = s.parser->parse(input).get(root)) {
    if (fresh) delete[] buf;
    return (e == simdjson::DEPTH_ERROR)
               ? 2
               : (e == simdjson::CAPACITY || e == simdjson::MEMALLOC ||
                  e == simdjson::OUT_OF_CAPACITY)
                     ? 3
                     : 1;
  }
  uint64_t t2 = diag_tsc();

  *count = 0;
  *digest = kSeed;
  if (do_walk) {
    Summary out;
    if (!walk(root, kMaxDepth, out)) {
      if (fresh) delete[] buf;
      return 1;
    }
    *count = out.count;
    *digest = out.digest;
    s.sink += out.sink;
  } else {
    /* Parse-only's observable: the DOM tape's word count. */
    *count = s.parser->doc.tape[0] & 0x00FFFFFFFFFFFFFFull;
  }
  uint64_t t3 = diag_tsc();
  if (fresh) delete[] buf;

  ph->copy = t1 - t0;
  ph->parse = t2 - t1;
  ph->walk = t3 - t2;
  ph->total = t3 - t0;
  return 0;
}

/* ------------------------------------------------------------------ main -- */

struct Doc {
  char name[128];
  uint8_t *bytes;
  size_t n;
  int have_expect;
  uint64_t expect_count, expect_digest;
};

static int read_file(const char *path, uint8_t **out, size_t *outn) {
  FILE *f = fopen(path, "rb");
  long sz;
  if (!f) return 0;
  fseek(f, 0, SEEK_END);
  sz = ftell(f);
  rewind(f);
  uint8_t *b = (uint8_t *)malloc((size_t)sz + 1);
  if (!b) { fclose(f); return 0; }
  if (sz > 0 && fread(b, 1, (size_t)sz, f) != (size_t)sz) {
    free(b); fclose(f); return 0;
  }
  fclose(f);
  b[sz] = 0;
  *out = b;
  *outn = (size_t)sz;
  return 1;
}

static void load_expect(const char *path, Doc *docs, int nd) {
  FILE *f = fopen(path, "r");
  char line[1024];
  if (!f) return;
  while (fgets(line, sizeof line, f)) {
    char p[512];
    unsigned long long bytes, count, digest;
    if (sscanf(line, "%511s %llu %llu %llx", p, &bytes, &count, &digest) != 4)
      continue;
    const char *base = strrchr(p, '/');
    base = base ? base + 1 : p;
    for (int i = 0; i < nd; i++)
      if (!strcmp(docs[i].name, base)) {
        docs[i].have_expect = 1;
        docs[i].expect_count = (uint64_t)count;
        docs[i].expect_digest = (uint64_t)digest;
      }
  }
  fclose(f);
}

static double now_ns() {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static double tsc_ghz() {
  double t0 = now_ns();
  uint64_t c0 = diag_tsc();
  double el = 0;
  while (el < 40e6) el = now_ns() - t0;
  uint64_t c1 = diag_tsc();
  return (double)(c1 - c0) / el;
}

static uint64_t median(std::vector<uint64_t> &v) {
  std::sort(v.begin(), v.end());
  return v[v.size() / 2];
}

static int64_t faults() {
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  return (int64_t)ru.ru_minflt;
}

int main(int argc, char **argv) {
  const char *list = NULL, *expect = NULL;
  int reps = 15, warm = 4;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--list") && i + 1 < argc) list = argv[++i];
    else if (!strcmp(argv[i], "--expect") && i + 1 < argc) expect = argv[++i];
    else if (!strcmp(argv[i], "--reps") && i + 1 < argc) reps = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--warmup") && i + 1 < argc) warm = atoi(argv[++i]);
    else { fprintf(stderr, "usage: %s --list F --expect F [--reps N]\n", argv[0]); return 2; }
  }
  if (!list || !expect) return 2;

  Doc docs[64];
  int nd = 0;
  FILE *lf = fopen(list, "r");
  char line[1024];
  if (!lf) return 2;
  while (fgets(line, sizeof line, lf) && nd < 64) {
    char name[128], path[768];
    if (sscanf(line, "%127s %767s", name, path) != 2) continue;
    memset(&docs[nd], 0, sizeof docs[nd]);
    snprintf(docs[nd].name, sizeof docs[nd].name, "%s", name);
    if (!read_file(path, &docs[nd].bytes, &docs[nd].n)) return 2;
    nd++;
  }
  fclose(lf);
  if (!nd) return 2;
  load_expect(expect, docs, nd);

  double ghz = tsc_ghz();
  printf("TSC_GHZ %.6f\n", ghz);
  printf("doc\tbytes\tcount\ttreatment\treps\ttotal_ns\tcopy\tparse\twalk"
         "\tminflt_per_call\tagree\n");

  struct Treat { const char *name; int fresh, walk; };
  static const Treat treats[4] = {
      {"S", 0, 1}, {"SF", 1, 1}, {"PO", 0, 0}, {"POF", 1, 0}};

  for (int di = 0; di < nd; di++) {
    Doc *d = &docs[di];

    for (int w = 0; w < warm; w++) {
      for (int ti = 0; ti < 4; ti++) {
        PhasesOut p;
        uint64_t c, dg;
        diag_simdjson(d->bytes, d->n, treats[ti].fresh, treats[ti].walk, &c, &dg, &p);
      }
    }

    static PhasesOut rows[4][64];
    uint64_t count = 0, digest = 0;
    for (int r = 0; r < reps; r++) {
      for (int k = 0; k < 4; k++) {
        int ti = (k + r) % 4;
        uint64_t c, dg;
        if (diag_simdjson(d->bytes, d->n, treats[ti].fresh, treats[ti].walk,
                          &c, &dg, &rows[ti][r]) == 0) {
          count = c;
          digest = dg;
        }
      }
    }

    for (int ti = 0; ti < 4; ti++) {
      std::vector<uint64_t> total, copy, parse, walkv;
      for (int r = 0; r < reps; r++) {
        total.push_back(rows[ti][r].total);
        copy.push_back(rows[ti][r].copy);
        parse.push_back(rows[ti][r].parse);
        walkv.push_back(rows[ti][r].walk);
      }
      int64_t f0 = faults();
      for (int r = 0; r < reps; r++) {
        PhasesOut p;
        uint64_t c, dg;
        diag_simdjson(d->bytes, d->n, treats[ti].fresh, treats[ti].walk, &c, &dg, &p);
      }
      int64_t f1 = faults();

      bool ok = d->have_expect && count == d->expect_count &&
                digest == d->expect_digest;
      printf("%s\t%zu\t%" PRIu64 "\t%s\t%d\t%.1f\t%.1f\t%.1f\t%.1f\t%.4f\t%s\n",
             d->name, d->n, count, treats[ti].name, reps,
             (double)median(total) / ghz, (double)median(copy) / ghz,
             (double)median(parse) / ghz, (double)median(walkv) / ghz,
             (double)(f1 - f0) / reps,
             d->have_expect ? (ok ? "yes" : "NO") : "absent");
    }
    fflush(stdout);
  }

  for (int i = 0; i < nd; i++) free(docs[i].bytes);
  return 0;
}
