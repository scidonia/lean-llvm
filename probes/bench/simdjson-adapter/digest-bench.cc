/* digest-bench.cc -- time the simdjson arm's two measured modes and name the
   kernel simdjson dispatches to on this host.

   Two rows per document, both through the same adapter entry points the Lean
   shim uses:

     parse-only           `ll_simdjson_parse_only`: the padded copy and
                          `dom::parser::parse`, ending when the DOM is ready.
     parse-plus-digest    `ll_simdjson_summary`: the same copy and parse, then
                          the DOM walk that emits the shared tags and folds
                          them.  (The walk and the fold are one pass; a
                          separate "walk without digest" row would differ only
                          by the FNV multiply.)

   `--rows FILE` holds `name<TAB>path` per line.  Every call is timed with
   CLOCK_MONOTONIC; the median of `--reps` samples is reported, one warmup
   document pass before sampling.  Nothing is pinned here: the caller pins
   with taskset, as the benchmark protocol requires.

   `--kernel` prints the active simdjson implementation before any timing:
   simdjson selects icelake/haswell/westmere/... from the CPU at load time, so
   a number without it is not reproducible across hosts.

   Build: see `build.sh` in this directory. */

#include "ll_simdjson_summary.h"

#include "simdjson.h"

#include <algorithm>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <string>
#include <vector>

namespace {

bool read_file(const std::string &path, std::vector<uint8_t> &out) {
  std::ifstream f(path, std::ios::binary);
  if (!f) return false;
  f.seekg(0, std::ios::end);
  const std::streamoff n = f.tellg();
  if (n < 0) return false;
  f.seekg(0, std::ios::beg);
  out.resize((size_t)n);
  if (n > 0) f.read(reinterpret_cast<char *>(out.data()), n);
  return (bool)f;
}

struct Split {
  std::string name;
  std::string path;
};

bool load_rows(const char *file, std::vector<Split> &rows) {
  std::ifstream f(file);
  if (!f) {
    std::fprintf(stderr, "digest-bench: cannot read %s\n", file);
    return false;
  }
  std::string line;
  while (std::getline(f, line)) {
    if (line.empty() || line[0] == '#') continue;
    const size_t tab = line.find('\t');
    if (tab == std::string::npos) {
      std::fprintf(stderr, "digest-bench: need name<TAB>path: %s\n", line.c_str());
      return false;
    }
    rows.push_back({line.substr(0, tab), line.substr(tab + 1)});
  }
  return true;
}

uint64_t now_ns() {
  timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

void print_kernel() {
  const simdjson::implementation *impl = simdjson::get_active_implementation();
  std::printf("kernel\tsimdjson\t%s\t%s\trequired_instruction_sets=0x%" PRIx64
              "\n",
              std::string(impl->name()).c_str(),
              std::string(impl->description()).c_str(),
              (uint64_t)impl->required_instruction_sets());
}

} // namespace

int main(int argc, char **argv) {
  const char *rows_file = nullptr;
  unsigned reps = 21;
  bool kernel = false;

  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "--rows" && i + 1 < argc) {
      rows_file = argv[++i];
    } else if (arg == "--reps" && i + 1 < argc) {
      reps = (unsigned)std::strtoul(argv[++i], nullptr, 10);
      if (reps == 0) reps = 1;
    } else if (arg == "--kernel") {
      kernel = true;
    } else {
      std::fprintf(stderr,
                   "usage: digest-bench [--kernel] [--rows FILE] [--reps N]\n");
      return 2;
    }
  }

  std::printf("simdjson\t%s\n", SIMDJSON_VERSION);
  if (kernel || rows_file) print_kernel();
  if (!rows_file) return 0;

  std::vector<Split> rows;
  if (!load_rows(rows_file, rows)) return 2;

  std::vector<uint64_t> samples;
  samples.reserve(reps);
  unsigned failures = 0;

  for (const Split &r : rows) {
    std::vector<uint8_t> bytes;
    if (!read_file(r.path, bytes)) {
      std::printf("FAIL\t%s\tunreadable\t%s\n", r.name.c_str(), r.path.c_str());
      ++failures;
      continue;
    }

    /* Parse-only. */
    uint64_t tape_bytes = 0, offset = 0;
    uint32_t error = 0;
    uint32_t status = ll_simdjson_parse_only(bytes.data(), bytes.size(),
                                             &tape_bytes, &error, &offset);
    if (status != LL_SIMDJSON_OK) {
      std::printf("FAIL\t%s\tparse-only\tstatus=%" PRIu32 "\terror=%" PRIu32 "\n",
                  r.name.c_str(), status, error);
      ++failures;
      continue;
    }
    samples.clear();
    for (unsigned i = 0; i < reps; ++i) {
      const uint64_t t0 = now_ns();
      status = ll_simdjson_parse_only(bytes.data(), bytes.size(), &tape_bytes,
                                      &error, &offset);
      const uint64_t t1 = now_ns();
      if (status != LL_SIMDJSON_OK) break;
      samples.push_back(t1 - t0);
    }
    if (status != LL_SIMDJSON_OK) {
      std::printf("FAIL\t%s\tparse-only\tnondeterministic\n", r.name.c_str());
      ++failures;
      continue;
    }
    std::sort(samples.begin(), samples.end());
    std::printf("row\tdoc=%s\tmode=parse-only\tbytes=%zu\ttape_bytes=%" PRIu64
                "\tn=%zu\tmin_ns=%" PRIu64 "\tmedian_ns=%" PRIu64 "\n",
                r.name.c_str(), bytes.size(), tape_bytes, samples.size(),
                samples.front(), samples[samples.size() / 2]);

    /* Parse plus the digest walk. */
    uint64_t count = 0, digest = 0;
    status = ll_simdjson_summary(bytes.data(), bytes.size(), &count, &digest,
                                 &error, &offset);
    if (status != LL_SIMDJSON_OK) {
      std::printf("FAIL\t%s\tparse-plus-digest\tstatus=%" PRIu32 "\terror=%" PRIu32 "\n",
                  r.name.c_str(), status, error);
      ++failures;
      continue;
    }
    samples.clear();
    for (unsigned i = 0; i < reps; ++i) {
      const uint64_t t0 = now_ns();
      status = ll_simdjson_summary(bytes.data(), bytes.size(), &count, &digest,
                                   &error, &offset);
      const uint64_t t1 = now_ns();
      if (status != LL_SIMDJSON_OK) break;
      samples.push_back(t1 - t0);
    }
    if (status != LL_SIMDJSON_OK) {
      std::printf("FAIL\t%s\tparse-plus-digest\tnondeterministic\n",
                  r.name.c_str());
      ++failures;
      continue;
    }
    std::sort(samples.begin(), samples.end());
    std::printf(
        "row\tdoc=%s\tmode=parse-plus-digest\tbytes=%zu\tcount=%" PRIu64
        "\tdigest=0x%016" PRIx64 "\tn=%zu\tmin_ns=%" PRIu64
        "\tmedian_ns=%" PRIu64 "\n",
        r.name.c_str(), bytes.size(), count, digest, samples.size(),
        samples.front(), samples[samples.size() / 2]);
  }

  ll_simdjson_summary_release();
  return failures == 0 ? 0 : 1;
}
