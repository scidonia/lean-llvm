/* summary-check.cc -- drive the simdjson adapter over documents and compare it
   with an oracle table.

   Two modes, no timing:

     summary-check --rows  rows.tsv
         rows.tsv holds `name<TAB>path`; print one observation per line:
         `name<TAB>status<TAB>count<TAB>digest-hex<TAB>error<TAB>offset`.

     summary-check --check rows.tsv
         rows.tsv holds `name<TAB>path<TAB>ok<TAB>count<TAB>digest-hex` or
         `name<TAB>path<TAB>refuse<TAB>status-name<TAB>error-code-or-dash`;
         compare and print PASS/FAIL, exit 1 if any row failed.

   `--twice` runs every document twice and fails if the two observations
   differ, so a cached result cannot hide a second call.  Nothing is timed.

   Build: see `build.sh` in this directory. */

#include "ll_simdjson_summary.h"

#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

namespace {

const char *status_name(uint32_t s) {
  switch (s) {
  case LL_SIMDJSON_OK: return "ok";
  case LL_SIMDJSON_INVALID: return "invalid";
  case LL_SIMDJSON_INPUT_TOO_LONG: return "inputTooLong";
  case LL_SIMDJSON_DEPTH_EXCEEDED: return "depthExceeded";
  case LL_SIMDJSON_OUT_OF_CAPACITY: return "outOfCapacity";
  }
  return "unknown";
}

uint32_t status_of(const std::string &s) {
  if (s == "ok") return LL_SIMDJSON_OK;
  if (s == "invalid") return LL_SIMDJSON_INVALID;
  if (s == "inputTooLong") return LL_SIMDJSON_INPUT_TOO_LONG;
  if (s == "depthExceeded") return LL_SIMDJSON_DEPTH_EXCEEDED;
  if (s == "outOfCapacity") return LL_SIMDJSON_OUT_OF_CAPACITY;
  return UINT32_MAX;
}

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

struct Observation {
  uint32_t status;
  uint64_t count;
  uint64_t digest;
  uint32_t error;
  uint64_t offset;
};

Observation run(const std::vector<uint8_t> &bytes, bool parse_only) {
  Observation o{};
  if (parse_only) {
    o.status = ll_simdjson_parse_only(bytes.data(), bytes.size(), &o.count,
                                      &o.error, &o.offset);
  } else {
    o.status = ll_simdjson_summary(bytes.data(), bytes.size(), &o.count,
                                   &o.digest, &o.error, &o.offset);
  }
  return o;
}

std::vector<std::string> split_tab(const std::string &line) {
  std::vector<std::string> fields;
  size_t start = 0;
  for (;;) {
    const size_t tab = line.find('\t', start);
    if (tab == std::string::npos) {
      fields.push_back(line.substr(start));
      break;
    }
    fields.push_back(line.substr(start, tab - start));
    start = tab + 1;
  }
  return fields;
}

struct Row {
  std::string name;
  std::string path;
  uint32_t expect_status = UINT32_MAX;
  uint64_t expect_count = 0;
  uint64_t expect_digest = 0;
  uint32_t expect_error = UINT32_MAX;
};

bool load_rows(const char *file, bool with_expectation, std::vector<Row> &rows) {
  std::ifstream f(file);
  if (!f) {
    std::fprintf(stderr, "summary-check: cannot read %s\n", file);
    return false;
  }
  std::string line;
  size_t lineno = 0;
  while (std::getline(f, line)) {
    ++lineno;
    if (line.empty() || line[0] == '#') continue;
    auto fields = split_tab(line);
    Row r;
    if (fields.size() < 2) {
      std::fprintf(stderr, "summary-check: %s:%zu: need name<TAB>path\n", file,
                   lineno);
      return false;
    }
    r.name = fields[0];
    r.path = fields[1];
    if (with_expectation) {
      if (fields.size() < 5) {
        std::fprintf(stderr, "summary-check: %s:%zu: need five fields\n", file,
                     lineno);
        return false;
      }
      r.expect_status = status_of(fields[2]);
      if (r.expect_status == UINT32_MAX) {
        std::fprintf(stderr, "summary-check: %s:%zu: bad status %s\n", file,
                     lineno, fields[2].c_str());
        return false;
      }
      if (r.expect_status == LL_SIMDJSON_OK) {
        r.expect_count = std::strtoull(fields[3].c_str(), nullptr, 10);
        r.expect_digest = std::strtoull(fields[4].c_str(), nullptr, 16);
      } else if (fields[4] != "-") {
        r.expect_error = (uint32_t)std::strtoul(fields[4].c_str(), nullptr, 10);
      }
    }
    rows.push_back(std::move(r));
  }
  return true;
}

void print_observation(const Row &r, const Observation &o) {
  std::printf("%s\t%s\t%" PRIu64 "\t%016" PRIx64 "\t%" PRIu32 "\t%" PRIu64
              "\n",
              r.name.c_str(), status_name(o.status), o.count, o.digest, o.error,
              o.offset);
}

} // namespace

int main(int argc, char **argv) {
  const char *rows_file = nullptr;
  bool check = false;
  bool twice = false;
  bool parse_only = false;

  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "--rows" && i + 1 < argc) {
      rows_file = argv[++i];
      check = false;
    } else if (arg == "--check" && i + 1 < argc) {
      rows_file = argv[++i];
      check = true;
    } else if (arg == "--twice") {
      twice = true;
    } else if (arg == "--parse-only") {
      parse_only = true;
    } else {
      std::fprintf(stderr,
                   "usage: summary-check (--rows FILE | --check FILE) [--twice] [--parse-only]\n");
      return 2;
    }
  }
  if (!rows_file) {
    std::fprintf(stderr,
                 "usage: summary-check (--rows FILE | --check FILE) [--twice] [--parse-only]\n");
    return 2;
  }

  std::vector<Row> rows;
  if (!load_rows(rows_file, check, rows)) return 2;

  unsigned failures = 0;
  for (const Row &r : rows) {
    std::vector<uint8_t> bytes;
    if (!read_file(r.path, bytes)) {
      std::printf("FAIL\t%s\tunreadable\t%s\n", r.name.c_str(), r.path.c_str());
      ++failures;
      continue;
    }
    const Observation o = run(bytes, parse_only);
    if (twice) {
      const Observation again = run(bytes, parse_only);
      if (again.status != o.status || again.count != o.count ||
          again.digest != o.digest) {
        std::printf("FAIL\t%s\tnondeterministic\n", r.name.c_str());
        ++failures;
        continue;
      }
    }
    if (!check) {
      print_observation(r, o);
      continue;
    }

    const bool status_ok = o.status == r.expect_status;
    bool detail_ok = true;
    if (r.expect_status == LL_SIMDJSON_OK) {
      detail_ok = o.count == r.expect_count && o.digest == r.expect_digest;
    } else if (r.expect_error != UINT32_MAX) {
      detail_ok = o.error == r.expect_error;
    }

    if (status_ok && detail_ok) {
      std::printf("PASS\t%s\t%s\t%" PRIu64 "\t%016" PRIx64 "\n",
                  r.name.c_str(), status_name(o.status), o.count, o.digest);
    } else {
      std::printf(
          "FAIL\t%s\texpect=%s/%" PRIu64 "/%016" PRIx64
          "\tactual=%s/%" PRIu64 "/%016" PRIx64 "/err%" PRIu32 "\n",
          r.name.c_str(), status_name(r.expect_status), r.expect_count,
          r.expect_digest, status_name(o.status), o.count, o.digest, o.error);
      ++failures;
    }
  }

  ll_simdjson_summary_release();
  if (check) {
    std::printf("%zu rows, %u failed\n", rows.size(), failures);
  }
  return failures == 0 ? 0 : 1;
}
