"""One document in a steady loop, for a per-document perf record."""
import os
import sys

import leanllvm_json_loads


def main():
    path = sys.argv[1]
    iters = int(sys.argv[2])
    cpu = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    os.sched_setaffinity(0, {cpu})
    data = open(path, "rb").read()
    fn = leanllvm_json_loads.loads
    sink = 0
    for _ in range(50):
        sink += len(fn(data))
    for _ in range(iters):
        sink += len(fn(data))
    print(sink)


if __name__ == "__main__":
    main()
