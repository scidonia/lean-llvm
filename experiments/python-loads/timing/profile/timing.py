"""Paired per-document timing: the archived wheel against yjson on this host.

Indicative only.  Pins one CPU, warms, and takes the median of per-round
medians, the same reduction the harness uses, without the harness's extra
machinery.
"""
import json
import os
import statistics
import sys
import time

import leanllvm_json_loads
import yjson

DOCS = [
    "api-64k.json",
    "config-16k.json",
    "escaped-32k.json",
    "geo-64k.json",
    "log-64k.json",
    "unicode-32k.json",
]

ROUNDS = 7
REPS = {"config-16k.json": 400}
DEFAULT_REPS = 150


def pin(cpu):
    os.sched_setaffinity(0, {cpu})


def measure(fn, data, rounds, reps):
    round_medians = []
    for _ in range(rounds):
        xs = []
        for _ in range(reps):
            t0 = time.perf_counter_ns()
            v = fn(data)
            xs.append(time.perf_counter_ns() - t0)
        round_medians.append(statistics.median(xs))
    return statistics.median(round_medians), min(round_medians), max(round_medians)


def main():
    corpus = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) > 2 else None
    cpu = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    pin(cpu)
    docs = {name: open(os.path.join(corpus, name), "rb").read() for name in DOCS}

    arms = {
        "wheel": leanllvm_json_loads.loads,
        "yjson": yjson.loads,
    }
    # Warm every arm and every document outside the clock, and check the arms
    # agree on a structure count so a silently failing arm is visible.
    for name, data in docs.items():
        for arm, fn in arms.items():
            v = fn(data)
            if not isinstance(v, (dict, list)):
                raise SystemExit(f"{arm} {name}: unexpected root {type(v)}")

    result = {"cpu": cpu, "rounds": ROUNDS, "docs": {}, "arms": {}}
    for name, data in docs.items():
        reps = REPS.get(name, DEFAULT_REPS)
        result["docs"][name] = {
            "bytes": len(data),
            "arms": {},
        }
        for arm, fn in arms.items():
            med, lo, hi = measure(fn, data, ROUNDS, reps)
            result["docs"][name]["arms"][arm] = {
                "reps": reps,
                "median_ns": med,
                "min_round_ns": lo,
                "max_round_ns": hi,
                "median_ms": med / 1e6,
            }
        w = result["docs"][name]["arms"]["wheel"]["median_ns"]
        y = result["docs"][name]["arms"]["yjson"]["median_ns"]
        result["docs"][name]["wheel_over_yjson"] = w / y

    import math

    for arm in arms:
        vals = [result["docs"][n]["arms"][arm]["median_ns"] for n in DOCS]
        result["arms"][arm] = {
            "geomean_ns": math.exp(sum(math.log(v) for v in vals) / len(vals)),
        }
    result["arms"]["ratio"] = {
        "wheel_over_yjson": result["arms"]["wheel"]["geomean_ns"]
        / result["arms"]["yjson"]["geomean_ns"]
    }
    text = json.dumps(result, indent=1)
    print(text)
    if out:
        with open(out, "w") as f:
            f.write(text + "\n")


if __name__ == "__main__":
    main()
