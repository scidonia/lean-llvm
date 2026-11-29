"""Marginal per-element construction cost on the real wheel and on yjson.

Each shape is a flat array of one value type.  The difference between a shape
of N elements and the empty array, minus the difference in deallocation,
divided by N, is that element's construction cost in the real (uninstrumented)
build.  Indicative against yjson on the same host and interface.
"""
import json
import os
import statistics
import sys
import time

import leanllvm_json_loads
import yjson

N = 20000


def vec(value, n=N):
    return ("[" + ",".join([value] * n) + "]").encode()


SHAPES = {
    "empty": b"[]",
    "str8": vec('"abcdefgh"'),
    "str32": vec('"' + "a" * 32 + '"'),
    "int7": vec("1234567"),
    "int19": vec("1234567890123456789"),
    "float": vec("12345.678"),
    "float_e": vec("1.2345e10"),
    "bool": vec("true"),
    "null": vec("null"),
    "obj2": vec('{"ab":1,"cd":2}'),
    "arr3": vec("[1,2,3]"),
}

REPS = {"empty": 2000}
DEFAULT_REPS = 25


def pin(cpu):
    os.sched_setaffinity(0, {cpu})


def median_call(fn, data, reps):
    xs = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        v = fn(data)
        xs.append(time.perf_counter_ns() - t0)
    return statistics.median(xs), v


def median_dealloc(fn, data, reps):
    xs = []
    for _ in range(reps):
        v = fn(data)
        t0 = time.perf_counter_ns()
        del v
        xs.append(time.perf_counter_ns() - t0)
    return statistics.median(xs)


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else None
    cpu = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    pin(cpu)
    arms = {"wheel": leanllvm_json_loads.loads, "yjson": yjson.loads}
    total = {name: len(data) for name, data in SHAPES.items()}
    res = {"n": N, "shapes": {}, "arms": {}}
    for name, data in SHAPES.items():
        reps = REPS.get(name, DEFAULT_REPS)
        res["shapes"][name] = {"bytes": len(data), "reps": reps, "arms": {}}
        for arm, fn in arms.items():
            fn(data)
            med, _v = median_call(fn, data, reps)
            dea = median_dealloc(fn, data, min(reps, 20))
            res["shapes"][name]["arms"][arm] = {
                "call_ns": med, "dealloc_ns": dea,
            }
    base = res["shapes"]["empty"]
    for arm in arms:
        b_call = base["arms"][arm]["call_ns"]
        b_dea = base["arms"][arm]["dealloc_ns"]
        for name in SHAPES:
            if name == "empty":
                continue
            row = res["shapes"][name]["arms"][arm]
            row["construct_ns_per_element"] = (
                (row["call_ns"] - b_call) - (row["dealloc_ns"] - b_dea)
            ) / N
            row["dealloc_ns_per_element"] = (row["dealloc_ns"] - b_dea) / N
            row["total_ns_per_element"] = (
                row["call_ns"] - b_call
            ) / N
    res["bytes_total"] = total
    text = json.dumps(res, indent=1)
    print(text)
    if out:
        with open(out, "w") as f:
            f.write(text + "\n")


if __name__ == "__main__":
    main()
