"""In-call construction attribution for the archived wheel.

The wheel's builder is rebuilt from identical sources with only its callback
bodies wrapped in a tick pair.  Two builds are measured: one with rdtscp and
one with the vDSO clock, so a serialisation bias in the first is visible.

Per held-out document this reports the total call time, the per-type callback
ticks and counts, the deallocation cost of one complete value, the indirect
call floor of the sink, the size histograms of the returned containers, and a
measured delta for pre-sizing every container the document produced.
"""
import collections
import json
import os
import statistics
import sys
import time

HOME = os.path.expanduser("~")
sys.path.insert(0, os.path.join(HOME, "pyprof"))
sys.path.insert(0, os.path.join(HOME, "pyprof", "build"))

import presizeprobe  # noqa: E402

DOCS = [
    "api-64k.json",
    "config-16k.json",
    "escaped-32k.json",
    "geo-64k.json",
    "log-64k.json",
    "unicode-32k.json",
]

TYPES = [
    "open_object", "close_object", "open_array", "close_array",
    "key_input", "key_scratch", "string_input", "string_scratch",
    "int", "float", "boolean", "null",
]


def pin(cpu):
    os.sched_setaffinity(0, {cpu})


def calibrate_tsc():
    t0 = presizeprobe.tsc()
    n0 = time.perf_counter_ns()
    end = time.perf_counter() + 0.30
    while time.perf_counter() < end:
        pass
    n1 = time.perf_counter_ns()
    t1 = presizeprobe.tsc()
    return (t1 - t0) / (n1 - n0)


def load_arm(name):
    if name == "clock":
        import llclock._loads as lp
        # the clock build's ticks are nanoseconds
        return lp, 1.0, float(lp.probe_overhead())
    import llprobe._loads as lp
    return lp, calibrate_tsc(), float(lp.probe_overhead())


def scan_value(v):
    acc = {
        "dict_sizes": collections.Counter(),
        "list_sizes": collections.Counter(),
        "str_lens": collections.Counter(),
        "key_lens": collections.Counter(),
        "key_text_bytes": 0,
        "str_text_bytes": 0,
        "str_nonascii": 0,
        "dicts": 0,
        "lists": 0,
        "strings": 0,
        "keys": 0,
    }
    stack = [v]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            acc["dicts"] += 1
            acc["dict_sizes"][len(x)] += 1
            for k, val in x.items():
                acc["keys"] += 1
                acc["key_lens"][len(k)] += 1
                acc["key_text_bytes"] += len(k)
                stack.append(val)
        elif isinstance(x, list):
            acc["lists"] += 1
            acc["list_sizes"][len(x)] += 1
            stack.extend(x)
        elif isinstance(x, str):
            acc["strings"] += 1
            acc["str_lens"][len(x)] += 1
            acc["str_text_bytes"] += len(x)
            if not x.isascii():
                acc["str_nonascii"] += 1
    return acc


def timed_block(fn, data, reps):
    xs = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        v = fn(data)
        xs.append(time.perf_counter_ns() - t0)
    return statistics.median(xs), sum(xs) / len(xs), v


def dealloc_ns(fn, data, reps):
    xs = []
    for _ in range(reps):
        v = fn(data)
        t0 = time.perf_counter_ns()
        del v
        xs.append(time.perf_counter_ns() - t0)
    return statistics.median(xs), sum(xs) / len(xs)


def presize_reps(n):
    return max(20, min(2000, 2_000_000 // (n + 50)))


def bench_container(hist, is_dict):
    rows = []
    total_unsized = 0.0
    total_presized = 0.0
    for n, count in sorted(hist.items()):
        reps = presize_reps(n)
        if is_dict:
            keys = tuple(f"k{i}" for i in range(n))
            u = presizeprobe.dict(n, reps, keys, False) / reps
            p = presizeprobe.dict(n, reps, keys, True) / reps
        else:
            u = presizeprobe.list(n, reps, False) / reps
            p = presizeprobe.list(n, reps, True) / reps
        rows.append({"size": n, "count": count, "reps": reps,
                     "unsized_ticks": u, "presized_ticks": p})
        total_unsized += u * count
        total_presized += p * count
    return rows, total_unsized, total_presized


def bench_strings(ticks_per_ns, overhead):
    rows = []
    for length in (3, 8, 16, 24, 32, 48, 64, 96, 128):
        data = b"a" * length
        reps = 40000
        d = presizeprobe.str(data, reps, 0) / reps
        m = presizeprobe.str(data, reps, 1) / reps
        raw_d = d * ticks_per_ns
        raw_m = m * ticks_per_ns
        rows.append({
            "len": length,
            "reps": reps,
            "decode_ns": raw_d,
            "memcpy_ns": raw_m,
            "validation_ns": raw_d - raw_m,
        })
    return rows


def main():
    corpus = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) > 2 else None
    cpu = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    arm = sys.argv[4] if len(sys.argv) > 4 else "rdtscp"
    pin(cpu)
    lp, ticks_per_ns, overhead = load_arm(arm)
    docs = {name: open(os.path.join(corpus, name), "rb").read() for name in DOCS}

    # One indirect call through a function pointer, the dispatch floor.
    call_ticks = presizeprobe.calls(50000, 40) / (50000 * 40)
    call_ns = call_ticks / (ticks_per_ns if arm != "clock" else 1.0)

    result = {
        "cpu": cpu,
        "arm": arm,
        "ticks_per_ns": ticks_per_ns,
        "overhead_ticks": overhead,
        "overhead_ns": overhead / (ticks_per_ns if arm != "clock" else 1.0),
        "indirect_call_ns": call_ns,
        "string_bench": bench_strings(ticks_per_ns, overhead),
        "docs": {},
    }

    for name, data in docs.items():
        for _ in range(30):
            v = lp.loads(data)
        hist = scan_value(v)

        total_reps = 400 if name == "config-16k.json" else 120
        med_ns, mean_ns, _v = timed_block(lp.loads, data, total_reps)
        del_ns, del_mean = dealloc_ns(lp.loads, data, 60)

        probe_reps = 80
        counts = collections.Counter()
        ticks = collections.Counter()
        for _ in range(probe_reps):
            lp.probe_reset()
            lp.loads(data)
            st = lp.probe_stats()
            for t in TYPES:
                c, tk = st[t]
                counts[t] += c
                ticks[t] += tk

        per_type = {}
        callback_ns_total = 0.0
        events_total = 0.0
        for t in TYPES:
            c = counts[t]
            events_total += c / probe_reps
            corrected = max(0.0, ticks[t] - c * overhead)
            ns_per_call = corrected / ticks_per_ns / probe_reps
            callback_ns_total += ns_per_call
            per_type[t] = {
                "count_per_call": c / probe_reps,
                "ns_per_call": ns_per_call,
                "ns_per_event": (
                    (corrected / ticks_per_ns / probe_reps)
                    / (c / probe_reps) if c else 0.0
                ),
                "ticks_per_event_raw": (ticks[t] / c) if c else 0.0,
            }

        dict_rows, dict_unsized, dict_presized = bench_container(
            hist["dict_sizes"], True
        )
        list_rows, list_unsized, list_presized = bench_container(
            hist["list_sizes"], False
        )
        scale = ticks_per_ns if arm != "clock" else 1.0

        result["docs"][name] = {
            "bytes": len(data),
            "total_median_ns": med_ns,
            "total_mean_ns": mean_ns,
            "dealloc_median_ns": del_ns,
            "dealloc_mean_ns": del_mean,
            "probe_reps": probe_reps,
            "events_per_call": events_total,
            "callback_ns_per_call": callback_ns_total,
            "dispatch_ns_per_call": events_total * call_ns,
            "per_type": per_type,
            "value": {
                "dicts": hist["dicts"],
                "lists": hist["lists"],
                "strings": hist["strings"],
                "keys": hist["keys"],
                "str_text_bytes": hist["str_text_bytes"],
                "key_text_bytes": hist["key_text_bytes"],
                "str_nonascii": hist["str_nonascii"],
                "dict_sizes": dict(sorted(hist["dict_sizes"].items())),
                "list_sizes": dict(sorted(hist["list_sizes"].items())),
                "str_lens": dict(sorted(hist["str_lens"].items())),
            },
            "presize": {
                "dict_rows": dict_rows,
                "list_rows": list_rows,
                "dict_unsized_ns_per_call": dict_unsized / scale,
                "dict_presized_ns_per_call": dict_presized / scale,
                "dict_saving_ns_per_call": (dict_unsized - dict_presized) / scale,
                "list_unsized_ns_per_call": list_unsized / scale,
                "list_presized_ns_per_call": list_presized / scale,
                "list_saving_ns_per_call": (list_unsized - list_presized) / scale,
            },
        }

    text = json.dumps(result, indent=1)
    print(text)
    if out:
        with open(out, "w") as f:
            f.write(text + "\n")


if __name__ == "__main__":
    main()
