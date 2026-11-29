"""Classify perf stacks for one document into the wheel's cost categories.

Usage: collapse.py - (reads `perf script` output on stdin)

A sample is inside the wheel when any frame belongs to the extension object,
which is the only place `py_loads`, the walk and every builder callback live.
That is more robust than looking for `py_loads` alone: a deep callback chain
can lose its outer frames to DWARF unwinding, but the callback's own frame is
in the extension.
"""
import collections
import json
import sys

DEALLOC = {
    "list_dealloc", "dict_dealloc", "unicode_dealloc", "float_dealloc",
    "tuple_dealloc", "subtype_dealloc", "free_keys_object", "_PyObject_Free",
    "PyObject_GC_Del", "PyObject_Free", "visit_reachable", "visit_decref",
    "PyDict_Clear", "free_list_clear", "PyObject_GC_UnTrack",
}

GC = {"gc_collect_main", "gc_collect_with_callback", "gc_collect",
      "gc_collect_young", "gc_collect_generations"}

ON = {
    "on_open_object": "dict", "on_close_object": "dict",
    "on_open_array": "list", "on_close_array": "list",
    "on_key": "key", "on_string": "string",
    "on_boolean": "bool", "on_null": "null",
}

WALK_BODY = {
    "walk_body", "s2_string_body", "num_grammar", "ne_lit", "od_gap_recover",
    "od_scalar_value",
}

INT = {"PyLong_FromString", "decimal_to_long", "_PyLong_New",
       "PyLong_FromSize_t", "PyNumber_Multiply", "PyNumber_Add"}
FLOAT = {"PyOS_string_to_double", "_Py_dg_strtod", "PyFloat_FromDouble"}

LOOP = {"_PyEval_EvalFrameDefault", "PyEval_EvalCode",
        "run_eval_code_obj", "Py_RunMain"}


def parse_line(line):
    parts = line.strip().split()
    if not parts:
        return None, None
    first = parts[0]
    is_ip = len(first) >= 6 and all(c in "0123456789abcdef" for c in first)
    if is_ip:
        if len(parts) < 2:
            return None, None
        name = parts[1]
    else:
        name = first
    dso = ""
    if parts[-1].startswith("(") and parts[-1].endswith(")"):
        dso = parts[-1][1:-1]
    return name.split("+")[0], dso


def classify(stack, names, inside):
    if not inside:
        if names & GC:
            return "gc"
        if names & DEALLOC:
            return "dealloc"
        return "loop" if names & LOOP else "startup"
    if names & GC:
        return "gc"
    for s in stack:
        if s in ON:
            return "cb:" + ON[s]
        if s == "on_number":
            if names & INT:
                return "cb:int"
            if names & FLOAT:
                return "cb:float"
            return "cb:number"
    if names & WALK_BODY or any(
        n.startswith(("us_", "od_", "s2_")) for n in names
    ):
        return "walk:body"
    if "leanllvm_json_walk" in names:
        return "walk:core"
    return "staging"


def main():
    cats = collections.Counter()
    leaves = collections.Counter()
    stack = []
    dsos = []
    total = 0
    for line in sys.stdin:
        if line.startswith("\t") or line.startswith("        "):
            s, dso = parse_line(line)
            if s:
                stack.append(s)
                dsos.append(dso)
            continue
        if stack:
            names = set(stack)
            inside = "py_loads" in names or any(
                "_loads.cpython" in d for d in dsos
            )
            cat = classify(stack, names, inside)
            cats[cat] += 1
            leaves[stack[0]] += 1
            total += 1
            stack = []
            dsos = []
    outside = {k: v for k, v in cats.items()
               if k in ("dealloc", "loop", "startup")}
    loads = total - sum(outside.values())
    print(json.dumps({
        "samples": total,
        "loads_samples": loads,
        "outside": outside,
        "categories": dict(cats),
        "shares_of_loads": {
            k: v / loads for k, v in sorted(cats.items())
            if k not in outside
        },
        "top_leaves": dict(leaves.most_common(25)),
    }, indent=1))


if __name__ == "__main__":
    main()
