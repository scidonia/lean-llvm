"""Run the capture build's delivery hook over the fixture and the memo probes.

The module is the dump build (`PDJSON_DUMP_DELIVER`), loaded from the path in
``argv[1]`` under the name ``pdjson``.  The output is the pin the Lean module
reads: the fixture document's delivery record words, its arena bytes, the
canonical rendering of the object the shipped builder made from them, and the
key-identity observations the memo model must reproduce.  Nothing here is used
by a normal build: the hook is compiled only when that macro is set.
"""
import importlib.util
import sys

path = sys.argv[1]
fixture_path = sys.argv[2]
spec = importlib.util.spec_from_file_location("pdjson", path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

with open(fixture_path, "rb") as f:
    doc = f.read()

print("# delivery capture")
print("fixture sha256:", __import__("hashlib").sha256(doc).hexdigest())
print("fixture bytes:", len(doc))
print(mod.dump_deliver(doc).decode(), end="")

# The memo's observable rule, checked through the shipped builder: two members
# whose name bytes are equal share the key object exactly when the builder's
# 64-slot table held the name (or CPython's one-character cache does, for a
# one-character name); a name first seen after the table is full is built
# afresh each time.  The lines are the pin the Lean `PdMemo` model is checked
# against.
def first_key(v):
    return list(v.keys())[0]


sharing = mod.loads_deliver(b'{"x":{"kk":1},"y":{"kk":2}}')
print("memo table_hit_shared:", first_key(sharing["x"]) is first_key(sharing["y"]))

one_char = mod.loads_deliver(b'{"x":{"k":1},"y":{"k":2}}')
print("memo one_char_shared:", first_key(one_char["x"]) is first_key(one_char["y"]))

arena = mod.loads_deliver(b'{"x":{"a\\u0062":1},"y":{"a\\u0062":2}}')
print("memo arena_hit_shared:", first_key(arena["x"]) is first_key(arena["y"]))

# 65 distinct three-character names fill all 64 slots with the first 64 and
# leave the 65th unrecorded; a later object with the 65th name is a fresh
# object each time, while a name the table holds is still shared.
names = ["n%02d" % i for i in range(65)]
members = ",".join('"%s":0' % n for n in names)
probe = (
    '{%s,"r0":{"n64":1},"r1":{"n64":2},"r2":{"n00":3},"r3":{"n00":4}}'
    % members
).encode()
d = mod.loads_deliver(probe)
print("memo full_fallback_unshared:", first_key(d["r0"]) is not first_key(d["r1"]))
print("memo held_after_full_shared:", first_key(d["r2"]) is first_key(d["r3"]))

# The delivery entry accepts an overflowing decimal and carries an infinity;
# the builder refuses it.  This is the acceptance difference, pinned as a
# refusal rather than a value.
try:
    mod.loads_deliver(b'[1e400]')
except Exception as e:
    print("overflow_refused:", type(e).__name__, str(e))
