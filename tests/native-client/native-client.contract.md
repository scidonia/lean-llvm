# External client of the pinned native archive

An external client builds through the package's path dependency and public
import, links the pinned IR archive as a tracked link input, and its public
call resolves to the defining archive member. Changing the archive relinks the
executable, an unchanged archive leaves the executable and the link map alone,
and restoring the pinned archive reproduces the first link.

### NC1 — an external client links the pinned native archive

**Actor.** An operator on the worker, inside the repository's dev shell, who
runs the documented client route.

**Boundary.** The external invocation
`bash probes/bench/native-tape-ir.sh client tests/native-client` and the
artefacts it produces: its `key=value` report lines, the client executable and
the link map under `tests/native-client/.lake/`. The scenario reads the
script's report and the produced files; it does not read the script's
internals, and it invokes the executable directly.

**Given.**
- a clean client package (`tests/native-client/lakefile.toml`,
  `NativeClient.lean`; `.lake/` absent);
- the capture whose IR archive carries the pinned sha256
  `17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562`, selected
  by that digest (an explicitly named capture is verified against it, and an
  absent capture is a setup failure), with its C-built archive
  `archive/libnative_tape.c-built.a`;
- the two fixtures, byte-exact and without a trailing newline:
  `inputs/success.json` = `{"a":1}` and `inputs/refusal.json` = `{"a":1`;
- the archive variant is the capture's C-built archive. Before use the
  scenario requires it to have the same 13 member names and the same
  global-defined/undefined symbol sets as the pinned archive, a different
  sha256, at least one member whose bytes differ, and
  `leanllvm_json_tape_native` still `T` in `tape_abi.o`. A variant failing
  that identity is a setup defect (exit 3), not a relink result.

**When.** The operator removes the client's `.lake` and runs the route once
with the pinned archive, then with
`--archive <capture>/archive/libnative_tape.c-built.a`, then the same command
again, then restores the pinned archive. Every run names the capture the
scenario selected.

**Then.**
- Every run exits 0 and its report records `revision`, `manifest`,
  `manifest_sha256`, `archive`, `archive_sha256`, `link_archive_sha256`, `exe`,
  `exe_sha256`, `link_map` and `decision`; the path fields are non-empty, the
  digest fields are 64-hex, and `revision` equals the run's expected revision —
  `NATIVE_TAPE_IR_REVISION` where the tree is not a git checkout, else
  `git -C <repo> rev-parse HEAD`.
- The executable contains a defined `leanllvm_json_tape_native` symbol of any
  binding (local text under the archive member's hidden visibility), the
  stable link archive's `tape_abi.o` defines it as global text (`T`), and the
  link map has one included-member row binding
  `libnative_tape.a(tape_abi.o)` to `ParseNative.c.o.export`
  `(leanllvm_json_tape_native)`. The executable's symbol is re-checked after
  each relink.
- The executable run on the success fixture prints
  `status=ok count=5 extent=56 tokens=5` and `kinds=2,10,5,9,3`, and on the
  refusal fixture prints
  `status=error kind=invalid reason=expectedCloseBrace offset=6`; both exit 0.
- After the archive change the route reports `decision=relinked`, the
  executable's sha256 differs from the first run's, the executable's and the
  map's stat (inode, mtime, size) changes, the link-map row is still bound, and
  both documents still print the same rows. The pinned archive itself is
  unchanged.
- The unchanged rerun reports `decision=unchanged`, leaves the executable's
  sha256 equal to the relinked one, and leaves the executable's and the map's
  inode, mtime and size unchanged.
- Restoring the pinned archive reports `decision=relinked` and reproduces the
  first executable's sha256, which attributes the archive-change difference to
  the archive rather than to linker nondeterminism.

**Focused command.**

```
nix develop -c bash tests/native-client/check.sh
```
