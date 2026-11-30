# The second comparator: yyjson on the same task

**30 November 2026 · base `96b22c2` · corpus manifest `890bda80…`.**
yyjson is a tree builder, so "faster than yyjson" only means something once it does the same work.
This arm parses with yyjson and folds the shared tag sequence, and it reproduces the oracle on
every document.

## Pin and build

- yyjson **0.13.0**, tarball sha256 `34e0f62a…a0fae`, fetched from the pinned tag and hash-checked;
- clang 21.1.8, `-std=c11 -O3 -DNDEBUG -flto` (link-mode LTO), exe `9c6dc174…`;
- rebuild to the same exe hash from the same sources.

## Gate: 10/10 exact

All ten documents match `probes/bench/flat/corpus/manifest.tsv` on `(count, digest)` — the same
ten values the simdjson arm and the shipped fold produce. The corpus is checked per document
before use; a digest mismatch is a stop, not a row.

## Refusals

Agreement with the reference policy on overlongs, CESU-8, raw surrogates, truncated leads, `F5`,
`FF`, and lone `\uD800`/`\uDC00`; the valid surrogate pair is accepted as the control; a BOM is
refused before the clock.

**Four disagreements, and they are the same policy as simdjson's**: yyjson accepts `U+FDD0` and
`U+FFFF`, raw and escaped, where the shipped fold refuses them. yyjson has no flag for this —
matching would need a post-parse code-point scan, which is a policy layer outside the parser. So
on the same bytes our arm does work neither comparator does.

## Timing boundaries, stated rather than chosen

| mode | contents |
|---|---|
| `parse` | `yyjson_read`, `yyjson_doc_free` **outside** the clock |
| `digest` | read + DOM walk; free outside |
| `full` | read + walk + `yyjson_doc_free` **inside** |

No reuse: the default allocator, the document freed every call — the opposite of simdjson's
adapter, which retains its parser and copies inside the clock. The two comparators are therefore
not equally flattered, and the combined run reports both of yyjson's boundaries.

Indicative 21-rep medians (`full`, single host, not for cross-host division): dense-1m 1.01 ms,
escaped-1m 1.11 ms, nested-1m 3.91 ms, numeric-1m 1.84 ms; small documents 13.9-112.7 us. They
are recorded as indicative only; the combined run pairs all three actors in one session.
