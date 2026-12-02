/-
Print the module's content pin: the 64-bit `String.hash`, the character count,
and the UTF-8 byte count.  The module contains non-ASCII characters (em
dashes), so the byte and character counts differ; both are pinned so an edit
cannot pass as a match on only one of them.

    lake env lean --run probes/install/direct-ir/digest.lean

The build reads this line and compares it against `selection.env` and the
literals in `JsonS1MasksDirectIR.lean`.  No imports and no theorems: the file
exists so the digest can be recomputed without elaborating the pin module.
-/
def src : String := include_str "s1_masks.direct.ll"

def main : IO Unit :=
  IO.println s!"{hash src} {src.length} {src.utf8ByteSize}"
