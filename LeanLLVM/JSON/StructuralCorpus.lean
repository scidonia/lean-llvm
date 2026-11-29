/-
The corpus the competitive benchmark times, read from explicit paths.

The repository manifest is `experiments/python-loads/manifest.tsv` (sha256
`768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae`); its
`file` column is relative to the `corpus/` directory beside it.  The driver
takes both paths on the command line, because the manifest-aware scripts'
defaults are tied to one workstation.

Two populations are built here rather than read:

* the four one-MiB stress shapes (`dense`, `escaped`, `numeric`, `nested`),
  generated exactly as `NativeTapeCheck.lean`'s `suite` generates them -- the
  same element bytes, the same padding, the same size.  `emitShapes` writes
  them so the independent oracle can pin them.
* the fixed malformed cases the rejection rows time, including late errors.

Neither the corpus nor the manifest is filtered: a document the manifest names
is loaded and checked, and a size that disagrees with the manifest stops the
run instead of dropping a row.
-/
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON.StructuralCorpus

open LeanLLVM.JSON

/-- One row of `manifest.tsv`.  Only the columns the driver uses are kept. -/
structure ManifestRow where
  file : String
  set : String
  shape : String
  targetBytes : Nat
  bytes : Nat
  sha256 : String
  records : Nat
  maxDepth : Nat

def parseRow (line : String) : Option ManifestRow :=
  match line.splitOn "\t" with
  | file :: set :: shape :: tb :: bs :: sha :: recs :: depth :: _ =>
      some { file := file, set := set, shape := shape,
             targetBytes := tb.toNat?.getD 0, bytes := bs.toNat?.getD 0,
             sha256 := sha, records := recs.toNat?.getD 0,
             maxDepth := depth.toNat?.getD 0 }
  | _ => none

/-- Every data row of the manifest, in file order.  The header is skipped by its
own first column, and a row without a 64-hex digest is not a document row. -/
def parseManifest (text : String) : Array ManifestRow :=
  ((text.splitOn "\n").filterMap parseRow).filter
    (fun r => r.file != "file" && r.sha256.length == 64) |>.toArray

/-- Load the documents of one manifest set (or every set when `set?` is none),
checking each file's size against the manifest before it is used. -/
def loadRows (corpus : String) (rows : Array ManifestRow) (set? : Option String) :
    IO (Array (ManifestRow × ByteArray)) := do
  let selected := rows.filter (fun r => match set? with
    | some s => r.set == s
    | none => true)
  let mut out := #[]
  for r in selected do
    let doc ← IO.FS.readBinFile s!"{corpus}/{r.file}"
    if doc.size != r.bytes then
      throw (IO.userError
        s!"{r.file}: manifest bytes={r.bytes}, file bytes={doc.size}")
    out := out.push (r, doc)
  pure out

/-! ### The four one-MiB shapes -/

private def bytesOfChunks (chunks : List (List UInt8)) : ByteArray :=
  ByteString.literal chunks.flatten

/-- `[` elem `,` elem ... padded to `size` bytes with spaces, then `]`.  The
generator `NativeTapeCheck.lean` uses, kept byte for byte. -/
private def arrayDoc (elem : List UInt8) (size : Nat) : ByteArray :=
  let per := elem.length + 1
  let k := (size - 1) / per
  let pad := size - (k * per + 1)
  let body := (List.replicate (k - 1) (elem ++ [0x2C])).flatten ++ elem ++
    List.replicate pad 0x20
  bytesOfChunks [[0x5B], body, [0x5D]]

private def denseElem : List UInt8 :=
  "{\"id\":123,\"ok\":true,\"n\":null}".toUTF8.toList

private def escapedElem : List UInt8 :=
  "\"a\\u00E9\\n\\t\\\"\\\\b\"".toUTF8.toList

private def numericElem : List UInt8 :=
  "-12345678901234567890.5e-12".toUTF8.toList

private def nestedElem : List UInt8 :=
  List.replicate 64 0x5B ++ [0x30] ++ List.replicate 64 0x5D

/-- The four stress shapes, one MiB each.  These are the documents the existing
native-tape paired row calls `dense-1m`, `escaped-1m`, `numeric-1m` and
`nested-1m`. -/
def shapes : List (String × ByteArray) :=
  [ ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-- Write the four shapes as `<dir>/<name>.json`, so a second implementation can
read exactly the bytes timed here. -/
def emitShapes (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, doc) in shapes do
    IO.FS.writeBinFile s!"{dir}/{name}.json" doc

/-! ### The fixed malformed cases -/

private def repeated (n : Nat) (xs : List UInt8) : List UInt8 :=
  (List.replicate n xs).flatten

/-- One late unexpected byte: 4,000 zeros and their commas, then `x`. -/
private def lateByteDoc : ByteArray :=
  ByteString.literal ([0x5B] ++ repeated 4000 [0x30, 0x2C] ++ [0x78, 0x5D])

/-- One late trailing datum: a whole 4,000-element array, then `x`. -/
private def lateTrailingDoc : ByteArray :=
  ByteString.literal ([0x5B] ++ repeated 4000 [0x30, 0x2C] ++ [0x30] ++
    [0x5D, 0x78])

/-- A document over `Limits.default.maxInput`, which `parseBytes` refuses on
length before it reads a byte. -/
private def oversizeDoc : ByteArray :=
  ByteString.literal (List.replicate 1048577 0x20)

/-- The rejection rows.  Each is a fixed case, in the order the table reports
them; the driver requires the reference parser and arm A to refuse both, and
reports the refusal's constructor and position. -/
def rejects : List (String × ByteArray) :=
  [ ("unexpected-end-object", ByteString.literal "{\"a\":1,".toUTF8.toList),
    ("unexpected-end-array", ByteString.literal "[1,2,3".toUTF8.toList),
    ("trailing-data", ByteString.literal "{\"a\":1}x".toUTF8.toList),
    ("leading-zero", ByteString.literal "[01]".toUTF8.toList),
    ("bad-escape", ByteString.literal "{\"a\":\"\\q\"}".toUTF8.toList),
    ("unterminated-string", ByteString.literal "{\"a\":\"x}".toUTF8.toList),
    ("control-character",
      ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x22, 0x01, 0x22, 0x7D]),
    ("bad-utf8",
      ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x22, 0xFF, 0x22, 0x7D]),
    ("unpaired-surrogate",
      ByteString.literal "{\"a\":\"\\uD800\"}".toUTF8.toList),
    ("byte-order-mark",
      ByteString.literal [0xEF, 0xBB, 0xBF, 0x7B, 0x7D]),
    ("depth-exceeded",
      ByteString.literal (repeated 200 [0x5B] ++ repeated 200 [0x5D])),
    ("input-too-long", oversizeDoc),
    ("late-unexpected-byte", lateByteDoc),
    ("late-trailing-data", lateTrailingDoc) ]

end LeanLLVM.JSON.StructuralCorpus
