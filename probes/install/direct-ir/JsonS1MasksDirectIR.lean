/-
The stage-1 classification mask unit as the backend consumes it, with the pins
that keep the file Lean reads and the file clang compiles one object.

`probes/install/direct-ir/s1_masks.direct.ll` is
`probes/install/ir/json-s1-masks.candidate.ll` completed with the scaffolding
its comment records and the capture stripped: the target datalayout and triple,
the function's `local_unnamed_addr #0 align 64` surface, the two intrinsic
declarations, and attribute groups #0/#1.  It restores `align 1` on the two
`<4 x i64>` loads, which the unit's ABI requires (`kernel/json/s1_block.h`:
64 readable bytes at no alignment) and which the capture dropped because the
parser's `load` has no alignment field.

What this module checks, and what it does not prove:

* `projected` removes the scaffolding and the two `, align 1` tokens from
  `directSrc` and is required byte-equal to `JsonS1MasksIR.s1MasksSrc`.  So the
  body the backend compiles is the fixture `s1_masks_refines` is stated about.
* The module's 64-bit content digest and its byte length are pinned; a change to
  any byte of the module fails elaboration until the pin and `selection.env`
  move with it.
* Each scaffolding string is pinned to exactly one line, so the digest cannot
  hide a duplicated declaration or attribute group.

It does not prove that the compiled object refines the body's modelled
semantics, that the codegen attributes have a proved meaning, or that the
alignment obligation is discharged by a theorem.  The object is checked by the
build and the entry's differential, not by a proof about the object.
-/
import LeanLLVM.JSON.Refinement.JsonS1MasksIR

namespace LeanLLVM.Refinement.JsonS1MasksDirectIR

open LeanLLVM.Refinement.JsonS1MasksIR

/-- The committed module: the proof fixture plus the recorded scaffolding. -/
def directSrc : String := include_str "s1_masks.direct.ll"

/-- The define line the module carries, with the emission's function surface. -/
def moduleDefine : String :=
  "define void @leanllvm_json_s1_masks(ptr %p, ptr %c, ptr %o) local_unnamed_addr #0 align 64 {"

/-- The define line the fixture carries. -/
def fixtureDefine : String :=
  "define void @leanllvm_json_s1_masks(ptr %p, ptr %c, ptr %o) {"

/-- The two target lines the scaffolding restores, as one block. -/
def targetLines : String :=
  "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\n"

/-- The two unaligned loads as the module carries them. -/
def loadLowLive : String := "load <4 x i64>, ptr %p, align 1"
def loadHighLive : String := "load <4 x i64>, ptr %add.ptr, align 1"

/-- The same loads as the fixture carries them. -/
def loadLowFixture : String := "load <4 x i64>, ptr %p"
def loadHighFixture : String := "load <4 x i64>, ptr %add.ptr"

/-- The prefix before the first `sep`. -/
def beforeFirst (s sep : String) : String :=
  match s.splitOn sep with
  | h :: _ => h
  | [] => ""

/-- The prefix through the first `sep`. -/
def throughFirst (s sep : String) : String :=
  match s.splitOn sep with
  | h :: _ => h ++ sep
  | [] => ""

/-- The text after the first `sep`. -/
def afterFirst (s sep : String) : String :=
  match s.splitOn sep with
  | [_h, rest] => rest
  | _ => ""

/-- The module with the scaffolding removed: the proof fixture's bytes. -/
def projected : String :=
  let header := (beforeFirst directSrc moduleDefine).replace targetLines ""
  let defineText := moduleDefine ++ afterFirst directSrc moduleDefine
  let body := throughFirst defineText "\n}\n"
  let body := body.replace moduleDefine fixtureDefine
  let body := body.replace loadLowLive loadLowFixture
  let body := body.replace loadHighLive loadHighFixture
  header ++ body

/-! ### The pins -/

-- The projection is the fixture the proof module parses and pins, byte for
-- byte: the module's body is the proved body, not a second spelling of it.
#guard decide (projected = s1MasksSrc)

-- The projected text parses to the pinned AST as well, so the equality above
-- cannot pass on text the parser would read differently.
#guard decide (firstFunction projected = some s1MasksFunction)

-- The module's content pin: 64-bit hash, UTF-8 byte length, character count.
#guard decide ((hash directSrc : UInt64) = 409436257832672475)
#guard decide (directSrc.utf8ByteSize = 8708)
#guard decide (directSrc.length = 8704)

-- The scaffolding, each string on exactly one line.
#guard decide ((directSrc.splitOn moduleDefine).length = 2)
#guard decide ((directSrc.splitOn targetLines).length = 2)
#guard decide ((directSrc.splitOn ("\n" ++ "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"")).length = 2)
#guard decide ((directSrc.splitOn ("\n" ++ "target triple = \"x86_64-unknown-linux-gnu\"")).length = 2)
#guard decide ((directSrc.splitOn loadLowLive).length = 2)
#guard decide ((directSrc.splitOn loadHighLive).length = 2)
#guard decide ((directSrc.splitOn "\ndeclare <32 x i8> @llvm.x86.avx2.pshuf.b(").length = 2)
#guard decide ((directSrc.splitOn "\ndeclare <2 x i64> @llvm.x86.pclmulqdq(").length = 2)
#guard decide ((directSrc.splitOn "\nattributes #0 = {").length = 2)
#guard decide ((directSrc.splitOn "\nattributes #1 = {").length = 2)

-- The fixture itself has one define line; the projection's split is meaningful.
#guard decide ((s1MasksSrc.splitOn fixtureDefine).length = 2)

end LeanLLVM.Refinement.JsonS1MasksDirectIR
