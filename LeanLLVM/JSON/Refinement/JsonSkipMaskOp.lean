/-
The mask kernel's skip as the public contract's replaceable operation.

`LeanLLVM.JSON.SkipOp` states one operation with its law against the reference
skip, and the parser is proved once at that interface.  `JsonSkipMask` proves
the mask kernel's lane-counted skip equals `skipFrom` for every byte string and
cursor; this module supplies that proof as the operation's law, so specialising
the parser to `maskSkipOp` needs no grammar case and names no document.
-/
import LeanLLVM.JSON.SkipOp
import LeanLLVM.JSON.Refinement.JsonSkipMask

namespace LeanLLVM.Refinement.JsonSkipMask

open LeanLLVM.JSON

/-- The stage-1 mask kernel's whitespace skip, at the contract's interface. -/
def maskSkipOp : SkipOp :=
  ⟨maskSkip, fun bs i => maskSkip_eq bs i⟩

end LeanLLVM.Refinement.JsonSkipMask
