/-
Checks for the token accumulators' correspondence lemmas, written from outside
the library module.  The guards run each structure on one concrete token
expression; the examples pin the arbitrary-expression theorems the descent's
boundary uses.
-/
import LeanLLVM.JSON.TokenAssembly
import LeanLLVM.JSON.ParseRevPublic

open LeanLLVM.JSON
open LeanLLVM.JSON.TokenAssembly

namespace LeanLLVMTest.TokenAssembly

private def s0 : Span := ⟨0, 1⟩
private def s1 : Span := ⟨1, 2⟩
private def s2 : Span := ⟨2, 3⟩

private def t0 : Token := .punct .openBracket s0
private def t1 : Token := .number s1
private def t2 : Token := .punct .closeBracket s2

private def tree : Tree := .app (.single t0) (.app (.single t1) (.single t2))

#guard tree.evalRev.reverse == tree.forward
#guard tree.evalD [] == tree.forward
#guard (tree.evalArr #[]).toList == tree.forward
#guard ([t0, t1, t2].foldl (fun acc t => t :: acc) []).reverse == [t0, t1, t2]

example (e : Tree) : e.evalRev.reverse = e.forward := evalRev_correct e
example (e : Tree) : e.evalD [] = e.forward := evalD_correct e
example (e : Tree) : (e.evalArr #[]).toList = e.forward := evalArr_correct e

/-! ### Axiom pins at the shipped entry -/

/-- info: 'LeanLLVM.JSON.parseBytesRev_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.parseBytesRev_eq

/-- info: 'LeanLLVM.JSON.parseBytesRev_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.parseBytesRev_sound

/-- info: 'LeanLLVM.JSON.parseBytesRev_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.parseBytesRev_complete

end LeanLLVMTest.TokenAssembly
