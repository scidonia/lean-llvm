/-
The frozen number operation's law, its scenario cases, and the shipped entry's
axiom pins after the operation was installed at the number leaf.

The guards name the cases the operation must inherit from the reference: the
maximal constituent run is taken first, then asked of the grammar.  A cursor in
the middle of the input and a number followed by a non-constituent are there so
the endpoint, not just the boolean decision, is pinned.
-/
import LeanLLVM.JSON.NumScan
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.ParseRevCorrect

open LeanLLVM.JSON

namespace LeanLLVMTest.NumScan

private def bs (s : String) : Bytes := s.toUTF8

/-- The reference's own decision, at the same cursor. -/
private def ref (s : String) (i : Nat) : Option Nat :=
  if numLexB (numRunFrom (bs s) i) then some (i + (numRunFrom (bs s) i).length) else none

/-! ### The malformed and boundary cases -/

#guard numScan (bs "1e") 0 = none            -- incomplete exponent
#guard numScan (bs "01") 0 = none            -- leading zero
#guard numScan (bs "-") 0 = none             -- sign only
#guard numScan (bs "") 0 = none              -- end of input
#guard numScan (bs "1.") 0 = none            -- fraction without digits
#guard numScan (bs "1.2.3") 0 = none         -- illegal suffix
#guard numScan (bs "1e+") 0 = none
#guard numScan (bs "1e+5") 0 = some 4        -- control
#guard numScan (bs "-0.5") 0 = some 4        -- control
#guard numScan (bs "0") 0 = some 1
#guard numScan (bs "10") 0 = some 2
#guard numScan (bs "1 x") 0 = some 1         -- the run, not the input, ends the number
#guard numScan (bs "x1") 1 = some 2          -- a cursor in the middle
#guard numScan (bs "[1]") 1 = some 2
#guard numScan (bs "1,") 0 = some 1

/-! ### Agreement at the same cases -/

#guard numScan (bs "1e") 0 = ref "1e" 0
#guard numScan (bs "01") 0 = ref "01" 0
#guard numScan (bs "-") 0 = ref "-" 0
#guard numScan (bs "") 0 = ref "" 0
#guard numScan (bs "1.") 0 = ref "1." 0
#guard numScan (bs "1.2.3") 0 = ref "1.2.3" 0
#guard numScan (bs "1e+5") 0 = ref "1e+5" 0
#guard numScan (bs "-0.5") 0 = ref "-0.5" 0
#guard numScan (bs "1 x") 0 = ref "1 x" 0
#guard numScan (bs "x1") 1 = ref "x1" 1
#guard numScan (bs "[1]") 1 = ref "[1]" 1

/-- The law, restated at the type the module exports. -/
example (b : Bytes) (i : Nat) :
    numScan b i =
      if numLexB (numRunFrom b i) then some (i + (numRunFrom b i).length) else none :=
  numScan_eq b i

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.JSON.numScan_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.numScan_eq

/-- info: 'LeanLLVM.JSON.numScan_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.numScan_bound

/-- info: 'LeanLLVM.JSON.numScan_some_parseNumber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.numScan_some_parseNumber

/-- info: 'LeanLLVM.JSON.numScan_none_parseNumber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.numScan_none_parseNumber

/-- info: 'LeanLLVM.JSON.parseNumberRev_error_precedence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.parseNumberRev_error_precedence

/-- info: 'LeanLLVM.JSON.parseBytesRev_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanLLVM.JSON.parseBytesRev_eq

end LeanLLVMTest.NumScan
