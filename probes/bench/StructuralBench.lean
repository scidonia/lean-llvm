/-
The arm-A-only competitive instrument: the native tape entry, the direct fold
over its packed records, the reference-derived oracle and the independent-oracle
check.  The paired build (arm B) is `StructuralPair.lean`.
-/
import LeanLLVM.JSON.StructuralArmA

open LeanLLVM.JSON.StructuralArmA
open LeanLLVM.JSON.StructuralDriver

def main (args : List String) : IO UInt32 := runMain [armA] args
