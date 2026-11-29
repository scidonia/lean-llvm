/-
The release's theorem check: the public contract's statements at the entry with
the mask operation selected, their axiom footprints, and the substitution lemma
they rest on.  This is a build-time check (`lake build` elaborates it), not a
runtime assertion.
-/
import LeanLLVM.JSON.PublicNative

open LeanLLVM.JSON

#check @maskSkipSelected_eq
#check @maskSkipSelectedOp
#check @parseBytesNative_eq
#check @parseBytesNative_default_sound
#check @parseBytesNative_default_complete

#print axioms parseBytesNative_eq
#print axioms parseBytesNative_default_sound
#print axioms parseBytesNative_default_complete

def main : IO Unit :=
  IO.println "public-native-check: the contract's two theorems are at parseBytesNative"
