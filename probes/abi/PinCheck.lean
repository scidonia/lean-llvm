/-
The pin's proof-side check: the module under pin states the release theorems,
under the approved axiom footprint.

`build.sh` runs this from the built tree and pins its output; `verify.sh` runs
it again and compares.  A module that stopped importing the entry, a theorem
that changed shape, or an axiom added to its footprint changes this text.
-/
import LeanLLVM.JSON.Public

open LeanLLVM.JSON

#check @parseBytes_default_sound
#check @parseBytes_default_complete
#print axioms parseBytes_default_sound
#print axioms parseBytes_default_complete
