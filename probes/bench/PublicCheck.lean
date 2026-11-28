import LeanLLVM.JSON.Public
open LeanLLVM.JSON
#check @parseBytes_sound
#check @parseBytes_complete
#check @parseBytes_default_sound
#check @parseBytes_default_complete
#print axioms parseBytes_default_sound
#print axioms parseBytes_default_complete
