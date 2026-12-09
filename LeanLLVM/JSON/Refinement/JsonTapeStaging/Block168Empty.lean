/-
The staging slice's block `168` effect at the empty document's edge.

Block `168`'s second entry edge is `%117`, the empty document's caller.  On
that edge the two `phi`s select their `"117"` entries rather than reading the
`"163"` registers: `%169` is the literal `true` and `%170` the literal zero, so
the terminator jumps to `"202"` with no case split on a runtime bit.

This module delivers `block168_empty`, the control and memory effect at
`pre = some "117"`.  The three lifetime ends, the nine writes and the `memset`
are the block's own, so the memory is `block168Mem` exactly as at `"163"`; what
differs is the `phi` run, which is `block168_phi_run_empty` here and
`block168_phi_run` for the `"163"` edge.  No premise bounds `bs.length` above
zero: the empty document is the point.

**Axiom expectations.**  Each theorem is pinned at the end of the module; the
observed lines are at or below `[propext, Classical.choice, Quot.sound]`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Success

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-! ### The edge's literals

The `"117"` `phi` entries are `i1 true` and `i64 0`.  Their `BitVec` spellings
are the ones `evalOperand` returns for a `lit`, so the run's bindings are stated
in the value form the terminator reads back. -/

theorem bitVec_ofInt1_negOne : (BitVec.ofInt 1 (-1) : BitVec 1) = 1 := by decide

theorem bitVec_ofInt64_zero : (BitVec.ofInt 64 0 : BitVec 64) = 0 := by decide

/-- **The empty edge's phi run.**  From `pre = some "117"` the two `phi`s bind
the skip test to `true` and the entry-stream length to zero; the bindings land
together after the run. -/
theorem block168_phi_run_empty (calls : Calls) (s : State)
    (hpre : s.pre = some "117") :
    denoteCode calls p168.instrs s
      = denoteCode calls p168Rest
          (stateAt (("%170", .int 64 (BitVec.ofInt 64 0)) ::
            ("%169", .int 1 (BitVec.ofInt 1 (-1))) :: s.env) s) := by
  have hsel : PhiSelects s "117" p168Specs
      [("%169", .int 1 (BitVec.ofInt 1 (-1))),
       ("%170", .int 64 (BitVec.ofInt 64 0))] :=
    PhiSelects.cons
      (sp := { dst := "%169", ty := .int 1,
               incoming := [("163", Operand.reg "%121"), ("117", lit 1 (-1))] })
      (specs := [{ dst := "%170", ty := .int 64,
                   incoming := [("163", Operand.reg "%111"), ("117", lit 64 0)] }])
      (vs := [("%170", .int 64 (BitVec.ofInt 64 0))])
      (op := lit 1 (-1)) (v := .int 1 (BitVec.ofInt 1 (-1)))
      (by decide)
      (BlockEval.evalOperand_lit_of s 1 (BitVec.ofInt 1 (-1)))
      (PhiSelects.cons
        (sp := { dst := "%170", ty := .int 64,
                 incoming := [("163", Operand.reg "%111"), ("117", lit 64 0)] })
        (specs := []) (vs := [])
        (op := lit 64 0) (v := .int 64 (BitVec.ofInt 64 0))
        (by decide)
        (BlockEval.evalOperand_lit_of s 64 (BitVec.ofInt 64 0))
        PhiSelects.nil)
  rw [p168_split]
  rw [denoteCode_phiRun (calls := calls) (s := s) (p := "117")
    (specs := p168Specs)
    (vs := [("%169", .int 1 (BitVec.ofInt 1 (-1))),
            ("%170", .int 64 (BitVec.ofInt 64 0))])
    (rest := p168Rest) hpre hsel (by decide)]
  rfl

local macro "b168_lk" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   first | rw [lookupName_cons_self] | assumption | rfl))

/-- **Block 168 at the empty document's edge.**  From the empty caller's landing
at `pre = some "117"` the block's two `phi`s bind the skip test to `true` and
the entry-stream length to zero, its nine writes and `memset` are
`block168Mem`, and its terminator branches to the walk at `"202"`.  The
`s.pc = "168"` entry fact is carried as `st.pc` and as the successor's `pre`,
which block `202`'s `%203` phi keys on. -/
theorem block168_empty (calls : Calls) (s : State) {l : Limits} {bs : List UInt8}
    {fr : StageFrame l bs}
    (hpc : s.pc = "168")
    (hpre : s.pre = some "117")
    (h2 : lookupName s.env "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput)))
    (h3 : lookupName s.env "%3" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)))
    (h4 : lookupName s.env "%4" = some (.int 64 (BitVec.ofNat 64 l.maxTokens)))
    (h5 : lookupName s.env "%5" = some (.ptr fr.recv))
    (h6 : lookupName s.env "%6" = some (.int 64 (BitVec.ofNat 64 fr.cap)))
    (h0 : lookupName s.env "%0" = some (.ptr fr.data))
    (h1 : lookupName s.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h11 : lookupName s.env "%11" = some (.ptr (fr.alloc + 80)))
    (h10 : lookupName s.env "%10" = some (.ptr fr.tw))
    (h13 : lookupName s.env "%13" = some (.ptr fr.carry))
    (h14 : lookupName s.env "%14" = some (.ptr fr.masks))
    (h15 : lookupName s.env "%15" = some (.ptr fr.xcarry))
    (hlife : ∀ (w : Int) (a : Nat), calls "llvm.lifetime.end.p0"
      [.int 64 (BitVec.ofInt 64 w), .ptr a] s.mem s.next =
      some ⟨voidRet, s.mem, s.next⟩)
    (hmemset : calls "llvm.memset.p0.i64"
      [.ptr (fr.tw + 40), .int 8 (BitVec.ofInt 8 0),
       .int 64 (BitVec.ofInt 64 24), .int 1 (BitVec.ofInt 1 0)]
      (block168MemPre s.mem fr) s.next =
      some ⟨voidRet, block168Mem s.mem fr, s.next⟩) :
    ∃ st : State,
      denoteCode calls p168.instrs s = some st ∧
      st.pc = "168" ∧
      lookupName st.env "%169" = some (.int 1 1) ∧
      lookupName st.env "%170" = some (.int 64 0) ∧
      st.mem = block168Mem s.mem fr ∧
      ∃ st' : State, execTerm st p168.term = .jump st' ∧
        st'.pre = some "168" ∧
        st'.pc = "202" := by
  let v169 : BitVec 1 := BitVec.ofInt 1 (-1)
  let v170 : BitVec 64 := BitVec.ofInt 64 0
  let a11 : Nat := fr.alloc + 80
  let atw : Nat := fr.tw
  let env0 : Env := ("%170", .int 64 v170) :: ("%169", .int 1 v169) :: s.env
  let env1 : Env := ("%171", .ptr (a11 + 8)) :: env0
  let env2 : Env := ("%172", .ptr (a11 + 16)) :: env1
  let env3 : Env := ("%173", .ptr (atw + 8)) :: env2
  let env4 : Env := ("%174", .ptr (atw + 16)) :: env3
  let env5 : Env := ("%175", .ptr (atw + 24)) :: env4
  let env6 : Env := ("%176", .ptr (atw + 32)) :: env5
  let env7 : Env := ("%177", .ptr (atw + 40)) :: env6
  let env8 : Env := ("%178", .ptr (atw + 48)) :: env7
  let env9 : Env := ("%179", .ptr (atw + 56)) :: env8
  let m1 : Mem := writeBytes s.mem a11 (natToBytes (BitVec.ofNat 64 l.maxInput).toNat 8)
  let m2 : Mem := writeBytes m1 (a11 + 8) (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)
  let m3 : Mem := writeBytes m2 (a11 + 16) (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8)
  let m4 : Mem := writeBytes m3 atw (natToBytes fr.recv 8)
  let m5 : Mem := writeBytes m4 (atw + 8) (natToBytes (BitVec.ofNat 64 fr.cap).toNat 8)
  let m6 : Mem := writeBytes m5 (atw + 16) (natToBytes (BitVec.ofInt 64 0).toNat 8)
  let m7 : Mem := writeBytes m6 (atw + 24) (natToBytes fr.data 8)
  let m8 : Mem := writeBytes m7 (atw + 32) (natToBytes (BitVec.ofNat 64 bs.length).toNat 8)
  let m9 : Mem := block168Mem s.mem fr
  let s1 : State := stateAt env0 s
  let s2 : State := stateAt env1 { s with mem := m1 }
  let s3 : State := stateAt env2 { s with mem := m2 }
  let s4 : State := stateAt env2 { s with mem := m3 }
  let s5 : State := stateAt env3 { s with mem := m4 }
  let s6 : State := stateAt env4 { s with mem := m5 }
  let s7 : State := stateAt env5 { s with mem := m6 }
  let s8 : State := stateAt env6 { s with mem := m7 }
  let s9 : State := stateAt env9 { s with mem := m8 }
  have hphi : denoteCode calls p168.instrs s =
      denoteCode calls p168Rest (stateAt env0 s) :=
    block168_phi_run_empty calls s hpre
  have hchain : denoteCode calls p168Rest (stateAt env0 s) =
      some (stateAt env9 { s with mem := m9 }) := by
    unfold p168Rest
    -- the three lifetime ends
    rw [denoteCode_lifetime_end calls env0 s "%15" 16
      (by dsimp only [env0]; b168_lk) (hlife 16 fr.xcarry)]
    rw [denoteCode_lifetime_end calls env0 s "%14" 48
      (by dsimp only [env0]; b168_lk) (hlife 48 fr.masks)]
    rw [denoteCode_lifetime_end calls env0 s "%13" 24
      (by dsimp only [env0]; b168_lk) (hlife 24 fr.carry)]
    conv_lhs => arg 3; change s1
    dsimp only [s1]
    -- the three `loads_limits` words
    rw [denoteCode_store64 calls env0 s "%2" "%11"
      (by dsimp only [env0]; b168_lk) (by dsimp only [env0]; b168_lk)]
    conv_lhs => arg 3; change stateAt env0 { s with mem := m1 }
    rw [denoteCode_gep8_lit calls env0 { s with mem := m1 }
      "%171" "%11" 8
      (by dsimp only [env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s2
    dsimp only [s2]
    rw [denoteCode_store64 calls env1 { s with mem := m1 } "%3" "%171"
      (by dsimp only [env1, env0]; b168_lk)
      (by dsimp only [env1]; b168_lk)]
    conv_lhs => arg 3; change stateAt env1 { s with mem := m2 }
    rw [denoteCode_gep8_lit calls env1 { s with mem := m2 }
      "%172" "%11" 16
      (by dsimp only [env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s3
    dsimp only [s3]
    rw [denoteCode_store64 calls env2 { s with mem := m2 } "%4" "%172"
      (by dsimp only [env2, env1, env0]; b168_lk)
      (by dsimp only [env2]; b168_lk)]
    conv_lhs => arg 3; change s4
    dsimp only [s4]
    -- the `TapeWriter`'s five words
    rw [denoteCode_storePtr calls env2 { s with mem := m3 } "%5" "%10"
      (by dsimp only [env2, env1, env0]; b168_lk)
      (by dsimp only [env2, env1, env0]; b168_lk)]
    rw [denoteCode_gep8_lit calls env2 { s with mem := m4 }
      "%173" "%10" 8
      (by dsimp only [env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s5
    dsimp only [s5]
    rw [denoteCode_store64 calls env3 { s with mem := m4 } "%6" "%173"
      (by dsimp only [env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env3]; b168_lk)]
    rw [denoteCode_gep8_lit calls env3 { s with mem := m5 }
      "%174" "%10" 16
      (by dsimp only [env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s6
    dsimp only [s6]
    rw [denoteCode_store64_lit calls env4 { s with mem := m5 } "%174" 0
      (by dsimp only [env4]; b168_lk)]
    rw [denoteCode_gep8_lit calls env4 { s with mem := m6 }
      "%175" "%10" 24
      (by dsimp only [env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s7
    dsimp only [s7]
    rw [denoteCode_storePtr calls env5 { s with mem := m6 } "%0" "%175"
      (by dsimp only [env5, env4, env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env5]; b168_lk)]
    rw [denoteCode_gep8_lit calls env5 { s with mem := m7 }
      "%176" "%10" 32
      (by dsimp only [env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s8
    dsimp only [s8]
    rw [denoteCode_store64 calls env6 { s with mem := m7 } "%1" "%176"
      (by dsimp only [env6, env5, env4, env3, env2, env1, env0]; b168_lk)
      (by dsimp only [env6]; b168_lk)]
    -- the three `gep`s that name the zeroed slots
    rw [denoteCode_gep8_lit calls env6 { s with mem := m8 }
      "%177" "%10" 40
      (by dsimp only [env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change stateAt env7 { s with mem := m8 }
    rw [denoteCode_gep8_lit calls env7 { s with mem := m8 }
      "%178" "%10" 48
      (by dsimp only [env7, env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change stateAt env8 { s with mem := m8 }
    rw [denoteCode_gep8_lit calls env8 { s with mem := m8 }
      "%179" "%10" 56
      (by dsimp only [env8, env7, env6, env5, env4, env3, env2, env1, env0]; b168_lk) (by decide)]
    conv_lhs => arg 3; change s9
    dsimp only [s9]
    -- the eight stores are `block168MemPre`
    have hm8 : m8 = block168MemPre s.mem fr := by
      dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
      rw [block168MemPre, limitBytes, writerFields]
      repeat' rw [JsonSeam.writeBytes_append]
      rfl
    rw [hm8]
    have hm177 : lookupName env9 "%177" = some (.ptr (atw + 40)) := by
      dsimp only [env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    rw [denoteCode_memset24 calls env9 { s with mem := block168MemPre s.mem fr } "%177"
      hm177 hmemset]
    rw [denoteCode_nil]
  refine ⟨stateAt env9 { s with mem := m9 }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hphi, hchain]
  · simpa [stateAt] using hpc
  · have hlook : lookupName (stateAt env9 { s with mem := m9 }).env "%169" =
        some (.int 1 v169) := by
      dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    simpa [v169, bitVec_ofInt1_negOne] using hlook
  · have hlook : lookupName (stateAt env9 { s with mem := m9 }).env "%170" =
        some (.int 64 v170) := by
      dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    simpa [v170, bitVec_ofInt64_zero] using hlook
  · dsimp only [stateAt]
  · have hlook : lookupName (stateAt env9 { s with mem := m9 }).env "%169" =
        some (.int 1 v169) := by
      dsimp only [stateAt, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0]
      b168_lk
    have heval : evalOperand (stateAt env9 { s with mem := m9 }) (.reg "%169") =
        some (.int 1 v169) :=
      BlockEval.evalOperand_reg_of _ _ _ _ hlook
    let st0 : State := stateAt env9 { s with mem := m9 }
    let st' : State := { st0 with pc := "202", pre := some st0.pc }
    refine ⟨st', ?_, ?_, rfl⟩
    · rw [show p168.term = .condbr (.reg "%169") "202" "180" from rfl,
        JsonEntrySteps.execTerm_condbr_true heval (show v169 = 1 from bitVec_ofInt1_negOne)]
    · simp [st', st0, stateAt, hpc]

#print axioms bitVec_ofInt1_negOne -- expected: [propext]
#print axioms bitVec_ofInt64_zero -- expected: [propext]
#print axioms block168_phi_run_empty -- expected: [propext, Quot.sound]
#print axioms block168_empty -- expected: [propext, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
