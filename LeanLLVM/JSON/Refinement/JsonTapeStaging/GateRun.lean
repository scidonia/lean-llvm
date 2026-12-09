/-
The staging slice's document gate: from the ABI entry state to the loop head at
`pc = "80"`, `pre = some "73"`, through the length, byte-order-mark and arena
setup blocks and the gate's shared tail.  The proof elaborates from `Base.lean`
and, for the window row's `utf8Window`, `JsonUtf8IR`; nothing else outside this
file is named.

The gate's accepted prefixes each reach `StageGateHead`, the loop head at
`i = 0` with the seven argument cells the gate resolves.  The public
`stageGate_run` states the frozen gate row, and `stageGate_run_head` states the
same path at the `StageGateHead` form the walk's own wrapper consumes.  The
public `stageGate_run_head_window` additionally carries the facts the staged
UTF-8 call and the tail walk read at that head: `%69` is the window base and the
three zero prefix bytes plus the padded document read as one window at
`fr.arena.win - 3`.
-/

import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonUtf8IR

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonS1BlocksRefine


private theorem apart_symm {a n b m : Nat} (h : RegionsApart a n b m) :
    RegionsApart b m a n := by
  rcases h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem apart_mono_left {a n b m a' n' : Nat} (h : RegionsApart a n b m)
    (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) : RegionsApart a' n' b m := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem apart_or {a n b m : Nat} (h : RegionsApart a n b m) :
    a + n ≤ b ∨ b + m ≤ a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h

private theorem stateAt_self (s : State) : stateAt s.env s = s := rfl

private theorem step_stateAt {calls : Calls} {f : Function} {s : State} {c : Ctrl}
    (h : LeanLLVM.step calls f (stateAt s.env s) = c) : LeanLLVM.step calls f s = c := by
  rwa [stateAt_self] at h

private theorem s_align16_le (a : Nat) : align16 a ≤ a := by
  unfold align16
  simpa [Nat.mul_comm] using Nat.div_mul_le_self a 16

private theorem s_align16_gt (a : Nat) : a < align16 a + 16 := by
  unfold align16
  have hq := Nat.div_add_mod a 16
  have hr := Nat.mod_lt a (by decide : 0 < 16)
  omega

private theorem s_align16_add (a m : Nat) : align16 (a + 16 * m) = align16 a + 16 * m := by
  unfold align16
  rw [show a + 16 * m = 16 * m + a by omega]
  rw [Nat.mul_add_div (by decide : 0 < 16) m a]
  omega

private theorem s_four_epWords {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) :
    4 * epWordsOf bs = 16 * (16 * blocksOf bs.length + 2) := by
  have h : epWordsOf bs = 64 * blocksOf bs.length + 8 := rfl
  rw [h]
  omega

private theorem s_xp_eq {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.xp = ar.ep + 4 * ar.epWords := by
  have h4 : 4 * epWordsOf bs = 16 * (16 * blocksOf bs.length + 2) := s_four_epWords ar
  have h16 : 4 * ar.epWords = 16 * (16 * blocksOf bs.length + 2) := by
    have h : ar.epWords = 64 * blocksOf bs.length + 8 := rfl
    rw [h]
    omega
  calc ar.xp = align16 (base + 15 + 4 * epWordsOf bs) := ar.hXp
    _ = align16 (base + 15) + 16 * (16 * blocksOf bs.length + 2) := by
      rw [h4, s_align16_add]
    _ = ar.ep + 4 * ar.epWords := by rw [ar.hEp, h16]

private theorem s_ep_bounds {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.ep ∧ ar.ep ≤ base + 15 := by
  have h1 : align16 (base + 15) ≤ base + 15 := s_align16_le _
  have h2 : base + 15 < align16 (base + 15) + 16 := s_align16_gt _
  rw [ar.hEp]
  omega

private theorem s_win_end {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.win + 64 * blocksOf bs.length ≤ base + arenaBytes bs := by
  have hxp := s_xp_eq ar
  have hep := (s_ep_bounds ar).2
  have hEW : 4 * ar.epWords = 256 * blocksOf bs.length + 32 := by
    have h : ar.epWords = 64 * blocksOf bs.length + 8 := rfl
    rw [h]
    omega
  have hXW : 4 * xpWordsOf bs = 256 * blocksOf bs.length + 288 := by
    unfold xpWordsOf
    omega
  have hSB : scratchBytesOf bs = bs.length + 64 := by
    unfold scratchBytesOf
    omega
  have hAr : arenaBytes bs = 512 * blocksOf bs.length + 2 * bs.length + 547 := by
    unfold arenaBytes
    omega
  have hsc := ar.hScratch
  have hwi := ar.hWindow
  have hwn := ar.hWin
  have hlt := blocksOf_lt bs.length
  omega

/-! ### The arena's pieces inside its own extent -/

private theorem s_ep_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.ep + 4 * ar.epWords ≤ base + arenaBytes bs := by
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := s_win_end ar
  omega

private theorem s_xp_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.xp := by
  have h0 := (s_ep_bounds ar).1
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  omega

private theorem s_xp_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.xp + 4 * ar.xpWords ≤ base + arenaBytes bs := by
  show ar.xp + 4 * xpWordsOf bs ≤ base + arenaBytes bs
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := s_win_end ar
  omega

private theorem s_win_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.win := by
  have h0 := (s_ep_bounds ar).1
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  omega

private theorem s_window_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.window := by
  have h0 := (s_ep_bounds ar).1
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  omega

/-! ### Slot separation -/

private theorem s_frame_apart_arena {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) {s m a n : Nat}
    (hs0 : fr.alloc ≤ s) (hs1 : s + m ≤ fr.alloc + 296)
    (ha0 : fr.base ≤ a) (ha1 : a + n ≤ fr.base + arenaBytes bs)
    (h : RegionsApart fr.alloc 296 fr.base (arenaBytes bs)) :
    RegionsApart s m a n := by
  rcases h with h | h
  · left
    omega
  · right
    omega

private theorem s_arena_apart_frame {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) {s m a n : Nat}
    (hs0 : fr.alloc ≤ s) (hs1 : s + m ≤ fr.alloc + 296)
    (ha0 : fr.base ≤ a) (ha1 : a + n ≤ fr.base + arenaBytes bs)
    (h : RegionsApart fr.alloc 296 fr.base (arenaBytes bs)) :
    RegionsApart a n s m := by
  rcases h with h | h
  · right
    omega
  · left
    omega

private theorem stageLoop_separated_of_pre {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAbase, -⟩ := hpre
  have hep0 : fr.base ≤ fr.arena.ep := (s_ep_bounds fr.arena).1
  have hxpEq := s_xp_eq fr.arena
  have hsc := fr.arena.hScratch
  have hwi := fr.arena.hWindow
  have hwn := fr.arena.hWin
  have hwinEnd := s_win_end fr.arena
  unfold StageFrame.carry StageFrame.xcarry StageFrame.entw StageFrame.xcount
    StageFrame.masks at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · right
    omega
  · right
    show fr.arena.xp + 4 * xpWordsOf bs ≤ fr.arena.win
    omega
  · left
    omega
  · exact s_frame_apart_arena fr (by omega) (by omega) hep0 (s_ep_hi fr.arena) hAbase
  · right
    omega
  · exact s_frame_apart_arena fr (by omega) (by omega) (s_xp_lo fr.arena) (s_xp_hi fr.arena) hAbase
  · left
    omega
  · exact s_frame_apart_arena fr (by omega) (by omega) (s_win_lo fr.arena) hwinEnd hAbase
  · exact s_frame_apart_arena fr (by omega) (by omega) hep0 (s_ep_hi fr.arena) hAbase
  · exact s_frame_apart_arena fr (by omega) (by omega) (s_xp_lo fr.arena) (s_xp_hi fr.arena) hAbase
  · left
    omega
  · right
    omega
  · left
    omega
  · right
    omega
  · exact s_arena_apart_frame fr (by omega) (by omega) (s_win_lo fr.arena) hwinEnd hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) (s_xp_lo fr.arena) (s_xp_hi fr.arena) hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) hep0 (s_ep_hi fr.arena) hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) hep0 (s_ep_hi fr.arena) hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) (s_win_lo fr.arena) hwinEnd hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) (s_win_lo fr.arena) hwinEnd hAbase
  · exact s_arena_apart_frame fr (by omega) (by omega) hep0 (s_ep_hi fr.arena) hAbase
  · right
    omega
  · left
    omega
  · exact s_arena_apart_frame fr (by omega) (by omega) (s_xp_lo fr.arena) (s_xp_hi fr.arena) hAbase
  · exact s_frame_apart_arena fr (by omega) (by omega) (s_win_lo fr.arena) hwinEnd hAbase
  · exact s_frame_apart_arena fr (by omega) (by omega) (s_xp_lo fr.arena) (s_xp_hi fr.arena) hAbase
  · right
    omega
  · right
    omega

def StageGateHead {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (env : Env) : Prop :=
  StageLoopHead bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
    0 0 0 0 false mem env ∧
  lookupName env "%0"  = some (.ptr fr.data) ∧
  lookupName env "%47" = some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) ∧
  lookupName env "%67" = some (.ptr fr.arena.scratch) ∧
  lookupName env "%11" = some (.ptr (fr.alloc + 80)) ∧
  lookupName env "%17" = some (.ptr (fr.alloc + 216)) ∧
  lookupName env "%12" = some (.ptr (fr.alloc + 104)) ∧
  lookupName env "%10" = some (.ptr fr.tw)

private def gBlockEntry : Block := tapeStagingFunction.blocks[0]'(by decide)

private theorem gFindEntry : tapeStagingFunction.findBlock "entry" = some gBlockEntry := by
  decide

private theorem gEntry_instrs :
    gBlockEntry.instrs =
      [.alloca "%9" (.int 64) 8,
       .alloca "%10" (.struct "TapeWriter" 72) 8,
       .alloca "%11" (.struct "loads_limits" 24) 8,
       .alloca "%12" (.struct "loads_error" 16) 8,
       .alloca "%13" (.struct "s1_carry" 24) 8,
       .alloca "%14" (.struct "s1_masks" 48) 8,
       .alloca "%15" (.array 2 (.int 64)) 16,
       .alloca "%16" (.int 64) 8,
       .alloca "%17" (.struct "loads_sink" 80) 8,
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 8), (.ptr, .reg "%9")],
       .store (.int 64) (lit 64 0) (.reg "%9"),
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 72), (.ptr, .reg "%10")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%11")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%12")],
       .gep "%18" (.int 8) (.reg "%7") (lit 64 8),
       .gep "%19" (.int 8) (.reg "%7") (lit 64 16),
       .gep "%20" (.int 8) (.reg "%7") (lit 64 24),
       .gep "%21" (.int 8) (.reg "%7") (lit 64 32),
       .gep "%22" (.int 8) (.reg "%7") (lit 64 40),
       .icmp "%23" .ugt 64 (.reg "%1") (.reg "%2"),
       .icmp "%24" .ugt 64 (.reg "%1") (lit 64 1073741823),
       .binop "%25" .or 1 (.reg "%24") (.reg "%23"),
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%7"), (.int 8, lit 8 0), (.int 64, lit 64 48), (.int 1, lit 1 0)]] := by
  decide

private def gBlock27 : Block := tapeStagingFunction.blocks[2]'(by decide)

private theorem gFind27 : tapeStagingFunction.findBlock "27" = some gBlock27 := by
  decide

private theorem g27_instrs :
    gBlock27.instrs = [.icmp "%28" .ugt 64 (.reg "%1") (lit 64 2)] := by
  decide

private def gBlock29 : Block := tapeStagingFunction.blocks[3]'(by decide)

private theorem gFind29 : tapeStagingFunction.findBlock "29" = some gBlock29 := by
  decide

private theorem g29_instrs :
    gBlock29.instrs =
      [.load "%30" (.int 8) (.reg "%0"),
       .icmp "%31" .eq 8 (.reg "%30") (lit 8 (-17))] := by
  decide

private def gBlock32 : Block := tapeStagingFunction.blocks[4]'(by decide)

private theorem gFind32 : tapeStagingFunction.findBlock "32" = some gBlock32 := by
  decide

private theorem g32_instrs :
    gBlock32.instrs =
      [.gep "%33" (.int 8) (.reg "%0") (lit 64 1),
       .load "%34" (.int 8) (.reg "%33"),
       .icmp "%35" .eq 8 (.reg "%34") (lit 8 (-69))] := by
  decide

private def gBlock36 : Block := tapeStagingFunction.blocks[5]'(by decide)

private theorem gFind36 : tapeStagingFunction.findBlock "36" = some gBlock36 := by
  decide

private theorem g36_instrs :
    gBlock36.instrs =
      [.gep "%37" (.int 8) (.reg "%0") (lit 64 2),
       .load "%38" (.int 8) (.reg "%37"),
       .icmp "%39" .eq 8 (.reg "%38") (lit 8 (-65))] := by
  decide

private def gBlock41 : Block := tapeStagingFunction.blocks[7]'(by decide)

private theorem gFind41 : tapeStagingFunction.findBlock "41" = some gBlock41 := by
  decide

private theorem g41_instrs :
    gBlock41.instrs =
      [.binop "%42" .add 64 (.reg "%1") (lit 64 63),
       .binop "%43" .lshr 64 (.reg "%42") (lit 64 6),
       .binop "%44" .and 64 (.reg "%42") (lit 64 2147483584),
       .binop "%45" .or 64 (.reg "%44") (lit 64 8),
       .binop "%46" .add 64 (.reg "%44") (lit 64 72),
       .binop "%47" .add 64 (.reg "%1") (lit 64 64),
       .binop "%48" .add 64 (.reg "%45") (.reg "%46"),
       .binop "%49" .shl 64 (.reg "%48") (lit 64 2),
       .binop "%50" .add 64 (.reg "%1") (lit 64 163),
       .binop "%51" .add 64 (.reg "%50") (.reg "%47"),
       .binop "%52" .add 64 (.reg "%51") (.reg "%49"),
       .call "%53" (.ptr) "malloc" [(.int 64, .reg "%52")],
       .icmpPtr "%54" .eq (.reg "%53") (.imm .null)] := by
  decide

private def gBlock56 : Block := tapeStagingFunction.blocks[9]'(by decide)

private theorem gFind56 : tapeStagingFunction.findBlock "56" = some gBlock56 := by
  decide

private theorem g56_instrs :
    gBlock56.instrs =
      [.ptrtoint "%57" (.reg "%53"),
       .binop "%58" .add 64 (.reg "%57") (lit 64 15),
       .binop "%59" .and 64 (.reg "%58") (lit 64 (-16)),
       .inttoptr "%60" (.reg "%59"),
       .binop "%61" .shl 64 (.reg "%45") (lit 64 2),
       .binop "%62" .add 64 (.reg "%58") (.reg "%61"),
       .binop "%63" .and 64 (.reg "%62") (lit 64 (-16)),
       .inttoptr "%64" (.reg "%63"),
       .binop "%65" .shl 64 (.reg "%46") (lit 64 2),
       .binop "%66" .add 64 (.reg "%63") (.reg "%65"),
       .inttoptr "%67" (.reg "%66"),
       .binop "%68" .add 64 (.reg "%66") (.reg "%47"),
       .inttoptr "%69" (.reg "%68"),
       .gep "%70" (.int 8) (.reg "%69") (lit 64 3),
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%69"), (.int 8, lit 8 0), (.int 64, lit 64 3), (.int 1, lit 1 0)],
       .gep "%71" (.int 8) (.reg "%70") (.reg "%1"),
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%71"), (.int 8, lit 8 0), (.int 64, lit 64 128), (.int 1, lit 1 0)],
       .callVoid "llvm.memcpy.p0.p0.i64"
         [(.ptr, .reg "%70"), (.ptr, .reg "%0"), (.int 64, .reg "%1"), (.int 1, lit 1 0)],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%15"), (.int 8, lit 8 0), (.int 64, lit 64 16), (.int 1, lit 1 0)],
       .callVoid "llvm.memset.p0.i64"
         [(.ptr, .reg "%13"), (.int 8, lit 8 0), (.int 64, lit 64 24), (.int 1, lit 1 0)],
       .icmp "%72" .eq 64 (.reg "%1") (lit 64 0)] := by
  decide

private def gBlock73 : Block := tapeStagingFunction.blocks[10]'(by decide)

private theorem gFind73 : tapeStagingFunction.findBlock "73" = some gBlock73 := by
  decide

private theorem g73_instrs :
    gBlock73.instrs =
      [.gep "%74" (.int 8) (.reg "%14") (lit 64 8),
       .gep "%75" (.int 8) (.reg "%14") (lit 64 16),
       .gep "%76" (.int 8) (.reg "%14") (lit 64 24),
       .gep "%77" (.int 8) (.reg "%14") (lit 64 32),
       .gep "%78" (.int 8) (.reg "%14") (lit 64 40),
       .call "%79" (.int 64) "llvm.umax.i64"
         [(.int 64, .reg "%43"), (.int 64, lit 64 1)]] := by
  decide

/-! ### The step bank

`BlockEval`'s chain steps cover the 64-bit register/register and
register/immediate shapes.  The gate additionally needs nine allocas, byte loads
and stores, the five immediate `gep i8`s, `icmp ugt`, `ptrtoint`, `inttoptr` and
the null test; each is `evalInstr`'s own definition at that shape, and each
`denoteCode` form is the corresponding one-instruction step. -/

private theorem g_step_alloca (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (al : Nat) :
    evalInstr calls (stateAt env s) (.alloca d ty al) =
      some (stateAt ((d, .ptr s.next) :: env) { s with next := s.next + ty.sizeBytes }) := by
  simp only [evalInstr, stateAt]

private theorem g_denote_alloca (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (al : Nat) (is : List Instr) :
    denoteCode calls (.alloca d ty al :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt ((d, .ptr s.next) :: env) { s with next := s.next + ty.sizeBytes }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_alloca calls env s d ty al)]

private theorem g_step_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    (c : BitVec 64) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (c.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls (stateAt env s) (.gep d (.int 8) (.reg base) (.imm (.int 64 c))) =
      some (stateAt ((d, .ptr (a + (c.signExtend 64).toNat)) :: env) s) := by
  rw [evalInstr_gep_i8 (s := stateAt env s)
    (hb := evalOperand_reg_of env s base (.ptr a) hb)
    (ho := evalOperand_lit_of _ 64 c) (hpos := hpos)]
  simp only [stateAt, State.bind]

private theorem g_denote_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    (c : BitVec 64) {a : Nat}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (c.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + (c.signExtend 64).toNat)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_gep8_imm calls env s d base c hb hpos)]

private theorem g_step_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some (natToBytes v.toNat 1)) :
    evalInstr calls (stateAt env s) (.load d (.int 8) (.reg p)) =
      some (stateAt ((d, .int 8 v) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, hp, State.bind, hv, loadValue,
    show ((8 : Nat) = 0) = False from by decide, ite_false, Option.map, natToBytes_toNat,
    show (256 : Nat) ^ 1 = 2 ^ 8 from by decide, Nat.mod_eq_of_lt v.isLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem g_denote_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {v : BitVec 8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some (natToBytes v.toNat 1)) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 v) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_load8 calls env s d p hp hv)]

private theorem g_step_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.int 64) (.imm (.int 64 c)) (.reg p)) =
      some (stateAt env { s with mem := writeBytes s.mem a (natToBytes c.toNat 8) }) := by
  simp only [evalInstr, evalOperand, stateAt, hp, State.bind, Const.toValue, storeValue,
    Option.map, ite_true, show ((64 : Nat) = 64) = True from by decide]

private theorem g_denote_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.imm (.int 64 c)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes c.toNat 8) }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_store_imm64 calls env s p hp)]

private theorem g_step_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt w (.reg a) (.reg b)) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, ha, hb, State.bind, evalICmpNat, Const.toValue,
    Value.intToNat, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem g_denote_icmp_ugt_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.icmp d .ugt w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_icmp_ugt_reg calls env s d a b ha hb)]

private theorem g_step_icmp_ugt_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.icmp d .ugt w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, ha, State.bind, evalICmpNat, Const.toValue,
    Value.intToNat, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem g_denote_icmp_ugt_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d .ugt w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ugt x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_icmp_ugt_imm calls env s d a ha)]

private theorem g_step_icmp_eq_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (stateAt env s) (.icmp d .eq w (.reg a) (.imm (.int w c))) =
      some (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, ha, State.bind, evalICmpNat, Const.toValue,
    Value.intToNat, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem g_denote_icmp_eq_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d .eq w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .eq x c)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_icmp_eq_imm calls env s d a ha)]

private theorem g_step_or_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (stateAt env s) (.binop d .or w (.reg a) (.reg b)) =
      some (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, ha, hb, State.bind, evalBinopNat, evalBinop,
    Value.intToNat, Option.map, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem g_denote_or_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_or_reg calls env s d a b ha hb)]

private theorem g_step_icmpPtr_eq_null (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat}
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.icmpPtr d .eq (.reg p) (.imm .null)) =
      some (stateAt ((d, .int 1 (BitVec.ofBool (a = 0))) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, hp, State.bind, Const.toValue, Option.map,
    ite_true, evalICmpPtr_eq]

private theorem g_denote_icmpPtr_eq_null (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.icmpPtr d .eq (.reg p) (.imm .null) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (BitVec.ofBool (a = 0))) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_icmpPtr_eq_null calls env s d p hp)]

private theorem g_step_ptrtoint (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (ha : a < 2 ^ 64) :
    evalInstr calls (stateAt env s) (.ptrtoint d (.reg p)) =
      some (stateAt ((d, .ofAddr a) :: env) s) := by
  simp only [evalInstr, evalOperand, stateAt, hp, State.bind, ha, ite_true]

private theorem g_denote_ptrtoint (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat}
    (hp : lookupName env p = some (.ptr a)) (ha : a < 2 ^ 64) (is : List Instr) :
    denoteCode calls (.ptrtoint d (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ofAddr a) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_ptrtoint calls env s d p hp ha)]

private theorem g_step_inttoptr (calls : Calls) (env : Env) (s : State) (d p : String)
    {w : Nat} {x : BitVec w} (hw : w = 64)
    (hp : lookupName env p = some (.int w x)) :
    evalInstr calls (stateAt env s) (.inttoptr d (.reg p)) =
      some (stateAt ((d, .ptr x.toNat) :: env) s) := by
  subst hw
  simp only [evalInstr, evalOperand, stateAt, hp, State.bind, Value.toAddr,
    show ((64 : Nat) = 64) = True from by decide, ite_true, Option.map]

private theorem g_denote_inttoptr (calls : Calls) (env : Env) (s : State) (d p : String)
    {w : Nat} {x : BitVec w} (hw : w = 64)
    (hp : lookupName env p = some (.int w x)) (is : List Instr) :
    denoteCode calls (.inttoptr d (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr x.toNat) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ (g_step_inttoptr calls env s d p hw hp)]

/-! ### The entry block's allocation sizes -/

private theorem g_alloca_sizes :
    (Ty.int 64).sizeBytes = 8 ∧ (Ty.struct "TapeWriter" 72).sizeBytes = 72 ∧
    (Ty.struct "loads_limits" 24).sizeBytes = 24 ∧
    (Ty.struct "loads_error" 16).sizeBytes = 16 ∧
    (Ty.struct "s1_carry" 24).sizeBytes = 24 ∧
    (Ty.struct "s1_masks" 48).sizeBytes = 48 ∧
    (Ty.array 2 (Ty.int 64)).sizeBytes = 16 ∧
    (Ty.struct "loads_sink" 80).sizeBytes = 80 := by
  decide

/-! ### The gate's arithmetic

`align16` is `16 * (a / 16)`, the emitted `and i64 %x, -16`.  `%44` is the mask
`2147483584 = 2 ^ 31 - 64`, which clears the low six bits of a length below
`2 ^ 31`. -/

private theorem g_align16_add_mul16 (a k : Nat) : align16 (a + 16 * k) = align16 a + 16 * k := by
  unfold align16
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16), Nat.mul_add]

private theorem g_align16_le (a : Nat) : align16 a ≤ a := by
  unfold align16
  have := Nat.div_mul_le_self a 16
  omega

private theorem g_align16_ge (a : Nat) : a ≤ align16 a + 15 := by
  unfold align16
  have h := Nat.div_add_mod a 16
  have hr := Nat.mod_lt a (by decide : 0 < 16)
  omega

private theorem g_nat_and_mask (x : Nat) (hx : x < 2 ^ 31) :
    x &&& (2 ^ 31 - 64) = 64 * (x / 64) := by
  have hm : (2 ^ 31 - 64 : Nat) = (2 ^ 25 - 1) * 2 ^ 6 := by decide
  have h64 : (64 : Nat) = 2 ^ 6 := by decide
  rw [hm, h64, show (2 ^ 6 * (x / 2 ^ 6)) = ((x / 2 ^ 6) * 2 ^ 6) from Nat.mul_comm _ _]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h6 : 6 ≤ j
  · have hd6 : decide (6 ≤ j) = true := decide_eq_true h6
    have hshift : (x / 2 ^ 6).testBit (j - 6) = x.testBit j := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 6 + (j - 6) = j from by omega]
    rw [hd6, hshift]
    by_cases hj : j < 31
    · rw [show decide (j - 6 < 25) = true from decide_eq_true (by omega)]
      simp
    · rw [show decide (j - 6 < 25) = false from decide_eq_false (by omega)]
      have hxbit : x.testBit j = false :=
        Nat.testBit_lt_two_pow (by
          have h2 : 2 ^ 31 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      rw [hxbit]
      simp
  · rw [show decide (6 ≤ j) = false from decide_eq_false h6]
    simp

private theorem g_nat_and_neg16 (x : Nat) (hx : x < 2 ^ 64) :
    x &&& (2 ^ 64 - 16) = 16 * (x / 16) := by
  have hm : (2 ^ 64 - 16 : Nat) = (2 ^ 60 - 1) * 2 ^ 4 := by decide
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  rw [hm, h16, show (2 ^ 4 * (x / 2 ^ 4)) = ((x / 2 ^ 4) * 2 ^ 4) from Nat.mul_comm _ _]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ j
  · have hd4 : decide (4 ≤ j) = true := decide_eq_true h4
    have hshift : (x / 2 ^ 4).testBit (j - 4) = x.testBit j := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 4 + (j - 4) = j from by omega]
    rw [hd4, hshift]
    by_cases hj : j < 64
    · rw [show decide (j - 4 < 60) = true from decide_eq_true (by omega)]
      simp
    · rw [show decide (j - 4 < 60) = false from decide_eq_false (by omega)]
      have hxbit : x.testBit j = false :=
        Nat.testBit_lt_two_pow (by
          have h2 : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      rw [hxbit]
      simp
  · rw [show decide (4 ≤ j) = false from decide_eq_false h4]
    simp

private theorem g_toNat_and_neg16 (x : BitVec 64) :
    (x &&& BitVec.ofInt 64 (-16)).toNat = align16 x.toNat := by
  rw [BitVec.toNat_and,
    show (BitVec.ofInt 64 (-16)).toNat = 2 ^ 64 - 16 from by decide]
  exact g_nat_and_neg16 x.toNat x.isLt

private theorem g_toNat_and_mask (x : BitVec 64) (hx : x.toNat < 2 ^ 31) :
    (x &&& BitVec.ofInt 64 2147483584).toNat = 64 * (x.toNat / 64) := by
  rw [BitVec.toNat_and,
    show (BitVec.ofInt 64 2147483584).toNat = 2 ^ 31 - 64 from by decide]
  exact g_nat_and_mask x.toNat hx

/-! ### The block loop's zero head

At `i = 0` every prefix is empty: the carry is `⟨false,false⟩`, the quote
accumulator is zero, and the previous block's lane-sixty-three bit is clear. -/

private theorem g_kCarry_zero (bs : List UInt8) : kCarry bs 0 = ⟨false, false⟩ := rfl

private theorem g_kQuotePrefix_zero (bs : List UInt8) : kQuotePrefix bs 0 = 0 := rfl

private theorem g_kEntryPrefix_zero (bs : List UInt8) : kEntryPrefix bs 0 = [] := rfl

private theorem g_kEscapePrefix_zero (bs : List UInt8) : kEscapePrefix bs 0 = [] := by
  unfold kEscapePrefix kEscapeGo
  rfl

private theorem g_natToBytes_zero : ∀ w : Nat, natToBytes 0 w = List.replicate w 0
  | 0 => rfl
  | n + 1 => by
      show UInt8.ofNat 0 :: natToBytes 0 n = List.replicate (n + 1) 0
      rw [g_natToBytes_zero n]
      rfl

private theorem g_lastBackslash_zero (bs : List UInt8) : lastBackslash bs 0 = false := by
  unfold lastBackslash
  rfl

private theorem g_carrySlot_zero :
    LeanLLVM.Refinement.JsonS1MasksIR.carrySlot false false false = List.replicate 24 0 := by
  simp only [LeanLLVM.Refinement.JsonS1MasksIR.carrySlot, g_natToBytes_zero,
    show (if false = true then 1 else 0) = 0 from by decide,
    show (if false = true then 0xFFFFFFFFFFFFFFFF else 0) = 0 from by decide]
  decide

private theorem g_kCarrySlot_zero (bs : List UInt8) :
    kCarrySlot bs 0 = List.replicate 24 0 := by
  rw [kCarrySlot, g_lastBackslash_zero, g_kCarry_zero, g_carrySlot_zero]

private theorem g_stage1PrevS_zero (bs : List UInt8) : stage1PrevS bs 0 = false := by
  unfold stage1PrevS
  rfl


/-! ### The entry state's arguments -/

private theorem g_entryEnv {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%0"
        = some (.ptr fr.data) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%1"
        = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%2"
        = some (.int 64 (BitVec.ofNat 64 l.maxInput)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%3"
        = some (.int 64 (BitVec.ofNat 64 l.maxDepth)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%4"
        = some (.int 64 (BitVec.ofNat 64 l.maxTokens)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%5"
        = some (.ptr fr.recv) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%6"
        = some (.int 64 (BitVec.ofNat 64 fr.cap)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%7"
        = some (.ptr fr.out) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [EntryState, tapeStagingFunction, StageFrame.args, List.zip, List.map, lookupName]

/-! ### The entry block's two writes

`store i64 0, ptr %9` writes the escape count slot, then `memset %7, 0, 48, 1`
zeroes the outcome header.  The two writes are the block's only memory effects,
and `StagePre` already holds the header and the count slot at the same values. -/

private def gEntryMem {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Mem :=
  writeBytes (writeBytes mem fr.alloc (natToBytes 0 8)) fr.out (List.replicate 48 0)

private theorem g_entryMem_data {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) :
    readBytes (gEntryMem fr mem) fr.data bs.length = some bs := by
  obtain ⟨hdat, -, -, -, -, hdo, -, -, had, -, -, -⟩ := hpre
  unfold gEntryMem
  have hdo' : fr.data + bs.length ≤ fr.out ∨ fr.out + 48 ≤ fr.data := hdo
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ hdo']
  have hcond : fr.data + bs.length ≤ fr.alloc ∨
      fr.alloc + (natToBytes 0 8).length ≤ fr.data := by
    rcases had with h | h
    · exact Or.inr (by rw [natToBytes_length]; omega)
    · exact Or.inl h
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ hcond]
  exact hdat

private theorem g_natToBytes_one (v : UInt8) : natToBytes v.toNat 1 = [v] := by
  show UInt8.ofNat (v.toNat % 256) :: natToBytes (v.toNat / 256) 0 = [v]
  rw [Nat.mod_eq_of_lt (UInt8.toNat_lt v), UInt8.ofNat_toNat]
  rfl

private theorem g_readBytes_one_of_readByte {m : Mem} {a : Nat} {b : UInt8}
    (h : readByte m a = some b) : readBytes m a 1 = some (natToBytes b.toNat 1) := by
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_one, h, g_natToBytes_one]
  rfl

/-! ### Block 27

`%28 = icmp ugt %1, 2`: the length against the two-byte gate. -/

private theorem g_gate27_denote (calls : Calls) (env : Env) (s : State) (n : BitVec 64)
    (h1 : lookupName env "%1" = some (.int 64 n)) :
    denoteCode calls gBlock27.instrs (stateAt env s) =
      some (stateAt (("%28", .int 1 (evalICmp .ugt n (BitVec.ofInt 64 2))) :: env) s) := by
  rw [g27_instrs]
  simp only [JsonPipelineIR.lit]
  rw [g_denote_icmp_ugt_imm calls env s "%28" "%1" h1 []]
  rw [denoteCode_nil]


/-! ### The gate's branch bits

`icmp ugt a b` is `b.ult a`, so it is clear exactly when `a.toNat ≤ b.toNat`. -/

private theorem g_ugt_zero {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    evalICmp .ugt a b = 0 := by
  show BitVec.ofBool (BitVec.ult b a) = 0
  have hb : BitVec.ult b a = false := by
    simp only [BitVec.ult, Nat.not_lt.mpr h]
    rfl
  rw [hb]
  rfl

private theorem g_ugt_one {a b : BitVec 64} (h : b.toNat < a.toNat) :
    evalICmp .ugt a b = 1 := by
  show BitVec.ofBool (BitVec.ult b a) = 1
  have hb : BitVec.ult b a = true := by
    simp only [BitVec.ult, h]
    rfl
  rw [hb]
  rfl

private theorem g_gate27_term : gBlock27.term = .condbr (.reg "%28") "29" "41" := by
  decide

private def gJump (s : State) (env : Env) (pc pre : String) : Ctrl :=
  .jump { s with env := env, pc := pc, pre := some pre }

/-! ### Blocks 29, 32 and 36

The byte-order-mark byte loads.  Each block loads one byte of the document and
compares it with the pinned byte; the load's value comes from the caller's own
`readBytes`, so the branch bit is the document's byte, not a re-typed numeral. -/

private theorem g_gate27_step_zero (calls : Calls) (env : Env) (s : State) (n : BitVec 64)
    (hpc : s.pc = "27") (h1 : lookupName env "%1" = some (.int 64 n))
    (hz : evalICmp .ugt n (BitVec.ofInt 64 2) = 0) :
    LeanLLVM.step calls tapeStagingFunction (stateAt env s) =
      gJump s (("%28", .int 1 0) :: env) "41" "27" := by
  have hbody := g_gate27_denote calls env s n h1
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind27) hbody]
  rw [g_gate27_term]
  have hval : evalOperand (stateAt (("%28",
      .int 1 (evalICmp .ugt n (BitVec.ofInt 64 2))) :: env) s) (.reg "%28") =
      some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]

private theorem g_gate27_step_one (calls : Calls) (env : Env) (s : State) (n : BitVec 64)
    (hpc : s.pc = "27") (h1 : lookupName env "%1" = some (.int 64 n))
    (ho : evalICmp .ugt n (BitVec.ofInt 64 2) = 1) :
    LeanLLVM.step calls tapeStagingFunction (stateAt env s) =
      gJump s (("%28", .int 1 1) :: env) "29" "27" := by
  have hbody := g_gate27_denote calls env s n h1
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind27) hbody]
  rw [g_gate27_term]
  have hval : evalOperand (stateAt (("%28",
      .int 1 (evalICmp .ugt n (BitVec.ofInt 64 2))) :: env) s) (.reg "%28") =
      some (.int 1 1) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, ho])
  rw [execTerm_condbr_true hval rfl]
  simp only [gJump, stateAt, hpc, ho]

private theorem g_gate29_denote (calls : Calls) (env : Env) (s : State) (p : Nat) (b : BitVec 8)
    (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem p 1 = some (natToBytes b.toNat 1)) :
    denoteCode calls gBlock29.instrs (stateAt env s) =
      some (stateAt (("%31", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-17)))) ::
        ("%30", .int 8 b) :: env) s) := by
  rw [g29_instrs]
  simp only [JsonPipelineIR.lit]
  rw [g_denote_load8 calls env s "%30" "%0" h0 hm _]
  rw [g_denote_icmp_eq_imm calls _ s "%31" "%30" (by rw [lookupName_cons_self]) _]
  rw [denoteCode_nil]

private theorem g_gate32_denote (calls : Calls) (env : Env) (s : State) (p : Nat) (b : BitVec 8)
    (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem (p + 1) 1 = some (natToBytes b.toNat 1)) :
    denoteCode calls gBlock32.instrs (stateAt env s) =
      some (stateAt (("%35", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-69)))) ::
        ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env) s) := by
  rw [g32_instrs]
  simp only [JsonPipelineIR.lit]
  rw [g_denote_gep8_imm calls env s "%33" "%0" (BitVec.ofInt 64 1) h0 (by decide) _]
  simp only [show (BitVec.signExtend 64 (BitVec.ofInt 64 1)).toNat = 1 from by decide]
  rw [g_denote_load8 calls _ s "%34" "%33" (by rw [lookupName_cons_self])
    (by simpa using hm) _]
  rw [g_denote_icmp_eq_imm calls _ s "%35" "%34" (by rw [lookupName_cons_self]) _]
  rw [denoteCode_nil]

private theorem g_gate36_denote (calls : Calls) (env : Env) (s : State) (p : Nat) (b : BitVec 8)
    (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem (p + 2) 1 = some (natToBytes b.toNat 1)) :
    denoteCode calls gBlock36.instrs (stateAt env s) =
      some (stateAt (("%39", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-65)))) ::
        ("%38", .int 8 b) :: ("%37", .ptr (p + 2)) :: env) s) := by
  rw [g36_instrs]
  simp only [JsonPipelineIR.lit]
  rw [g_denote_gep8_imm calls env s "%37" "%0" (BitVec.ofInt 64 2) h0 (by decide) _]
  simp only [show (BitVec.signExtend 64 (BitVec.ofInt 64 2)).toNat = 2 from by decide]
  rw [g_denote_load8 calls _ s "%38" "%37" (by rw [lookupName_cons_self])
    (by simpa using hm) _]
  rw [g_denote_icmp_eq_imm calls _ s "%39" "%38" (by rw [lookupName_cons_self]) _]
  rw [denoteCode_nil]

private theorem g_gate29_term : gBlock29.term = .condbr (.reg "%31") "32" "41" := by decide

private theorem g_gate32_term : gBlock32.term = .condbr (.reg "%35") "36" "41" := by decide

private theorem g_gate36_term : gBlock36.term = .condbr (.reg "%39") "40" "41" := by decide

private theorem g_gate29_step_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (mem : Mem) (next : Nat) (pc : String) (pre : Option String)
    (p : Nat) (b : BitVec 8)
    (hpc : pc = "29") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes mem p 1 = some (natToBytes b.toNat 1))
    (hz : evalICmp .eq b (BitVec.ofInt 8 (-17)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, mem, next, pc, pre⟩
        (("%31", .int 1 0) :: ("%30", .int 8 b) :: env) "41" "29" := by
  have hbody := g_gate29_denote (stageCalls fr.base fr.arena.win) env
    ⟨env, mem, next, pc, pre⟩ p b h0 hm
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock29
        rw [hpc]
        exact gFind29) hbody]
  rw [g_gate29_term]
  have hval : evalOperand (stateAt (("%31", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-17)))) ::
      ("%30", .int 8 b) :: env) ⟨env, mem, next, pc, pre⟩) (.reg "%31")
      = some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]

private theorem g_gate29_step_one {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (mem : Mem) (next : Nat) (pc : String) (pre : Option String)
    (p : Nat) (b : BitVec 8)
    (hpc : pc = "29") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes mem p 1 = some (natToBytes b.toNat 1))
    (ho : evalICmp .eq b (BitVec.ofInt 8 (-17)) = 1) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, mem, next, pc, pre⟩
        (("%31", .int 1 1) :: ("%30", .int 8 b) :: env) "32" "29" := by
  have hbody := g_gate29_denote (stageCalls fr.base fr.arena.win) env
    ⟨env, mem, next, pc, pre⟩ p b h0 hm
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock29
        rw [hpc]
        exact gFind29) hbody]
  rw [g_gate29_term]
  have hval : evalOperand (stateAt (("%31", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-17)))) ::
      ("%30", .int 8 b) :: env) ⟨env, mem, next, pc, pre⟩) (.reg "%31")
      = some (.int 1 1) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, ho])
  rw [execTerm_condbr_true hval rfl]
  simp only [gJump, stateAt, hpc, ho]

private theorem g_gate32_step_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (s : State) (env : Env) (p : Nat) (b : BitVec 8)
    (hpc : s.pc = "32") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem (p + 1) 1 = some (natToBytes b.toNat 1))
    (hz : evalICmp .eq b (BitVec.ofInt 8 (-69)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction (stateAt env s) =
      gJump s (("%35", .int 1 0) :: ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env)
        "41" "32" := by
  have hbody := g_gate32_denote (stageCalls fr.base fr.arena.win) env s p b h0 hm
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind32) hbody]
  rw [g_gate32_term]
  have hval : evalOperand (stateAt (("%35", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-69)))) ::
      ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env) s) (.reg "%35")
      = some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]

private theorem g_gate32_step_one {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (s : State) (env : Env) (p : Nat) (b : BitVec 8)
    (hpc : s.pc = "32") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem (p + 1) 1 = some (natToBytes b.toNat 1))
    (ho : evalICmp .eq b (BitVec.ofInt 8 (-69)) = 1) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction (stateAt env s) =
      gJump s (("%35", .int 1 1) :: ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env)
        "36" "32" := by
  have hbody := g_gate32_denote (stageCalls fr.base fr.arena.win) env s p b h0 hm
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind32) hbody]
  rw [g_gate32_term]
  have hval : evalOperand (stateAt (("%35", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-69)))) ::
      ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env) s) (.reg "%35")
      = some (.int 1 1) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, ho])
  rw [execTerm_condbr_true hval rfl]
  simp only [gJump, stateAt, hpc, ho]

private theorem g_gate32_step_zero_components {l : Limits} (bs : List UInt8)
    (fr : StageFrame l bs) (env : Env) (mem : Mem) (next : Nat) (pc : String)
    (pre : Option String) (p : Nat) (b : BitVec 8)
    (hpc : pc = "32") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes mem (p + 1) 1 = some (natToBytes b.toNat 1))
    (hz : evalICmp .eq b (BitVec.ofInt 8 (-69)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, mem, next, pc, pre⟩
        (("%35", .int 1 0) :: ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env)
        "41" "32" := by
  have hbody := g_gate32_denote (stageCalls fr.base fr.arena.win) env
    ⟨env, mem, next, pc, pre⟩ p b h0 hm
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock32
        rw [hpc]
        exact gFind32) hbody]
  rw [g_gate32_term]
  have hval : evalOperand (stateAt (("%35", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-69)))) ::
      ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env) ⟨env, mem, next, pc, pre⟩)
      (.reg "%35") = some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]

private theorem g_gate32_step_one_components {l : Limits} (bs : List UInt8)
    (fr : StageFrame l bs) (env : Env) (mem : Mem) (next : Nat) (pc : String)
    (pre : Option String) (p : Nat) (b : BitVec 8)
    (hpc : pc = "32") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes mem (p + 1) 1 = some (natToBytes b.toNat 1))
    (ho : evalICmp .eq b (BitVec.ofInt 8 (-69)) = 1) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, mem, next, pc, pre⟩
        (("%35", .int 1 1) :: ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env)
        "36" "32" := by
  have hbody := g_gate32_denote (stageCalls fr.base fr.arena.win) env
    ⟨env, mem, next, pc, pre⟩ p b h0 hm
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock32
        rw [hpc]
        exact gFind32) hbody]
  rw [g_gate32_term]
  have hval : evalOperand (stateAt (("%35", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-69)))) ::
      ("%34", .int 8 b) :: ("%33", .ptr (p + 1)) :: env) ⟨env, mem, next, pc, pre⟩)
      (.reg "%35") = some (.int 1 1) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, ho])
  rw [execTerm_condbr_true hval rfl]
  simp only [gJump, stateAt, hpc, ho]

private theorem g_gate36_step_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (s : State) (env : Env) (p : Nat) (b : BitVec 8)
    (hpc : s.pc = "36") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes s.mem (p + 2) 1 = some (natToBytes b.toNat 1))
    (hz : evalICmp .eq b (BitVec.ofInt 8 (-65)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction (stateAt env s) =
      gJump s (("%39", .int 1 0) :: ("%38", .int 8 b) :: ("%37", .ptr (p + 2)) :: env)
        "41" "36" := by
  have hbody := g_gate36_denote (stageCalls fr.base fr.arena.win) env s p b h0 hm
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind36) hbody]
  rw [g_gate36_term]
  have hval : evalOperand (stateAt (("%39", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-65)))) ::
      ("%38", .int 8 b) :: ("%37", .ptr (p + 2)) :: env) s) (.reg "%39")
      = some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]

private theorem g_gate36_step_zero_components {l : Limits} (bs : List UInt8)
    (fr : StageFrame l bs) (env : Env) (mem : Mem) (next : Nat) (pc : String)
    (pre : Option String) (p : Nat) (b : BitVec 8)
    (hpc : pc = "36") (h0 : lookupName env "%0" = some (.ptr p))
    (hm : readBytes mem (p + 2) 1 = some (natToBytes b.toNat 1))
    (hz : evalICmp .eq b (BitVec.ofInt 8 (-65)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, mem, next, pc, pre⟩
        (("%39", .int 1 0) :: ("%38", .int 8 b) :: ("%37", .ptr (p + 2)) :: env)
        "41" "36" := by
  have hbody := g_gate36_denote (stageCalls fr.base fr.arena.win) env
    ⟨env, mem, next, pc, pre⟩ p b h0 hm
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock36
        rw [hpc]
        exact gFind36) hbody]
  rw [g_gate36_term]
  have hval : evalOperand (stateAt (("%39", .int 1 (evalICmp .eq b (BitVec.ofInt 8 (-65)))) ::
      ("%38", .int 8 b) :: ("%37", .ptr (p + 2)) :: env) ⟨env, mem, next, pc, pre⟩)
      (.reg "%39") = some (.int 1 0) :=
    evalOperand_reg_of _ _ _ _ (by rw [lookupName_cons_self, hz])
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, hz]


/-! ### The gate's call reductions

Each call shape the gate's blocks use, at `stageCalls`: the callee's own branch of
the if-chain, evaluated on its literal spelling and argument list. -/

private theorem g_call_lifetime_start (base win : Nat) (args : List Value)
    (mem : Mem) (next : Nat) :
    stageCalls base win "llvm.lifetime.start.p0" args mem next =
      some { ret := voidRet, mem := mem, next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]

private theorem g_call_lifetime_end (base win : Nat) (args : List Value)
    (mem : Mem) (next : Nat) :
    stageCalls base win "llvm.lifetime.end.p0" args mem next =
      some { ret := voidRet, mem := mem, next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]

private theorem g_call_memset (base win : Nat) (a : Nat) (v : BitVec 8) (n : BitVec 64)
    (flag : BitVec 1) (mem : Mem) (next : Nat) :
    stageCalls base win "llvm.memset.p0.i64" [.ptr a, .int 8 v, .int 64 n, .int 1 flag]
        mem next =
      some { ret := voidRet,
             mem := writeBytes mem a (List.replicate n.toNat (UInt8.ofNat v.toNat)),
             next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]

private theorem g_call_memcpy (base win : Nat) (d src : Nat) (n : BitVec 64)
    (flag : BitVec 1) (mem : Mem) (next : Nat) :
    stageCalls base win "llvm.memcpy.p0.p0.i64" [.ptr d, .ptr src, .int 64 n, .int 1 flag]
        mem next =
      some { ret := voidRet,
             mem := (match readBytes mem src n.toNat with
                     | some bytes => writeBytes mem d bytes
                     | none => mem),
             next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]
  rfl

private theorem g_call_malloc (base win : Nat) (n : BitVec 64) (mem : Mem) (next : Nat) :
    stageCalls base win "malloc" [.int 64 n] mem next =
      some { ret := .ptr base, mem := mem, next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]

private theorem g_call_umax (base win : Nat) (a b : BitVec 64) (mem : Mem) (next : Nat) :
    stageCalls base win "llvm.umax.i64" [.int 64 a, .int 64 b] mem next =
      some { ret := .int 64 (if a.toNat ≤ b.toNat then b else a), mem := mem, next := next } := by
  simp [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]


local macro "g_lk" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   first | rw [lookupName_cons_self] | assumption | rfl))

/-! ### `denoteCode` steps for the gate's call shapes -/

private theorem g_denote_lifetime_start {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (q : Nat) (w : Int) (ptr : String) (is : List Instr)
    (hd : lookupName env ptr = some (.ptr q)) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.callVoid "llvm.lifetime.start.p0"
        [(.int 64, .imm (.int 64 (BitVec.ofInt 64 w))), (.ptr, .reg ptr)] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is (stateAt env s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand,
    Const.toValue, stateAt, hd, g_call_lifetime_start]

private theorem g_denote_lifetime_end {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (q : Nat) (w : Int) (ptr : String) (is : List Instr)
    (hd : lookupName env ptr = some (.ptr q)) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.callVoid "llvm.lifetime.end.p0"
        [(.int 64, .imm (.int 64 (BitVec.ofInt 64 w))), (.ptr, .reg ptr)] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is (stateAt env s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand,
    Const.toValue, stateAt, hd, g_call_lifetime_end]

private theorem g_denote_memset {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (a : Nat) (n : BitVec 64) (v : BitVec 8) (flag : BitVec 1)
    (ptr : String) (is : List Instr)
    (hd : lookupName env ptr = some (.ptr a)) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.callVoid "llvm.memset.p0.i64"
        [(.ptr, .reg ptr), (.int 8, .imm (.int 8 v)), (.int 64, .imm (.int 64 n)),
         (.int 1, .imm (.int 1 flag))] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt env { s with mem := writeBytes s.mem a (List.replicate n.toNat (UInt8.ofNat v.toNat)) }) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand, Const.toValue, stateAt, hd, g_call_memset]

private theorem g_denote_memcpy_of {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (a src n : Nat) (flag : BitVec 1) (bytes : List UInt8)
    (dptr sptr nsz : String) (is : List Instr)
    (hd : lookupName env dptr = some (.ptr a))
    (hs : lookupName env sptr = some (.ptr src))
    (hn : lookupName env nsz = some (.int 64 (BitVec.ofNat 64 n)))
    (hnb : n < 2 ^ 64)
    (hread : readBytes s.mem src n = some bytes) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.callVoid "llvm.memcpy.p0.p0.i64"
        [(.ptr, .reg dptr), (.ptr, .reg sptr), (.int 64, .reg nsz),
         (.int 1, .imm (.int 1 flag))] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt env { s with mem := writeBytes s.mem a bytes }) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand, Const.toValue, stateAt, hd, hs, hn,
    g_call_memcpy]
  rw [show (BitVec.ofNat 64 n).toNat = n from Nat.mod_eq_of_lt hnb, hread]

private theorem g_denote_malloc {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (d : String) (ty : Ty) (n : BitVec 64) (is : List Instr) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.call d ty "malloc" [(.int 64, .imm (.int 64 n))] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt ((d, .ptr fr.base) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand,
    Const.toValue, stateAt, g_call_malloc]

private theorem g_denote_umax {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (d : String) (ty : Ty) (a : BitVec 64) (b : BitVec 64)
    (pa : String) (is : List Instr)
    (ha : lookupName env pa = some (.int 64 a)) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.call d ty "llvm.umax.i64"
        [(.int 64, .reg pa), (.int 64, .imm (.int 64 b))] :: is)
      (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt ((d, .int 64 (if a.toNat ≤ b.toNat then b else a)) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  simp only [evalInstr, evalOperands, evalOperand,
    Const.toValue, stateAt, ha, g_call_umax]


/-! ### The entry block

Nine allocas, four lifetime markers, the escape-count store, five `%out`-relative
`gep`s, the two length tests and their disjunction, and the header `memset`. -/

private def gAllocaCells {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    List (String × Value) :=
  [("%17", .ptr (nx + 8 + 72 + 24 + 16 + 24 + 48 + 16 + 8)),
   ("%16", .ptr (nx + 8 + 72 + 24 + 16 + 24 + 48 + 16)),
   ("%15", .ptr (nx + 8 + 72 + 24 + 16 + 24 + 48)),
   ("%14", .ptr (nx + 8 + 72 + 24 + 16 + 24)),
   ("%13", .ptr (nx + 8 + 72 + 24 + 16)),
   ("%12", .ptr (nx + 8 + 72 + 24)),
   ("%11", .ptr (nx + 8 + 72)),
   ("%10", .ptr (nx + 8)),
   ("%9", .ptr nx)]

private def gGepCells {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : List (String × Value) :=
  [("%22", .ptr (fr.out + (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat)),
   ("%21", .ptr (fr.out + (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat)),
   ("%20", .ptr (fr.out + (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat)),
   ("%19", .ptr (fr.out + (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat)),
   ("%18", .ptr (fr.out + (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat))]

private def gOrCells (l : Limits) (bs : List UInt8) : List (String × Value) :=
  [("%25", .int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823) |||
            evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput))),
   ("%24", .int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823))),
   ("%23", .int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput)))]

private def gTestCells {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (String × Value) :=
  gOrCells l bs ++ gGepCells fr

private def gEntryCells {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    List (String × Value) :=
  gTestCells bs fr ++ gAllocaCells bs fr nx

private def gEntryA : List Instr :=
  [.alloca "%9" (.int 64) 8, .alloca "%10" (.struct "TapeWriter" 72) 8,
   .alloca "%11" (.struct "loads_limits" 24) 8, .alloca "%12" (.struct "loads_error" 16) 8,
   .alloca "%13" (.struct "s1_carry" 24) 8, .alloca "%14" (.struct "s1_masks" 48) 8,
   .alloca "%15" (.array 2 (.int 64)) 16, .alloca "%16" (.int 64) 8,
   .alloca "%17" (.struct "loads_sink" 80) 8]

private def gEntryB : List Instr :=
  [.callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 8), (.ptr, .reg "%9")],
   .store (.int 64) (lit 64 0) (.reg "%9"),
   .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 72), (.ptr, .reg "%10")],
   .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%11")],
   .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%12")]]

private def gEntryC : List Instr :=
  [.gep "%18" (.int 8) (.reg "%7") (lit 64 8),
   .gep "%19" (.int 8) (.reg "%7") (lit 64 16),
   .gep "%20" (.int 8) (.reg "%7") (lit 64 24),
   .gep "%21" (.int 8) (.reg "%7") (lit 64 32),
   .gep "%22" (.int 8) (.reg "%7") (lit 64 40)]

private def gEntryD : List Instr :=
  [.icmp "%23" .ugt 64 (.reg "%1") (.reg "%2"),
   .icmp "%24" .ugt 64 (.reg "%1") (lit 64 1073741823),
   .binop "%25" .or 1 (.reg "%24") (.reg "%23")]

private def gEntryE : List Instr :=
  [.callVoid "llvm.memset.p0.i64"
     [(.ptr, .reg "%7"), (.int 8, lit 8 0), (.int 64, lit 64 48), (.int 1, lit 1 0)]]

private theorem gEntry_split :
    gBlockEntry.instrs = gEntryA ++ (gEntryB ++ (gEntryC ++ (gEntryD ++ gEntryE))) := by
  decide

private theorem g_entryA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryA (stateAt env s) =
      some (stateAt (gAllocaCells bs fr s.next ++ env) { s with next := s.next + 8 + 72 + 24 + 16 + 24 + 48 + 16 + 8 + 80 }) := by
  simp only [gEntryA, JsonPipelineIR.lit]
  rw [g_denote_alloca, g_denote_alloca, g_denote_alloca, g_denote_alloca, g_denote_alloca,
    g_denote_alloca, g_denote_alloca, g_denote_alloca, g_denote_alloca]
  all_goals (first | rfl | decide)

private theorem g_entryB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (q9 q10 q11 q12 : Nat)
    (hd9 : lookupName env "%9" = some (.ptr q9))
    (hd10 : lookupName env "%10" = some (.ptr q10))
    (hd11 : lookupName env "%11" = some (.ptr q11))
    (hd12 : lookupName env "%12" = some (.ptr q12)) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryB (stateAt env s) =
      some (stateAt env { s with mem := writeBytes s.mem q9 (natToBytes 0 8) }) := by
  simp only [gEntryB, JsonPipelineIR.lit]
  rw [g_denote_lifetime_start (q := q9) (hd := hd9)]
  rw [g_denote_store_imm64 (a := q9) (hp := hd9)]
  rw [g_denote_lifetime_start (q := q10) (hd := hd10)]
  rw [g_denote_lifetime_start (q := q11) (hd := hd11)]
  rw [g_denote_lifetime_start (q := q12) (hd := hd12)]
  all_goals (first | rfl | decide)

private theorem g_entryC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (h7 : lookupName env "%7" = some (.ptr fr.out)) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryC (stateAt env s) =
      some (stateAt (gGepCells fr ++ env) s) := by
  simp only [gEntryC, gGepCells, JsonPipelineIR.lit]
  rw [g_denote_gep8_imm, g_denote_gep8_imm, g_denote_gep8_imm, g_denote_gep8_imm,
    g_denote_gep8_imm]
  all_goals (first | g_lk | decide | skip)

private theorem g_entryD {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State)
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput))) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryD (stateAt env s) =
      some (stateAt (gOrCells l bs ++ env) s) := by
  simp only [gEntryD, JsonPipelineIR.lit]
  rw [g_denote_icmp_ugt_reg (ha := h1) (hb := h2)]
  rw [g_denote_icmp_ugt_imm (ha := (by
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h1))]
  rw [g_denote_or_reg
    (ha := (by rw [lookupName_cons_self]))
    (hb := (by rw [lookupName_cons_ne _ _ (by decide)]; rw [lookupName_cons_self]))]
  rfl

private theorem g_entryE {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (h7 : lookupName env "%7" = some (.ptr fr.out)) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryE (stateAt env s) =
      some (stateAt env { s with mem := writeBytes s.mem fr.out (List.replicate 48 0) }) := by
  simp only [gEntryE, JsonPipelineIR.lit]
  rw [g_denote_memset (a := fr.out) (v := BitVec.ofInt 8 0) (n := BitVec.ofInt 64 48) (flag := BitVec.ofInt 1 0)
    (hd := h7)]
  all_goals (first | rfl | decide | skip)

private theorem g_gateEntry_term :
    gBlockEntry.term = .condbr (.reg "%25") "26" "27" := by decide

private def gCells73A {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (masks : Nat) :
    List (String × Value) :=
  [("%78", .ptr (masks + (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat)),
   ("%77", .ptr (masks + (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat)),
   ("%76", .ptr (masks + (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat)),
   ("%75", .ptr (masks + (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat)),
   ("%74", .ptr (masks + (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat))]

private def gCells73B (n43 : BitVec 64) : List (String × Value) :=
  [("%79", .int 64 (if n43.toNat ≤ (BitVec.ofInt 64 1).toNat then (BitVec.ofInt 64 1) else n43))]

private def gCells73 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (masks : Nat)
    (n43 : BitVec 64) : List (String × Value) :=
  gCells73B n43 ++ gCells73A bs fr masks

private def g73A : List Instr :=
  [.gep "%74" (.int 8) (.reg "%14") (lit 64 8),
   .gep "%75" (.int 8) (.reg "%14") (lit 64 16),
   .gep "%76" (.int 8) (.reg "%14") (lit 64 24),
   .gep "%77" (.int 8) (.reg "%14") (lit 64 32),
   .gep "%78" (.int 8) (.reg "%14") (lit 64 40)]

private def g73B : List Instr :=
  [.call "%79" (.int 64) "llvm.umax.i64" [(.int 64, .reg "%43"), (.int 64, lit 64 1)]]

private theorem g73_split : gBlock73.instrs = g73A ++ g73B := by decide

private theorem g_gate73A {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (masks : Nat)
    (h14 : lookupName env "%14" = some (.ptr masks)) :
    denoteCode (stageCalls fr.base fr.arena.win) g73A (stateAt env s) =
      some (stateAt (gCells73A bs fr masks ++ env) s) := by
  simp only [g73A, JsonPipelineIR.lit]
  rw [g_denote_gep8_imm, g_denote_gep8_imm, g_denote_gep8_imm, g_denote_gep8_imm,
    g_denote_gep8_imm]
  all_goals (first | g_lk | decide | skip)

private theorem g_gate73B {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (n43 : BitVec 64)
    (h43 : lookupName env "%43" = some (.int 64 n43)) :
    denoteCode (stageCalls fr.base fr.arena.win) g73B (stateAt env s) =
      some (stateAt (gCells73B n43 ++ env) s) := by
  simp only [g73B, JsonPipelineIR.lit]
  rw [g_denote_umax (ha := h43)]
  rfl

private theorem g_gate73_denote {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (masks : Nat) (n43 : BitVec 64)
    (h14 : lookupName env "%14" = some (.ptr masks))
    (h43 : lookupName env "%43" = some (.int 64 n43)) :
    denoteCode (stageCalls fr.base fr.arena.win) gBlock73.instrs (stateAt env s) =
      some (stateAt (gCells73 bs fr masks n43 ++ env) s) := by
  rw [g73_split]
  simp only [List.append_assoc, gCells73]
  rw [JsonB8Steps.denoteCode_append_apply (g_gate73A bs fr env s masks h14)]
  rw [g_gate73B bs fr _ _ _]
  all_goals (first | rfl | g_lk)

private theorem g_gate73_term : gBlock73.term = .br "80" := by decide

private theorem g_gate73_step {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (masks : Nat) (n43 : BitVec 64)
    (hpc : s.pc = "73")
    (h14 : lookupName env "%14" = some (.ptr masks))
    (h43 : lookupName env "%43" = some (.int 64 n43)) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction (stateAt env s) =
      gJump s (gCells73 bs fr masks n43 ++ env) "80" "73" := by
  have hbody := g_gate73_denote bs fr env s masks n43 h14 h43
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind73) hbody]
  rw [g_gate73_term]
  rw [JsonS1BlocksRefine.execTerm_br]
  simp only [gJump, stateAt, hpc]

private def gEntryEnv {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  (EntryState tapeStagingFunction fr.args [] 0).env

private theorem gEntryEnv_eq {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (next : Nat) :
    (EntryState tapeStagingFunction fr.args mem next).env = gEntryEnv bs fr := rfl

private def gEntryOut {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  { env := gEntryCells bs fr fr.alloc ++ gEntryEnv bs fr,
    mem := gEntryMem fr mem, next := fr.alloc + 296, pc := "entry", pre := none }

private theorem g_lk_alloca9 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    lookupName (gAllocaCells bs fr nx ++ gEntryEnv bs fr) "%9" = some (.ptr nx) := by
  simp only [gAllocaCells, List.cons_append, List.nil_append]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem g_lk_alloca10 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    lookupName (gAllocaCells bs fr nx ++ gEntryEnv bs fr) "%10"
      = some (.ptr (nx + 8)) := by
  simp only [gAllocaCells, List.cons_append, List.nil_append]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem g_lk_alloca11 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    lookupName (gAllocaCells bs fr nx ++ gEntryEnv bs fr) "%11"
      = some (.ptr (nx + 8 + 72)) := by
  simp only [gAllocaCells, List.cons_append, List.nil_append]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem g_lk_alloca12 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (nx : Nat) :
    lookupName (gAllocaCells bs fr nx ++ gEntryEnv bs fr) "%12"
      = some (.ptr (nx + 8 + 72 + 24)) := by
  simp only [gAllocaCells, List.cons_append, List.nil_append]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem g_env_lk0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%0" = some (.ptr fr.data) := by
  obtain ⟨h, -, -, -, -, -, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk1 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
  obtain ⟨-, h, -, -, -, -, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk2 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput)) := by
  obtain ⟨-, -, h, -, -, -, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk3 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%3" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)) := by
  obtain ⟨-, -, -, h, -, -, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk4 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%4" = some (.int 64 (BitVec.ofNat 64 l.maxTokens)) := by
  obtain ⟨-, -, -, -, h, -, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk5 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%5" = some (.ptr fr.recv) := by
  obtain ⟨-, -, -, -, -, h, -, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk6 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%6" = some (.int 64 (BitVec.ofNat 64 fr.cap)) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := g_entryEnv bs fr []
  exact h

private theorem g_env_lk7 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    lookupName (gEntryEnv bs fr) "%7" = some (.ptr fr.out) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := g_entryEnv bs fr []
  exact h

local macro "g_lk_entry" : tactic => `(tactic|
  (simp only [gAllocaCells, gOrCells, gGepCells, gTestCells, gEntryCells,
      List.cons_append, List.nil_append]
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   (first
    | rw [lookupName_cons_self]
    | exact g_env_lk0 _ _
    | exact g_env_lk1 _ _
    | exact g_env_lk2 _ _
    | exact g_env_lk3 _ _
    | exact g_env_lk4 _ _
    | exact g_env_lk5 _ _
    | exact g_env_lk6 _ _
    | exact g_env_lk7 _ _
    | assumption | rfl)))

private def gJ (s : State) (env : Env) (pc pre : String) : State :=
  { s with env := env, pc := pc, pre := some pre }

private theorem gJump_eq (s : State) (env : Env) (pc pre : String) :
    gJump s env pc pre = .jump (gJ s env pc pre) := rfl

private theorem g_entry_bit_zero {l : Limits} (bs : List UInt8)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) :
    (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823) |||
      evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput)) = 0 := by
  have hn64 : bs.length < 2 ^ 64 := by
    have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [h30] at hn
    rw [h64]
    omega
  have h1 : (BitVec.ofNat 64 bs.length).toNat
      ≤ (BitVec.ofInt 64 1073741823).toNat := by
    rw [show (BitVec.ofNat 64 bs.length).toNat = bs.length from Nat.mod_eq_of_lt hn64,
      show (BitVec.ofInt 64 1073741823).toNat = 1073741823 from by decide]
    omega
  have h2 : (BitVec.ofNat 64 bs.length).toNat ≤ (BitVec.ofNat 64 l.maxInput).toNat := by
    rw [show (BitVec.ofNat 64 bs.length).toNat = bs.length from Nat.mod_eq_of_lt hn64,
      show (BitVec.ofNat 64 l.maxInput).toNat = l.maxInput from Nat.mod_eq_of_lt hmaxlt]
    exact hmax
  rw [g_ugt_zero h1, g_ugt_zero h2]
  decide

private theorem g_entryCells_flat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (nx : Nat) (env : Env) :
    gOrCells l bs ++ (gGepCells fr ++ (gAllocaCells bs fr nx ++ env))
      = gEntryCells bs fr nx ++ env := by
  simp only [gEntryCells, gTestCells, List.append_assoc]

private def gEntrySA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  { (EntryState tapeStagingFunction fr.args mem fr.alloc) with
    next := fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 + 16 + 8 + 80 }

private def gEntryEnvB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  gAllocaCells bs fr fr.alloc ++ gEntryEnv bs fr

private def gEntryEnvC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  gGepCells fr ++ gEntryEnvB bs fr

private def gEntryEnvD {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  gOrCells l bs ++ gEntryEnvC bs fr

private def gEntrySB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  { gEntrySA bs fr mem with mem := writeBytes mem fr.alloc (natToBytes 0 8) }

private def gEntrySE {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  { gEntrySB bs fr mem with
    mem := writeBytes (gEntrySB bs fr mem).mem fr.out (List.replicate 48 0) }

private theorem gEntrySE_eq {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    stateAt (gEntryEnvD bs fr) (gEntrySE bs fr mem) = gEntryOut bs fr mem := by
  simp only [gEntrySE, gEntrySB, gEntrySA, gEntryOut, gEntryMem, gEntryEnvD, gEntryEnvC,
    gEntryEnvB, EntryState, stateAt, g_entryCells_flat]
  rfl

private theorem g_entryA0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryA
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
    some (stateAt (gEntryEnvB bs fr) (gEntrySA bs fr mem)) := by
  simpa only [gEntrySA, gEntryEnvB, gEntryEnv, EntryState, stateAt] using
    g_entryA (l := l) bs fr (gEntryEnv bs fr)
      (EntryState tapeStagingFunction fr.args mem fr.alloc)

private theorem g_entryB0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryB
      (stateAt (gEntryEnvB bs fr) (gEntrySA bs fr mem)) =
    some (stateAt (gEntryEnvB bs fr) (gEntrySB bs fr mem)) := by
  simpa only [gEntrySB, gEntryEnvB, gEntrySA, EntryState, stateAt] using
    g_entryB bs fr (gEntryEnvB bs fr) (gEntrySA bs fr mem)
      fr.alloc (fr.alloc + 8) (fr.alloc + 8 + 72) (fr.alloc + 8 + 72 + 24)
      (g_lk_alloca9 bs fr fr.alloc) (g_lk_alloca10 bs fr fr.alloc)
      (g_lk_alloca11 bs fr fr.alloc) (g_lk_alloca12 bs fr fr.alloc)

private theorem g_entryC0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryC
      (stateAt (gEntryEnvB bs fr) (gEntrySB bs fr mem)) =
    some (stateAt (gEntryEnvC bs fr) (gEntrySB bs fr mem)) := by
  have h7 : lookupName (gEntryEnvB bs fr) "%7" = some (.ptr fr.out) := by
    simp only [gEntryEnvB]
    g_lk_entry
  simpa only [gEntryEnvC, gEntryEnvB, gEntrySB, gEntrySA, EntryState, stateAt] using
    g_entryC bs fr (gEntryEnvB bs fr) (gEntrySB bs fr mem) h7

private theorem g_entryD0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryD
      (stateAt (gEntryEnvC bs fr) (gEntrySB bs fr mem)) =
    some (stateAt (gEntryEnvD bs fr) (gEntrySB bs fr mem)) := by
  have h1 : lookupName (gEntryEnvC bs fr) "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [gEntryEnvC]
    g_lk_entry
  have h2 : lookupName (gEntryEnvC bs fr) "%2" =
      some (.int 64 (BitVec.ofNat 64 l.maxInput)) := by
    simp only [gEntryEnvC]
    g_lk_entry
  simpa only [gEntryEnvD, gEntryEnvC, gEntrySB, gEntrySA, EntryState, stateAt] using
    g_entryD bs fr (gEntryEnvC bs fr) (gEntrySB bs fr mem) h1 h2

private theorem g_entryE0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gEntryE
      (stateAt (gEntryEnvD bs fr) (gEntrySB bs fr mem)) =
    some (gEntryOut bs fr mem) := by
  have h7 : lookupName (gEntryEnvD bs fr) "%7" = some (.ptr fr.out) := by
    simp only [gEntryEnvD]
    g_lk_entry
  have h := g_entryE bs fr (gEntryEnvD bs fr) (gEntrySB bs fr mem) h7
  have h' : denoteCode (stageCalls fr.base fr.arena.win) gEntryE
      (stateAt (gEntryEnvD bs fr) (gEntrySB bs fr mem)) =
      some (stateAt (gEntryEnvD bs fr) (gEntrySE bs fr mem)) := h
  rw [gEntrySE_eq] at h'
  exact h'

private theorem g_gateEntry_denote {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) :
    denoteCode (stageCalls fr.base fr.arena.win) gBlockEntry.instrs
      (EntryState tapeStagingFunction fr.args mem fr.alloc) = some (gEntryOut bs fr mem) := by
  rw [gEntry_split]
  rw [JsonB8Steps.denoteCode_append_apply (hb := by decide) (g_entryA0 bs fr mem)]
  rw [JsonB8Steps.denoteCode_append_apply (hb := by decide) (g_entryB0 bs fr mem)]
  rw [JsonB8Steps.denoteCode_append_apply (hb := by decide) (g_entryC0 bs fr mem)]
  rw [JsonB8Steps.denoteCode_append_apply (hb := by decide) (g_entryD0 bs fr mem)]
  exact g_entryE0 bs fr mem

private theorem gFindEntry_at {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    tapeStagingFunction.findBlock (EntryState tapeStagingFunction fr.args mem fr.alloc).pc
      = some gBlockEntry := by
  show tapeStagingFunction.findBlock "entry" = some gBlockEntry
  exact gFindEntry

private theorem g_gateEntry_step {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      gJump ⟨gEntryCells bs fr fr.alloc ++ gEntryEnv bs fr, gEntryMem fr mem,
          fr.alloc + 296, "entry", none⟩ (gEntryCells bs fr fr.alloc ++ gEntryEnv bs fr)
        "27" "entry" := by
  have hden := g_gateEntry_denote bs fr mem
  rw [step_at (s := EntryState tapeStagingFunction fr.args mem fr.alloc) (gFindEntry_at bs fr mem) hden]
  rw [g_gateEntry_term]
  have h25 : lookupName (gEntryOut bs fr mem).env "%25" =
      some (.int 1 (evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 1073741823) |||
        evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 l.maxInput))) := by
    show lookupName (gEntryCells bs fr fr.alloc ++ gEntryEnv bs fr) "%25" = _
    g_lk_entry
  have hbit : evalOperand (gEntryOut bs fr mem) (.reg "%25") = some (.int 1 0) := by
    rw [← stateAt_self (s := gEntryOut bs fr mem)]
    rw [BlockEval.evalOperand_reg_of _ _ "%25" _ h25, g_entry_bit_zero bs hmax hn hmaxlt]
  rw [execTerm_condbr_false hbit rfl]
  rw [gJump_eq]
  rfl



/-! ### Block 41: the arena size and the `malloc` -/

private def g42 (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 bs.length + BitVec.ofInt 64 63

private def g43 (bs : List UInt8) : BitVec 64 :=
  g42 bs >>> (BitVec.ofInt 64 6).toNat

private def g44 (bs : List UInt8) : BitVec 64 :=
  g42 bs &&& BitVec.ofInt 64 2147483584

private def g45 (bs : List UInt8) : BitVec 64 :=
  g44 bs ||| BitVec.ofInt 64 8

private def g46 (bs : List UInt8) : BitVec 64 :=
  g44 bs + BitVec.ofInt 64 72

private def g47 (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 bs.length + BitVec.ofInt 64 64

private def g48 (bs : List UInt8) : BitVec 64 := g45 bs + g46 bs

private def g49 (bs : List UInt8) : BitVec 64 :=
  g48 bs <<< (BitVec.ofInt 64 2).toNat

private def g50 (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 bs.length + BitVec.ofInt 64 163

private def g51 (bs : List UInt8) : BitVec 64 := g50 bs + g47 bs

private def g52 (bs : List UInt8) : BitVec 64 := g51 bs + g49 bs

private def g54 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 1 :=
  BitVec.ofBool (fr.base = 0)

private def gCells41 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (String × Value) :=
  [("%54", .int 1 (g54 bs fr)), ("%53", .ptr fr.base), ("%52", .int 64 (g52 bs)),
   ("%51", .int 64 (g51 bs)), ("%50", .int 64 (g50 bs)), ("%49", .int 64 (g49 bs)),
   ("%48", .int 64 (g48 bs)), ("%47", .int 64 (g47 bs)), ("%46", .int 64 (g46 bs)),
   ("%45", .int 64 (g45 bs)), ("%44", .int 64 (g44 bs)), ("%43", .int 64 (g43 bs)),
   ("%42", .int 64 (g42 bs))]

local macro "g_lk41" : tactic => `(tactic|
  ((first
    | simp only [gAllocaCells, gOrCells, gGepCells, gTestCells, gEntryCells, gCells41,
        List.cons_append, List.nil_append]
    | skip)
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   (first
    | rw [lookupName_cons_self]
    | exact g_env_lk0 _ _
    | exact g_env_lk1 _ _
    | exact g_env_lk2 _ _
    | exact g_env_lk3 _ _
    | exact g_env_lk4 _ _
    | exact g_env_lk5 _ _
    | exact g_env_lk6 _ _
    | exact g_env_lk7 _ _
    | assumption | rfl)))

private theorem g_pow30 : (2 : Nat) ^ 30 = 1073741824 := by decide

private theorem g_pow31 : (2 : Nat) ^ 31 = 2147483648 := by decide

private theorem g_pow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide

private theorem g_lt64 {n : Nat} (hn : n ≤ 2 ^ 30 - 1) : n < 2 ^ 64 := by
  rw [g_pow30] at hn
  rw [g_pow64]
  omega

private theorem g_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem g_nat_mod64 {n : Nat} (h : n < 2 ^ 64) : n % 2 ^ 64 = n := by
  rw [g_pow64]
  exact Nat.mod_eq_of_lt h

private theorem g_blocks_lt64 {n : Nat} (hn : n ≤ 2 ^ 30 - 1) :
    512 * blocksOf n + 320 < 2 ^ 64 := by
  have hlt := blocksOf_lt n
  rw [g_pow64]
  rw [g_pow30] at hn
  omega

private theorem g_mul64_or_eight (b : Nat) : 64 * b + 8 = 64 * b ||| 8 := by
  rw [Nat.mul_comm 64 b, show (64 : Nat) = 2 ^ 6 from by decide, ← Nat.shiftLeft_eq b 6]
  exact Nat.shiftLeft_add_eq_or_of_lt (by decide : 8 < 2 ^ 6) b

private theorem g42_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g42 bs).toNat = bs.length + 63 := by
  unfold g42
  rw [BitVec.toNat_add,
    g_ofNat_toNat (by have := g_lt64 hn; rw [g_pow64]; omega),
    show (BitVec.ofInt 64 63).toNat = 63 from by decide,
    Nat.mod_eq_of_lt (by have := g_lt64 hn; rw [g_pow64]; omega)]

private theorem g43_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g43 bs).toNat = blocksOf bs.length := by
  unfold g43
  rw [BitVec.toNat_ushiftRight,
    show (BitVec.ofInt 64 6).toNat = 6 from by decide,
    g42_toNat hn, Nat.shiftRight_eq_div_pow]
  show (bs.length + 63) / 2 ^ 6 = blocksOf bs.length
  unfold blocksOf
  rw [show (2 : Nat) ^ 6 = 64 from by decide]

private theorem g43_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g43 bs = BitVec.ofNat 64 (blocksOf bs.length) := by
  apply BitVec.toNat_inj.mp
  rw [g43_toNat hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by rw [g_pow64]; have := g_blocks_lt64 hn; rw [g_pow64] at this; omega)]

private theorem g44_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g44 bs).toNat = 64 * blocksOf bs.length := by
  unfold g44
  rw [g_toNat_and_mask _ (by
    rw [g42_toNat hn]
    rw [g_pow31]
    have := g_lt64 hn
    omega)]
  rw [g42_toNat hn]
  rfl

private theorem g44_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g44 bs = BitVec.ofNat 64 (64 * blocksOf bs.length) := by
  apply BitVec.toNat_inj.mp
  rw [g44_toNat hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by
      rw [g_pow64]
      have := g_blocks_lt64 hn
      rw [g_pow64] at this
      omega)]

private theorem g45_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g45 bs = BitVec.ofNat 64 (64 * blocksOf bs.length + 8) := by
  unfold g45
  rw [g44_eq hn, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_or, g_mul64_or_eight]

private theorem g46_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g46 bs = BitVec.ofNat 64 (64 * blocksOf bs.length + 72) := by
  unfold g46
  rw [g44_eq hn, show BitVec.ofInt 64 72 = BitVec.ofNat 64 72 from rfl,
    BitVec.ofNat_add_ofNat]

private theorem g47_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g47 bs = BitVec.ofNat 64 (bs.length + 64) := by
  unfold g47
  rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl, BitVec.ofNat_add_ofNat]

private theorem g47_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g47 bs).toNat = bs.length + 64 := by
  rw [g47_eq hn, g_ofNat_toNat (by have h := g_lt64 hn; omega)]

private theorem g48_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g48 bs = BitVec.ofNat 64 (128 * blocksOf bs.length + 80) := by
  unfold g48
  rw [g45_eq hn, g46_eq hn, BitVec.ofNat_add_ofNat,
    show 64 * blocksOf bs.length + 8 + (64 * blocksOf bs.length + 72)
      = 128 * blocksOf bs.length + 80 from by omega]

private theorem g49_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g49 bs = BitVec.ofNat 64 (512 * blocksOf bs.length + 320) := by
  apply BitVec.toNat_inj.mp
  unfold g49
  rw [BitVec.toNat_shiftLeft, g48_eq hn]
  have h2 : (BitVec.ofInt 64 2).toNat = 2 := by decide
  rw [h2, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from by decide]
  have hb : 128 * blocksOf bs.length + 80 < 2 ^ 64 := by
    rw [g_pow64]
    have := g_blocks_lt64 hn
    rw [g_pow64] at this
    omega
  have h4 : (128 * blocksOf bs.length + 80) * 4 < 2 ^ 64 := by
    rw [g_pow64]
    have := g_blocks_lt64 hn
    rw [g_pow64] at this
    omega
  rw [BitVec.toNat_ofNat, g_nat_mod64 hb, Nat.mod_eq_of_lt h4,
    g_ofNat_toNat (by
      rw [g_pow64]
      have := g_blocks_lt64 hn
      rw [g_pow64] at this
      omega)]
  omega

private theorem g50_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g50 bs = BitVec.ofNat 64 (bs.length + 163) := by
  unfold g50
  rw [show BitVec.ofInt 64 163 = BitVec.ofNat 64 163 from rfl, BitVec.ofNat_add_ofNat]

private theorem g51_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g51 bs = BitVec.ofNat 64 (2 * bs.length + 227) := by
  unfold g51
  rw [g50_eq hn, g47_eq hn, BitVec.ofNat_add_ofNat,
    show bs.length + 163 + (bs.length + 64) = 2 * bs.length + 227 from by omega]

private theorem g52_eq {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    g52 bs = BitVec.ofNat 64 (arenaBytes bs) := by
  unfold g52
  rw [g51_eq hn, g49_eq hn, BitVec.ofNat_add_ofNat,
    show 2 * bs.length + 227 + (512 * blocksOf bs.length + 320) = arenaBytes bs from by
      unfold arenaBytes
      omega]

private theorem g54_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase0 : 0 < fr.base) : g54 bs fr = 0 := by
  unfold g54
  by_cases h : fr.base = 0
  · omega
  · simp [h]

private theorem g_denote_malloc_reg {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (d : String) (ty : Ty) (pa : String) {n : BitVec 64}
    (ha : lookupName env pa = some (.int 64 n)) (is : List Instr) :
    denoteCode (stageCalls fr.base fr.arena.win)
      (.call d ty "malloc" [(.int 64, .reg pa)] :: is) (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt ((d, .ptr fr.base) :: env) s) := by
  rw [denoteCode_cons_of _ _ _ _ _ ?_]
  · simp only [evalInstr, evalOperands, evalOperand, Const.toValue, stateAt, ha]
    rw [g_call_malloc]

private theorem g_gate41_denote {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State)
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))) :
    denoteCode (stageCalls fr.base fr.arena.win) gBlock41.instrs (stateAt env s) =
      some (stateAt (gCells41 bs fr ++ env) s) := by
  rw [g41_instrs]
  simp only [JsonPipelineIR.lit]
  rw [denoteCode_add_imm (ha := h1)]
  rw [denoteCode_lshr_imm (ha := by g_lk41)]
  rw [denoteCode_and_imm (ha := by g_lk41)]
  rw [denoteCode_or_imm (ha := by g_lk41)]
  rw [denoteCode_add_imm (ha := by g_lk41)]
  rw [denoteCode_add_imm (ha := by g_lk41)]
  rw [denoteCode_add_reg (ha := by g_lk41) (hb := by g_lk41)]
  rw [denoteCode_shl_imm (ha := by g_lk41)]
  rw [denoteCode_add_imm (ha := by g_lk41)]
  rw [denoteCode_add_reg (ha := by g_lk41) (hb := by g_lk41)]
  rw [denoteCode_add_reg (ha := by g_lk41) (hb := by g_lk41)]
  rw [g_denote_malloc_reg (ha := by g_lk41)]
  rw [g_denote_icmpPtr_eq_null (hp := by g_lk41)]
  rw [denoteCode_nil]
  rfl

private theorem g_gate41_step {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (hpc : s.pc = "41")
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hbase0 : 0 < fr.base) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction (stateAt env s) =
      gJump s (gCells41 bs fr ++ env) "56" "41" := by
  have hbody := g_gate41_denote bs fr env s h1
  rw [step_at (s := stateAt env s) (by simp only [stateAt, hpc]; exact gFind41) hbody]
  rw [show gBlock41.term = .condbr (.reg "%54") "55" "56" from by decide]
  have hval : evalOperand (stateAt (gCells41 bs fr ++ env) s) (.reg "%54")
      = some (.int 1 0) := by
    rw [BlockEval.evalOperand_reg_of _ _ "%54" _ (by
      show lookupName (gCells41 bs fr ++ env) "%54" = _
      g_lk41)]
    rw [g54_zero bs fr hbase0]
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc, gJ]

/-! ### Block 56: the arena pointers and the window write -/

private def g57 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  BitVec.ofNat 64 fr.base

private def g58 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g57 bs fr + BitVec.ofInt 64 15

private def g59 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g58 bs fr &&& BitVec.ofInt 64 (-16)

private def g61 (bs : List UInt8) : BitVec 64 :=
  g45 bs <<< (BitVec.ofInt 64 2).toNat

private def g62 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g58 bs fr + g61 bs

private def g63 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g62 bs fr &&& BitVec.ofInt 64 (-16)

private def g65 (bs : List UInt8) : BitVec 64 :=
  g46 bs <<< (BitVec.ofInt 64 2).toNat

private def g66 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g63 bs fr + g65 bs

private def g68 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : BitVec 64 :=
  g66 bs fr + g47 bs

private def g70n {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Nat :=
  (g68 bs fr).toNat + ((BitVec.ofInt 64 3).signExtend 64).toNat

private def g71n {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Nat :=
  g70n bs fr + ((BitVec.ofNat 64 bs.length).signExtend 64).toNat

private def g72v (bs : List UInt8) : BitVec 1 :=
  evalICmp .eq (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 0)

private def gCells56 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (String × Value) :=
  [("%72", .int 1 (g72v bs)),
   ("%71", .ptr (g71n bs fr)),
   ("%70", .ptr (g70n bs fr)),
   ("%69", .ptr (g68 bs fr).toNat),
   ("%68", .int 64 (g68 bs fr)),
   ("%67", .ptr (g66 bs fr).toNat),
   ("%66", .int 64 (g66 bs fr)),
   ("%65", .int 64 (g65 bs)),
   ("%64", .ptr (g63 bs fr).toNat),
   ("%63", .int 64 (g63 bs fr)),
   ("%62", .int 64 (g62 bs fr)),
   ("%61", .int 64 (g61 bs)),
   ("%60", .ptr (g59 bs fr).toNat),
   ("%59", .int 64 (g59 bs fr)),
   ("%58", .int 64 (g58 bs fr)),
   ("%57", .int 64 (g57 bs fr))]

private def gMem3 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Mem :=
  writeBytes (writeBytes (writeBytes mem fr.arena.window (List.replicate 3 0))
    (fr.arena.win + bs.length) (List.replicate 128 0))
    fr.arena.win bs

private def gMem56 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Mem :=
  writeBytes (writeBytes (gMem3 bs fr mem) fr.xcarry (List.replicate 16 0))
    fr.carry (List.replicate 24 0)

private def gGateMem {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Mem :=
  gMem56 bs fr (gEntryMem fr mem)

/-- Strip the constructed environment cells down to the entry the block reads. -/
local macro "g_strip" : tactic => `(tactic|
  (simp only [gAllocaCells, gOrCells, gGepCells, gTestCells, gEntryCells,
      gCells41, gCells56, gCells73, gCells73A, gCells73B,
      List.cons_append, List.nil_append]
   repeat rw [lookupName_cons_ne _ _ (by decide)]))

local macro "g_lk56" : tactic => `(tactic|
  (repeat rw [lookupName_cons_ne _ _ (by decide)]
   (first
    | (rw [lookupName_cons_self]; rfl)
    | exact g_env_lk0 _ _
    | exact g_env_lk1 _ _
    | exact g_env_lk2 _ _
    | exact g_env_lk3 _ _
    | exact g_env_lk4 _ _
    | exact g_env_lk5 _ _
    | exact g_env_lk6 _ _
    | exact g_env_lk7 _ _
    | assumption | rfl)))

private theorem g_base_lt64 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) : fr.base < 2 ^ 64 := by
  have h := hbase
  unfold arenaBytes at h
  rw [g_pow64] at h ⊢
  omega

private theorem g_base15_lt64 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) : fr.base + 15 < 2 ^ 64 := by
  have h := hbase
  unfold arenaBytes at h
  rw [g_pow64] at h ⊢
  omega

private theorem g_alloca13_sum {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    fr.alloc + 8 + 72 + 24 + 16 = fr.carry := by
  unfold StageFrame.carry
  omega

private theorem g_alloca14_sum {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    fr.alloc + 8 + 72 + 24 + 16 + 24 = fr.masks := by
  unfold StageFrame.masks
  omega

private theorem g_alloca15_sum {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 = fr.xcarry := by
  unfold StageFrame.xcarry
  omega

private theorem g57_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base < 2 ^ 64) : (g57 bs fr).toNat = fr.base := by
  unfold g57
  exact g_ofNat_toNat hbase

private theorem g58_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    (g58 bs fr).toNat = fr.base + 15 := by
  have h15 := g_base15_lt64 bs fr hbase
  unfold g58
  rw [BitVec.toNat_add, g57_toNat bs fr (g_base_lt64 bs fr hbase),
    show (BitVec.ofInt 64 15).toNat = 15 from by decide,
    Nat.mod_eq_of_lt (by rw [g_pow64] at h15 ⊢; omega)]

private theorem g59_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    (g59 bs fr).toNat = fr.arena.ep := by
  unfold g59
  rw [g_toNat_and_neg16, g58_toNat bs fr hbase]
  exact fr.arena.hEp.symm

private theorem g61_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g61 bs).toNat = 4 * (64 * blocksOf bs.length + 8) := by
  have hb64 : 64 * blocksOf bs.length + 8 < 2 ^ 64 := by
    have h := g_blocks_lt64 hn
    rw [g_pow64] at h ⊢
    omega
  unfold g61
  rw [BitVec.toNat_shiftLeft, g45_eq hn]
  have h2 : (BitVec.ofInt 64 2).toNat = 2 := by decide
  rw [h2, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from by decide]
  have h4 : (64 * blocksOf bs.length + 8) * 4 < 2 ^ 64 := by
    rw [g_pow64]
    have := g_blocks_lt64 hn
    rw [g_pow64] at this
    omega
  rw [BitVec.toNat_ofNat, g_nat_mod64 hb64, Nat.mod_eq_of_lt h4]
  omega

private theorem g62_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g62 bs fr).toNat = (fr.base + 15) + 4 * (64 * blocksOf bs.length + 8) := by
  have hsum : (fr.base + 15) + 4 * (64 * blocksOf bs.length + 8) < 2 ^ 64 := by
    have h := hbase
    unfold arenaBytes at h
    rw [g_pow64] at h ⊢
    omega
  unfold g62
  rw [BitVec.toNat_add, g58_toNat bs fr hbase, g61_toNat hn, Nat.mod_eq_of_lt hsum]

private theorem g63_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g63 bs fr).toNat = fr.arena.xp := by
  unfold g63
  rw [g_toNat_and_neg16, g62_toNat bs fr hbase hn]
  rw [show (fr.base + 15) + 4 * (64 * blocksOf bs.length + 8)
      = fr.base + 15 + 4 * fr.arena.epWords from by
    show (fr.base + 15) + 4 * (64 * blocksOf bs.length + 8)
      = fr.base + 15 + 4 * epWordsOf bs
    simp only [epWordsOf]]
  exact fr.arena.hXp.symm

private theorem g65_toNat {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g65 bs).toNat = 4 * (64 * blocksOf bs.length + 72) := by
  have hb64 : 64 * blocksOf bs.length + 72 < 2 ^ 64 := by
    have h := g_blocks_lt64 hn
    rw [g_pow64] at h ⊢
    omega
  unfold g65
  rw [BitVec.toNat_shiftLeft, g46_eq hn]
  have h2 : (BitVec.ofInt 64 2).toNat = 2 := by decide
  rw [h2, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from by decide]
  have h4 : (64 * blocksOf bs.length + 72) * 4 < 2 ^ 64 := by
    rw [g_pow64]
    have := g_blocks_lt64 hn
    rw [g_pow64] at this
    omega
  rw [BitVec.toNat_ofNat, g_nat_mod64 hb64, Nat.mod_eq_of_lt h4]
  omega

private theorem g_xp_le {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    fr.arena.xp ≤ fr.base + 15 + 4 * fr.arena.epWords := by
  rw [fr.arena.hXp]
  show align16 (fr.base + 15 + 4 * epWordsOf bs) ≤ fr.base + 15 + 4 * epWordsOf bs
  exact g_align16_le _

private theorem g66_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g66 bs fr).toNat = fr.arena.scratch := by
  have hx := g_xp_le bs fr
  have hsum : fr.arena.xp + 4 * fr.arena.xpWords < 2 ^ 64 := by
    have h := hbase
    unfold arenaBytes at h
    simp only [StageArena.epWords, StageArena.xpWords, epWordsOf, xpWordsOf] at hx ⊢
    rw [g_pow64] at h ⊢
    omega
  unfold g66
  rw [BitVec.toNat_add, g63_toNat bs fr hbase hn, g65_toNat hn,
    show fr.arena.xp + 4 * (64 * blocksOf bs.length + 72)
      = fr.arena.xp + 4 * fr.arena.xpWords from by
      show fr.arena.xp + 4 * (64 * blocksOf bs.length + 72)
        = fr.arena.xp + 4 * xpWordsOf bs
      simp only [xpWordsOf],
    Nat.mod_eq_of_lt hsum]
  exact fr.arena.hScratch.symm

private theorem g68_toNat {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    (g68 bs fr).toNat = fr.arena.window := by
  have hw : fr.arena.window = fr.arena.scratch + fr.arena.scratchBytes := fr.arena.hWindow
  have hwin := s_win_end fr.arena
  have h3 : fr.arena.window + 3 = fr.arena.win := fr.arena.hWin.symm
  have hsum : fr.arena.scratch + (bs.length + 64) < 2 ^ 64 := by
    have h := hbase
    unfold arenaBytes at h
    have hw' : fr.arena.window = fr.arena.scratch + (bs.length + 64) := by
      rw [hw, StageArena.scratchBytes, scratchBytesOf]
    rw [g_pow64] at h ⊢
    omega
  have hw2 : fr.arena.window = fr.arena.scratch + (bs.length + 64) := by
    rw [hw, StageArena.scratchBytes, scratchBytesOf]
  unfold g68
  rw [BitVec.toNat_add, g66_toNat bs fr hbase hn,
    show (g47 bs).toNat = bs.length + 64 from g47_toNat hn,
    Nat.mod_eq_of_lt hsum]
  exact hw2.symm

private theorem g70n_eq {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    g70n bs fr = fr.arena.win := by
  unfold g70n
  rw [g68_toNat bs fr hbase hn,
    show (BitVec.ofInt 64 3).signExtend 64 = BitVec.ofInt 64 3 from by simp,
    show (BitVec.ofInt 64 3).toNat = 3 from by decide]
  exact fr.arena.hWin.symm

private theorem g71n_eq {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    g71n bs fr = fr.arena.win + bs.length := by
  unfold g71n
  rw [g70n_eq bs fr hbase hn,
    show (BitVec.ofNat 64 bs.length).signExtend 64 = BitVec.ofNat 64 bs.length from by simp,
    g_ofNat_toNat (g_lt64 hn)]

private theorem g72_zero {bs : List UInt8} (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) : g72v bs = 0 := by
  have hne : (BitVec.ofNat 64 bs.length) ≠ (0 : BitVec 64) := by
    intro h
    have h1 : (BitVec.ofNat 64 bs.length).toNat = bs.length := g_ofNat_toNat (g_lt64 hn)
    rw [h] at h1
    simp at h1
    omega
  unfold g72v
  rw [show (BitVec.ofInt 64 0) = (0 : BitVec 64) from rfl]
  simp only [evalICmp]
  rw [show decide ((BitVec.ofNat 64 bs.length) = (0 : BitVec 64)) = false from by
    rw [decide_eq_false_iff_not]; exact hne]
  rfl

/-! ### Block 56 in four instruction-boundary segments -/

private def g56A : List Instr :=
  [.ptrtoint "%57" (.reg "%53"),
   .binop "%58" .add 64 (.reg "%57") (lit 64 15),
   .binop "%59" .and 64 (.reg "%58") (lit 64 (-16)),
   .inttoptr "%60" (.reg "%59"),
   .binop "%61" .shl 64 (.reg "%45") (lit 64 2),
   .binop "%62" .add 64 (.reg "%58") (.reg "%61"),
   .binop "%63" .and 64 (.reg "%62") (lit 64 (-16)),
   .inttoptr "%64" (.reg "%63"),
   .binop "%65" .shl 64 (.reg "%46") (lit 64 2),
   .binop "%66" .add 64 (.reg "%63") (.reg "%65"),
   .inttoptr "%67" (.reg "%66"),
   .binop "%68" .add 64 (.reg "%66") (.reg "%47"),
   .inttoptr "%69" (.reg "%68")]

private def g56B : List Instr :=
  [.gep "%70" (.int 8) (.reg "%69") (lit 64 3),
   .callVoid "llvm.memset.p0.i64"
     [(.ptr, .reg "%69"), (.int 8, lit 8 0), (.int 64, lit 64 3), (.int 1, lit 1 0)],
   .gep "%71" (.int 8) (.reg "%70") (.reg "%1"),
   .callVoid "llvm.memset.p0.i64"
     [(.ptr, .reg "%71"), (.int 8, lit 8 0), (.int 64, lit 64 128), (.int 1, lit 1 0)]]

private def g56C : List Instr :=
  [.callVoid "llvm.memcpy.p0.p0.i64"
     [(.ptr, .reg "%70"), (.ptr, .reg "%0"), (.int 64, .reg "%1"), (.int 1, lit 1 0)]]

private def g56DE : List Instr :=
  [.callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
   .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
   .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
   .callVoid "llvm.memset.p0.i64"
     [(.ptr, .reg "%15"), (.int 8, lit 8 0), (.int 64, lit 64 16), (.int 1, lit 1 0)],
   .callVoid "llvm.memset.p0.i64"
     [(.ptr, .reg "%13"), (.int 8, lit 8 0), (.int 64, lit 64 24), (.int 1, lit 1 0)],
   .icmp "%72" .eq 64 (.reg "%1") (lit 64 0)]

private theorem g56_split :
    gBlock56.instrs = g56A ++ (g56B ++ (g56C ++ g56DE)) := by
  decide

private def gEnv56A {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (env : Env) : Env :=
  [("%69", .ptr (g68 bs fr).toNat),
   ("%68", .int 64 (g68 bs fr)),
   ("%67", .ptr (g66 bs fr).toNat),
   ("%66", .int 64 (g66 bs fr)),
   ("%65", .int 64 (g65 bs)),
   ("%64", .ptr (g63 bs fr).toNat),
   ("%63", .int 64 (g63 bs fr)),
   ("%62", .int 64 (g62 bs fr)),
   ("%61", .int 64 (g61 bs)),
   ("%60", .ptr (g59 bs fr).toNat),
   ("%59", .int 64 (g59 bs fr)),
   ("%58", .int 64 (g58 bs fr)),
   ("%57", .int 64 (g57 bs fr))] ++ env

private def gEnv56B {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (env : Env) : Env :=
  ("%71", .ptr (g71n bs fr)) :: ("%70", .ptr (g70n bs fr)) :: env

private def gEnv56E (bs : List UInt8) (env : Env) : Env :=
  ("%72", .int 1 (g72v bs)) :: env

private def gSt56B {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  { s with mem := writeBytes (writeBytes s.mem fr.arena.window (List.replicate 3 0)) (fr.arena.win + bs.length) (List.replicate 128 0) }

private def gSt56C {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  { s with mem := writeBytes s.mem fr.arena.win bs }

private def gSt56DE {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  { s with mem := writeBytes (writeBytes s.mem fr.xcarry (List.replicate 16 0)) fr.carry (List.replicate 24 0) }

private theorem g_gate56_segA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) {is : List Instr}
    (h53 : lookupName env "%53" = some (.ptr fr.base))
    (h45 : lookupName env "%45" = some (.int 64 (g45 bs)))
    (h46 : lookupName env "%46" = some (.int 64 (g46 bs)))
    (h47 : lookupName env "%47" = some (.int 64 (g47 bs)))
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    denoteCode (stageCalls fr.base fr.arena.win) (g56A ++ is) (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is (stateAt (gEnv56A bs fr env) s) := by
  have hbase_lt : fr.base < 2 ^ 64 := g_base_lt64 bs fr hbase
  simp only [g56A, JsonPipelineIR.lit, List.cons_append, List.nil_append]
  rw [g_denote_ptrtoint (a := fr.base) (hp := h53) (ha := hbase_lt)]
  rw [denoteCode_add_imm (ha := by g_lk56)]
  rw [denoteCode_and_imm (ha := by g_lk56)]
  rw [g_denote_inttoptr (w := 64) (hp := by g_lk56) (hw := rfl)]
  rw [denoteCode_shl_imm (ha := by g_lk56)]
  rw [denoteCode_add_reg (ha := by g_lk56) (hb := by g_lk56)]
  rw [denoteCode_and_imm (ha := by g_lk56)]
  rw [g_denote_inttoptr (w := 64) (hp := by g_lk56) (hw := rfl)]
  rw [denoteCode_shl_imm (ha := by g_lk56)]
  rw [denoteCode_add_reg (ha := by g_lk56) (hb := by g_lk56)]
  rw [g_denote_inttoptr (w := 64) (hp := by g_lk56) (hw := rfl)]
  rw [denoteCode_add_reg (ha := by g_lk56) (hb := by g_lk56)]
  rw [g_denote_inttoptr (w := 64) (hp := by g_lk56) (hw := rfl)]
  simp only [gEnv56A, List.cons_append, List.nil_append]
  rfl

private theorem g_gate56_segB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) {is : List Instr}
    (h69 : lookupName env "%69" = some (.ptr (g68 bs fr).toNat))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    denoteCode (stageCalls fr.base fr.arena.win) (g56B ++ is) (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is
        (stateAt (gEnv56B bs fr env) (gSt56B bs fr s)) := by
  simp only [g56B, JsonPipelineIR.lit, List.cons_append, List.nil_append]
  rw [g_denote_gep8_imm (hb := h69) (hpos := by decide)]
  rw [g_denote_memset (a := fr.arena.window) (hd := by
    rw [lookupName_cons_ne _ _ (by decide), h69, g68_toNat bs fr hbase hn])]
  rw [show (BitVec.ofInt 64 3).toNat = 3 from by decide,
    show UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 from by decide]
  rw [denoteCode_gep8_reg (hb := by g_lk56) (ho := by g_lk56) (hpos := by
    show ((BitVec.ofNat 64 bs.length).signExtend 64).toNat < 2 ^ 63
    rw [show (BitVec.ofNat 64 bs.length).signExtend 64 = BitVec.ofNat 64 bs.length from by simp,
      g_ofNat_toNat (g_lt64 hn)]
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
    rw [h63]
    have h := g_lt64 hn
    rw [g_pow64] at h
    omega)]
  rw [g_denote_memset (a := fr.arena.win + bs.length) (hd := by
    rw [lookupName_cons_self, g68_toNat bs fr hbase hn,
      show ((BitVec.ofInt 64 3).signExtend 64).toNat = 3 from by decide,
      show ((BitVec.ofNat 64 bs.length).signExtend 64) = BitVec.ofNat 64 bs.length from by simp,
      g_ofNat_toNat (g_lt64 hn), fr.arena.hWin])]
  rw [show (BitVec.ofInt 64 128).toNat = 128 from by decide,
    show UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 from by decide]
  simp only [gEnv56B, gSt56B, List.cons_append, List.nil_append]
  rfl

private theorem g_gate56_segC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State) (is : List Instr)
    (h70 : lookupName env "%70" = some (.ptr fr.arena.win))
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hnb : bs.length < 2 ^ 64)
    (hread : readBytes s.mem fr.data bs.length = some bs)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    denoteCode (stageCalls fr.base fr.arena.win) (g56C ++ is) (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) is (stateAt env (gSt56C bs fr s)) := by
  simp only [g56C, JsonPipelineIR.lit, List.cons_append, List.nil_append]
  rw [g_denote_memcpy_of (a := fr.arena.win) (src := fr.data) (n := bs.length)
    (bytes := bs) (dptr := "%70") (sptr := "%0") (nsz := "%1")
    (hd := h70) (hs := h0) (hn := h1) (hnb := hnb) (hread := hread)]
  simp only [gSt56C]

private theorem g_gate56_segDE {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State)
    (h13p : lookupName env "%13" = some (.ptr fr.carry))
    (h14p : lookupName env "%14" = some (.ptr fr.masks))
    (h15p : lookupName env "%15" = some (.ptr fr.xcarry))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))) :
    denoteCode (stageCalls fr.base fr.arena.win) g56DE (stateAt env s) =
      denoteCode (stageCalls fr.base fr.arena.win) []
        (stateAt (gEnv56E bs env) (gSt56DE bs fr s)) := by
  simp only [g56DE, JsonPipelineIR.lit, List.cons_append, List.nil_append]
  rw [g_denote_lifetime_start (hd := h13p)]
  rw [g_denote_lifetime_start (hd := h14p)]
  rw [g_denote_lifetime_start (hd := h15p)]
  rw [g_denote_memset (hd := h15p)]
  rw [show (BitVec.ofInt 64 16).toNat = 16 from by decide,
    show UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 from by decide]
  rw [g_denote_memset (hd := h13p)]
  rw [show (BitVec.ofInt 64 24).toNat = 24 from by decide,
    show UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 from by decide]
  rw [denoteCode_icmp_eq_imm (ha := h1)]
  simp only [gEnv56E, gSt56DE, List.cons_append, List.nil_append]
  rfl

private theorem g_gate56_denote {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (s : State)
    (h53 : lookupName env "%53" = some (.ptr fr.base))
    (h45 : lookupName env "%45" = some (.int 64 (g45 bs)))
    (h46 : lookupName env "%46" = some (.int 64 (g46 bs)))
    (h47 : lookupName env "%47" = some (.int 64 (g47 bs)))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h13p : lookupName env "%13" = some (.ptr fr.carry))
    (h14p : lookupName env "%14" = some (.ptr fr.masks))
    (h15p : lookupName env "%15" = some (.ptr fr.xcarry))
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hread : readBytes s.mem fr.data bs.length = some bs)
    (hdw : RegionsApart fr.data bs.length fr.arena.window 3)
    (hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128) :
    denoteCode (stageCalls fr.base fr.arena.win) gBlock56.instrs (stateAt env s) =
      some (stateAt (gCells56 bs fr ++ env) { s with mem := gMem56 bs fr s.mem }) := by
  have hnb : bs.length < 2 ^ 64 := g_lt64 hn
  have hread' : readBytes (writeBytes (writeBytes s.mem fr.arena.window (List.replicate 3 0))
      (fr.arena.win + bs.length) (List.replicate 128 0)) fr.data bs.length = some bs := by
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hdn),
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hdw), hread]
  rw [g56_split]
  rw [g_gate56_segA (env := env) (s := s) (h53 := h53) (h45 := h45) (h46 := h46)
        (h47 := h47) (hbase := hbase)]
  rw [g_gate56_segB (env := gEnv56A bs fr env) (s := s)
        (h69 := by simp only [gEnv56A]; g_lk56)
        (h1 := by simp only [gEnv56A]; g_lk56) (hbase := hbase) (hn := hn)]
  rw [g_gate56_segC (env := gEnv56B bs fr (gEnv56A bs fr env)) (s := gSt56B bs fr s)
        (h70 := by
          simp only [gEnv56B]
          rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self, g70n_eq bs fr hbase hn])
        (h0 := by simp only [gEnv56B, gEnv56A]; g_lk56)
        (h1 := by simp only [gEnv56B, gEnv56A]; g_lk56)
        (hnb := hnb) (hread := by simpa only [gSt56B] using hread')
        (hbase := hbase) (hn := hn)]
  rw [g_gate56_segDE (env := gEnv56B bs fr (gEnv56A bs fr env))
        (s := gSt56C bs fr (gSt56B bs fr s))
        (h13p := by simp only [gEnv56B, gEnv56A]; g_lk56)
        (h14p := by simp only [gEnv56B, gEnv56A]; g_lk56)
        (h15p := by simp only [gEnv56B, gEnv56A]; g_lk56)
        (h1 := by simp only [gEnv56B, gEnv56A]; g_lk56)]
  rw [denoteCode_nil]
  simp only [gEnv56E, gEnv56B, gEnv56A, gCells56, gSt56DE, gSt56C, gSt56B, gMem56, gMem3,
    List.cons_append, List.nil_append, stateAt]

private theorem g_gate56_step {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (env : Env) (mem : Mem) (next : Nat) (pc : String) (pre : Option String)
    (hpc : pc = "56")
    (h53 : lookupName env "%53" = some (.ptr fr.base))
    (h45 : lookupName env "%45" = some (.int 64 (g45 bs)))
    (h46 : lookupName env "%46" = some (.int 64 (g46 bs)))
    (h47 : lookupName env "%47" = some (.int 64 (g47 bs)))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h0 : lookupName env "%0" = some (.ptr fr.data))
    (h13p : lookupName env "%13" = some (.ptr fr.carry))
    (h14p : lookupName env "%14" = some (.ptr fr.masks))
    (h15p : lookupName env "%15" = some (.ptr fr.xcarry))
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length)
    (hread : readBytes mem fr.data bs.length = some bs)
    (hdw : RegionsApart fr.data bs.length fr.arena.window 3)
    (hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨env, mem, next, pc, pre⟩ =
      gJump ⟨env, gMem56 bs fr mem, next, pc, pre⟩ (gCells56 bs fr ++ env) "73" "56" := by
  have hbody := g_gate56_denote bs fr env ⟨env, mem, next, pc, pre⟩
    h53 h45 h46 h47 h1 h0 h13p h14p h15p hbase hn hread hdw hdn
  rw [stateAt_self ⟨env, mem, next, pc, pre⟩] at hbody
  rw [step_at (s := ⟨env, mem, next, pc, pre⟩)
    (by show tapeStagingFunction.findBlock pc = some gBlock56
        rw [hpc]
        exact gFind56) hbody]
  rw [show gBlock56.term = .condbr (.reg "%72") "117" "73" from by decide]
  have hval : evalOperand
      (stateAt (gCells56 bs fr ++ env) ⟨env, gMem56 bs fr mem, next, pc, pre⟩)
      (.reg "%72") = some (.int 1 0) := by
    rw [BlockEval.evalOperand_reg_of _ _ "%72" _ (by
      show lookupName (gCells56 bs fr ++ env) "%72" = _
      g_strip
      rw [lookupName_cons_self])]
    rw [show g72v bs = 0 from g72_zero hn hpos]
  rw [execTerm_condbr_false hval rfl]
  simp only [gJump, stateAt, hpc]

/-! ### The loop head at the gate's end -/

private theorem g_hasBytes_sub {m : Mem} {a n b k : Nat} (h : HasBytes m a n)
    (hlo : a ≤ b) (hhi : b + k ≤ a + n) : HasBytes m b k := by
  obtain ⟨vs, hvs⟩ := h
  have hi : b - a + (n - (b - a)) = n := by omega
  rw [← hi] at hvs
  obtain ⟨-, h2⟩ := LeanLLVM.readBytes_split m a (b - a) (n - (b - a)) hvs
  have hk : k + ((n - (b - a)) - k) = n - (b - a) := by omega
  rw [← hk] at h2
  obtain ⟨h3, -⟩ := LeanLLVM.readBytes_split m (a + (b - a)) k ((n - (b - a)) - k) h2
  rw [show a + (b - a) = b from by omega] at h3
  exact ⟨_, h3⟩

private theorem g_data_apart {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem) {a m : Nat}
    (ha0 : fr.base ≤ a) (ha1 : a + m ≤ fr.base + arenaBytes bs) :
    RegionsApart fr.data bs.length a m := by
  obtain ⟨-, -, -, -, -, -, hdb, -, -, -, -, -⟩ := hpre
  rcases hdb with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem g_alloc_apart {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem) {a m : Nat}
    (ha0 : fr.base ≤ a) (ha1 : a + m ≤ fr.base + arenaBytes bs) :
    RegionsApart fr.alloc 8 a m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAbase, -⟩ := hpre
  rcases hAbase with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem g_win_plus {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.win + bs.length + 128 ≤ base + arenaBytes bs := by
  have hep : ar.ep ≤ base + 15 := (s_ep_bounds ar).2
  have hwin : ar.win = ar.ep + 512 * blocksOf bs.length + bs.length + 387 := by
    rw [ar.hWin, ar.hWindow, ar.hScratch, s_xp_eq ar]
    simp only [StageArena.epWords, StageArena.xpWords, StageArena.scratchBytes,
      epWordsOf, xpWordsOf, scratchBytesOf]
    omega
  have hAr : arenaBytes bs = 512 * blocksOf bs.length + 2 * bs.length + 547 := by
    unfold arenaBytes
    omega
  rw [hwin, hAr]
  omega

/-- The regions the gate's blocks write: the arena it allocates and fills, the
outcome header it zeroes, and the escape count, escape carry and classifier
carry slots of the frame. -/
def stageGateMemWrites {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (Nat × Nat) :=
  [(fr.base, arenaBytes bs), (fr.out, 48), (fr.alloc, 8), (fr.xcarry, 16),
   (fr.carry, 24)]

/-- The window base sits at or above the arena base. -/
private theorem g_win_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.win - 3 := by
  have h1 := (s_ep_bounds ar).1
  have h2 := s_xp_eq ar
  have h3 := ar.hScratch
  have h4 := ar.hWindow
  have h5 := ar.hWin
  omega

/-- The window spans three prefix bytes and the padded document, inside the
arena. -/
private theorem g_win_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    (ar.win - 3) + (3 + 64 * blocksOf bs.length) ≤ base + arenaBytes bs := by
  have h1 := s_win_end ar
  have h2 := ar.hWin
  omega

/-- **The gate's memory frame.**  The gate's blocks write the arena, the outcome
header, the escape count slot, the escape carry pair and the classifier carry
slot, and nothing else. -/
private theorem gGateMem_frame {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    UnchangedOutside mem (gGateMem bs fr mem) (stageGateMemWrites bs fr) := by
  have hwe : fr.arena.window + 3 ≤ fr.base + arenaBytes bs := by
    have h1 := s_win_end fr.arena
    have h2 := fr.arena.hWin
    omega
  have hwb : fr.base ≤ fr.arena.window := by
    have h1 := g_win_lo fr.arena
    have h2 := fr.arena.hWin
    omega
  have hwin : fr.base ≤ fr.arena.win := by
    have h2 := fr.arena.hWin
    omega
  have hwp : fr.arena.win + bs.length + 128 ≤ fr.base + arenaBytes bs :=
    g_win_plus fr.arena
  unfold gGateMem gMem56 gMem3 gEntryMem
  have h1 : UnchangedOutside mem (writeBytes mem fr.alloc (natToBytes 0 8))
      (stageGateMemWrites bs fr) :=
    (UnchangedOutside.refl' mem _).write_le (a := fr.alloc) (w := 8)
      ⟨(fr.alloc, 8), by simp [stageGateMemWrites], le_rfl, by omega⟩
      (by rw [natToBytes_length])
  have h2 : UnchangedOutside mem
      (writeBytes (writeBytes mem fr.alloc (natToBytes 0 8)) fr.out
        (List.replicate 48 0)) (stageGateMemWrites bs fr) :=
    h1.write_le (a := fr.out) (w := 48)
      ⟨(fr.out, 48), by simp [stageGateMemWrites], le_rfl, by omega⟩ (by simp)
  have h3 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes mem fr.alloc (natToBytes 0 8)) fr.out
        (List.replicate 48 0)) fr.arena.window (List.replicate 3 0))
      (stageGateMemWrites bs fr) :=
    h2.write_le (a := fr.arena.window) (w := 3)
      ⟨(fr.base, arenaBytes bs), by simp [stageGateMemWrites], hwb, hwe⟩ (by simp)
  have h4 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes (writeBytes mem fr.alloc (natToBytes 0 8))
        fr.out (List.replicate 48 0)) fr.arena.window (List.replicate 3 0))
        (fr.arena.win + bs.length) (List.replicate 128 0))
      (stageGateMemWrites bs fr) :=
    h3.write_le (a := fr.arena.win + bs.length) (w := 128)
      ⟨(fr.base, arenaBytes bs), by simp [stageGateMemWrites], by omega, hwp⟩
      (by simp)
  have h5 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes mem fr.alloc
        (natToBytes 0 8)) fr.out (List.replicate 48 0)) fr.arena.window
        (List.replicate 3 0)) (fr.arena.win + bs.length) (List.replicate 128 0))
        fr.arena.win bs) (stageGateMemWrites bs fr) :=
    h4.write_le (a := fr.arena.win) (w := bs.length)
      ⟨(fr.base, arenaBytes bs), by simp [stageGateMemWrites], by omega,
        by omega⟩ le_rfl
  have h6 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes mem
        fr.alloc (natToBytes 0 8)) fr.out (List.replicate 48 0)) fr.arena.window
        (List.replicate 3 0)) (fr.arena.win + bs.length) (List.replicate 128 0))
        fr.arena.win bs) fr.xcarry (List.replicate 16 0))
      (stageGateMemWrites bs fr) :=
    h5.write_le (a := fr.xcarry) (w := 16)
      ⟨(fr.xcarry, 16), by simp [stageGateMemWrites], le_rfl, by omega⟩ (by simp)
  have h7 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
        mem fr.alloc (natToBytes 0 8)) fr.out (List.replicate 48 0)) fr.arena.window
        (List.replicate 3 0)) (fr.arena.win + bs.length) (List.replicate 128 0))
        fr.arena.win bs) fr.xcarry (List.replicate 16 0)) fr.carry
        (List.replicate 24 0))
      (stageGateMemWrites bs fr) :=
    h6.write_le (a := fr.carry) (w := 24)
      ⟨(fr.carry, 24), by simp [stageGateMemWrites], le_rfl, by omega⟩ (by simp)
  exact h7

private theorem g_win_padded {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (hn : bs.length ≤ 2 ^ 30 - 1) :
    readBytes (gGateMem bs fr mem) fr.arena.win (64 * blocksOf bs.length) = some (padded bs) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,
    h26,h27,h28⟩ := hsep
  have hlen : bs.length ≤ 64 * blocksOf bs.length := blocksOf_le bs.length
  have hpad : 64 * blocksOf bs.length - bs.length ≤ 128 := by
    have := blocksOf_lt bs.length
    omega
  have hread3 : readBytes (gMem3 bs fr (gEntryMem fr mem)) fr.arena.win bs.length = some bs := by
    unfold gMem3
    exact LeanLLVM.readBytes_writeBytes_same _ bs
  have htail : readBytes (gMem3 bs fr (gEntryMem fr mem)) (fr.arena.win + bs.length)
      (64 * blocksOf bs.length - bs.length)
      = some (List.replicate (64 * blocksOf bs.length - bs.length) 0) := by
    simp only [gMem3]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame
      (writeBytes (writeBytes (gEntryMem fr mem) fr.arena.window (List.replicate 3 0))
        (fr.arena.win + bs.length) (List.replicate 128 0))
      bs fr.arena.win (fr.arena.win + bs.length) (64 * blocksOf bs.length - bs.length)
      (Or.inr (by omega))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg
      (writeBytes (gEntryMem fr mem) fr.arena.window (List.replicate 3 0))
      (List.replicate 128 0) (fr.arena.win + bs.length) (fr.arena.win + bs.length)
      (64 * blocksOf bs.length - bs.length) (by omega) (by rw [List.length_replicate]; omega)]
    rw [show fr.arena.win + bs.length - (fr.arena.win + bs.length) = 0 from by omega,
      List.drop_zero, List.take_replicate, Nat.min_eq_left hpad]
  have happ : readBytes (gMem3 bs fr (gEntryMem fr mem)) fr.arena.win (64 * blocksOf bs.length)
      = some (padded bs) := by
    have h := LeanLLVM.Refinement.JsonEntrySteps.readBytes_append (gMem3 bs fr (gEntryMem fr mem))
      bs.length fr.arena.win bs (64 * blocksOf bs.length - bs.length)
      (List.replicate (64 * blocksOf bs.length - bs.length) 0) hread3 htail
    rw [show bs.length + (64 * blocksOf bs.length - bs.length) = 64 * blocksOf bs.length
      from by omega] at h
    rw [h]
    rfl
  unfold gGateMem gMem56
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or h15),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or h20)]
  exact happ

private theorem g_xcount_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    readBytes (gGateMem bs fr mem) fr.xcount 8 = some (wordBytes 8 0) := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, hdao, -, -⟩ := hpre
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,
    h25,h26,h27,h28⟩ := hsep
  change readBytes (gGateMem bs fr mem) fr.alloc 8 = some (wordBytes 8 0)
  have hw3 : RegionsApart fr.alloc 8 fr.arena.window 3 :=
    g_alloc_apart bs fr mem hpre' (s_window_lo fr.arena) (by
      have h := s_win_end fr.arena
      have h3 := fr.arena.hWin
      omega)
  have hwn : RegionsApart fr.alloc 8 fr.arena.win bs.length :=
    g_alloc_apart bs fr mem hpre' (s_win_lo fr.arena) (by
      have h := s_win_end fr.arena
      have hl := blocksOf_le bs.length
      omega)
  have hw128 : RegionsApart fr.alloc 8 (fr.arena.win + bs.length) 128 :=
    g_alloc_apart bs fr mem hpre' (by have h := s_win_lo fr.arena; omega) (g_win_plus fr.arena)
  have hout : RegionsApart fr.alloc 8 fr.out 48 :=
    apart_mono_left hdao le_rfl (by omega)
  unfold gGateMem gMem56 gMem3 gEntryMem
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or (apart_symm h22)),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or h23),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hwn),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hw128),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hw3),
    LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or hout)]
  exact LeanLLVM.readBytes_writeBytes_same mem (natToBytes 0 8)

private theorem g_carry_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks) :
    readBytes (gGateMem bs fr mem) fr.carry 24 = some (List.replicate 24 0) := by
  unfold gGateMem gMem56 gMem3
  exact LeanLLVM.readBytes_writeBytes_same _ (List.replicate 24 0)

private theorem g_xcarry_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks) :
    readBytes (gGateMem bs fr mem) fr.xcarry 16 = some (List.replicate 16 0) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,
    h25,h26,h27,h28⟩ := hsep
  unfold gGateMem gMem56 gMem3
  rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _ (apart_or (apart_symm h7))]
  exact LeanLLVM.readBytes_writeBytes_same _ (List.replicate 16 0)

private theorem g_carryPair_zero {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem)
    (hx : readBytes (gGateMem bs fr mem) fr.xcarry 16 = some (List.replicate 16 0)) :
    carryPair (gGateMem bs fr mem) fr.xcarry (kCarry bs 0) (lastBackslash bs 0)
      (kCarry bs 0).oddRun := by
  have hodd : (kCarry bs 0).oddRun = (lastBackslash bs 0 && (kCarry bs 0).oddRun) := by
    rw [g_lastBackslash_zero, g_kCarry_zero]
    rfl
  refine ⟨?_, hodd⟩
  rw [g_lastBackslash_zero, show (kCarry bs 0).oddRun = false from by rw [g_kCarry_zero]]
  rw [← show (List.replicate 16 0 : List UInt8) = flagBytes false ++ flagBytes false from by decide]
  exact hx

private theorem g_hasBytes_xp {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    HasBytes (gGateMem bs fr mem) fr.arena.xp (4 * fr.arena.xpWords) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hhas⟩ := hpre
  have hchain : HasBytes (gGateMem bs fr mem) fr.base (arenaBytes bs) := by
    simp only [gGateMem, gMem56, gMem3, gEntryMem]
    exact hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes
      (hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes hhas
        (start := fr.alloc) (bs := natToBytes 0 8))
        (start := fr.out) (bs := List.replicate 48 0))
        (start := fr.arena.window) (bs := List.replicate 3 0))
        (start := fr.arena.win + bs.length) (bs := List.replicate 128 0))
        (start := fr.arena.win) (bs := bs))
        (start := fr.xcarry) (bs := List.replicate 16 0))
        (start := fr.carry) (bs := List.replicate 24 0)
  exact g_hasBytes_sub hchain (s_xp_lo fr.arena) (s_xp_hi fr.arena)

private theorem g_gate_head {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (env : Env) (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hpre : StagePre fr mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (h79 : lookupName env "%79" = some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))))
    (h70 : lookupName env "%70" = some (.ptr fr.arena.win))
    (h60 : lookupName env "%60" = some (.ptr fr.arena.ep))
    (h64 : lookupName env "%64" = some (.ptr fr.arena.xp))
    (h9 : lookupName env "%9" = some (.ptr fr.xcount))
    (h13 : lookupName env "%13" = some (.ptr fr.carry))
    (h14 : lookupName env "%14" = some (.ptr fr.masks))
    (h15 : lookupName env "%15" = some (.ptr fr.xcarry))
    (h74 : lookupName env "%74" = some (.ptr (fr.masks + 8)))
    (h75 : lookupName env "%75" = some (.ptr (fr.masks + 16)))
    (h76 : lookupName env "%76" = some (.ptr (fr.masks + 24)))
    (h77 : lookupName env "%77" = some (.ptr (fr.masks + 32)))
    (h78 : lookupName env "%78" = some (.ptr (fr.masks + 40)))
    (h16 : lookupName env "%16" = some (.ptr fr.entw))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))) :
    StageLoopHead bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
      0 0 0 0 false (gGateMem bs fr mem) env := by
  refine ⟨Nat.zero_le _, g_win_padded bs fr mem hpre hsep hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h79, h70, h60, h64, h9, h13, h14, h15, h74, h75, h76, h77, h78, h16, h1⟩
  · rw [g_kEntryPrefix_zero]
    rfl
  · rw [g_kEscapePrefix_zero]
    rfl
  · exact g_xcount_zero bs fr mem hpre hsep hbase
  · exact g_hasBytes_xp bs fr mem hpre hbase
  · rw [g_kCarrySlot_zero]
    exact g_carry_zero bs fr mem hsep
  · exact g_carryPair_zero bs fr mem (g_xcarry_zero bs fr mem hsep)
  · exact (g_kQuotePrefix_zero bs).symm
  · exact (g_stage1PrevS_zero bs).symm

/-! ### The gate's four accepted arms -/

private def gB0 (bs : List UInt8) : BitVec 8 := BitVec.ofNat 8 (bs.getD 0 0).toNat

private def gB1 (bs : List UInt8) : BitVec 8 := BitVec.ofNat 8 (bs.getD 1 0).toNat

private def gB2 (bs : List UInt8) : BitVec 8 := BitVec.ofNat 8 (bs.getD 2 0).toNat

private theorem gB0_toNat (bs : List UInt8) : (gB0 bs).toNat = (bs.getD 0 0).toNat := by
  unfold gB0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

private theorem gB1_toNat (bs : List UInt8) : (gB1 bs).toNat = (bs.getD 1 0).toNat := by
  unfold gB1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

private theorem gB2_toNat (bs : List UInt8) : (gB2 bs).toNat = (bs.getD 2 0).toNat := by
  unfold gB2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

private theorem g_evalICmp_eq_one {w : Nat} {a b : BitVec w} (h : evalICmp .eq a b = 1) : a = b := by
  by_contra hne
  have h0 : evalICmp .eq a b = 0 := by
    unfold evalICmp
    rw [show decide (a = b) = false from by rw [decide_eq_false_iff_not]; exact hne]
    rfl
  rw [h0] at h
  exact absurd h (by decide)

private theorem g_evalICmp_eq_zero {w : Nat} {a b : BitVec w} (h : evalICmp .eq a b = 0) : a ≠ b := by
  intro hab
  have h1 : evalICmp .eq a b = 1 := by
    unfold evalICmp
    rw [show decide (a = b) = true from by rw [decide_eq_true_iff]; exact hab]
    rfl
  rw [h1] at h
  exact absurd h (by decide)

private theorem g_getElem?_getD0 {bs : List UInt8} (h : 0 < bs.length) :
    bs[0]? = some (bs.getD 0 0) := by
  cases bs with
  | nil => simp at h
  | cons b rest => rfl

private def gE0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  gEntryCells bs fr fr.alloc ++ gEntryEnv bs fr

private def gS1 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gEntryOut bs fr mem) (gE0 bs fr) "27" "entry"

private def gS27z {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS1 bs fr mem) (("%28", .int 1 0) :: gE0 bs fr) "41" "27"

private def gS27o {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS1 bs fr mem) (("%28", .int 1 1) :: gE0 bs fr) "29" "27"

private def gPreC29 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%31", .int 1 1) :: ("%30", .int 8 (gB0 bs)) :: ("%28", .int 1 1) :: gE0 bs fr

private def gS29z {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS27o bs fr mem) (("%31", .int 1 0) :: ("%30", .int 8 (gB0 bs)) ::
    ("%28", .int 1 1) :: gE0 bs fr) "41" "29"

private def gS29o {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS27o bs fr mem) (gPreC29 bs fr) "32" "29"

private def gPreD35 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%35", .int 1 1) :: ("%34", .int 8 (gB1 bs)) :: ("%33", .ptr (fr.data + 1)) :: gPreC29 bs fr

private def gS32z {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS29o bs fr mem) (("%35", .int 1 0) :: ("%34", .int 8 (gB1 bs)) ::
    ("%33", .ptr (fr.data + 1)) :: gPreC29 bs fr) "41" "32"

private def gS32o {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS29o bs fr mem) (gPreD35 bs fr) "36" "32"

private def gS36z {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : State :=
  gJ (gS32o bs fr mem) (("%39", .int 1 0) :: ("%38", .int 8 (gB2 bs)) ::
    ("%37", .ptr (fr.data + 2)) :: gPreD35 bs fr) "41" "36"

private def gTail41 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  gJ s (gCells41 bs fr ++ s.env) "56" "41"

private def gTail56 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  gJ { s with mem := gMem56 bs fr s.mem } (gCells56 bs fr ++ s.env) "73" "56"

private def gTail73 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (s : State) : State :=
  gJ s (gCells73 bs fr fr.masks (g43 bs) ++ s.env) "80" "73"

private def gEnvA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Env :=
  (gTail73 bs fr (gTail56 bs fr (gTail41 bs fr (gS27z bs fr mem)))).env

private def gEnvB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Env :=
  (gTail73 bs fr (gTail56 bs fr (gTail41 bs fr (gS29z bs fr mem)))).env

private def gEnvC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Env :=
  (gTail73 bs fr (gTail56 bs fr (gTail41 bs fr (gS32z bs fr mem)))).env

private def gEnvD {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) : Env :=
  (gTail73 bs fr (gTail56 bs fr (gTail41 bs fr (gS36z bs fr mem)))).env

private def gEnvAt {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (x : Env) : Env :=
  gCells73 bs fr fr.masks (g43 bs) ++ (gCells56 bs fr ++ (gCells41 bs fr ++ x))

private def gXA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%28", .int 1 0) :: gE0 bs fr

private def gXB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%31", .int 1 0) :: ("%30", .int 8 (gB0 bs)) :: ("%28", .int 1 1) :: gE0 bs fr

private def gXC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%35", .int 1 0) :: ("%34", .int 8 (gB1 bs)) :: ("%33", .ptr (fr.data + 1)) :: gPreC29 bs fr

private def gXD {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) : Env :=
  ("%39", .int 1 0) :: ("%38", .int 8 (gB2 bs)) :: ("%37", .ptr (fr.data + 2)) :: gPreD35 bs fr
local macro "g_lkG" : tactic => `(tactic|
  (simp only [gE0, gXA, gXB, gXC, gXD, gPreC29, gPreD35]
   g_strip
   (first | (rw [lookupName_cons_self]; rfl) | rw [lookupName_cons_self])))

local macro "g_lkE" : tactic => `(tactic|
  (simp only [gE0, gXA, gXB, gXC, gXD, gPreC29, gPreD35]
   g_strip
   (first | (rw [lookupName_cons_self]; rfl) | exact g_env_lk0 _ _ | exact g_env_lk1 _ _)))

local macro "g_lkH" : tactic => `(tactic|
  (simp only [gEnvAt, gXA, gXB, gXC, gXD, gPreC29, gPreD35, gE0]
   g_strip
   rw [lookupName_cons_self]))

private theorem g_load0 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hpos : 0 < bs.length) :
    readBytes (gEntryMem fr mem) fr.data 1 = some (natToBytes (gB0 bs).toNat 1) := by
  rw [gB0_toNat]
  apply g_readBytes_one_of_readByte
  show readByte (gEntryMem fr mem) (fr.data + 0) = some (bs.getD 0 0)
  rw [Nat.add_zero]
  exact LeanLLVM.readByte_of_readBytes (k := 0) (g_entryMem_data fr mem hpre) (by omega)

private theorem g_load1 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (h3 : 3 ≤ bs.length) :
    readBytes (gEntryMem fr mem) (fr.data + 1) 1 = some (natToBytes (gB1 bs).toNat 1) := by
  rw [gB1_toNat]
  apply g_readBytes_one_of_readByte
  show readByte (gEntryMem fr mem) (fr.data + 1 + 0) = some (bs.getD 1 0)
  rw [Nat.add_zero]
  exact LeanLLVM.readByte_of_readBytes (k := 1) (g_entryMem_data fr mem hpre) (by omega)

private theorem g_load2 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (h3 : 3 ≤ bs.length) :
    readBytes (gEntryMem fr mem) (fr.data + 2) 1 = some (natToBytes (gB2 bs).toNat 1) := by
  rw [gB2_toNat]
  apply g_readBytes_one_of_readByte
  show readByte (gEntryMem fr mem) (fr.data + 2 + 0) = some (bs.getD 2 0)
  rw [Nat.add_zero]
  exact LeanLLVM.readByte_of_readBytes (k := 2) (g_entryMem_data fr mem hpre) (by omega)

private theorem g_alloca16_sum {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    fr.alloc + 8 + 72 + 24 + 16 + 24 + 48 + 16 = fr.entw := by
  unfold StageFrame.entw
  omega

private theorem g_gate_armCD_early {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) (hpos : 0 < bs.length) (hpre : StagePre fr mem)
    (h3 : 3 ≤ bs.length)
    (h27o : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (h31 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 1) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      .jump ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ ∧
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ =
      .jump ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
        "29", some "27"⟩ ∧
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
          "29", some "27"⟩ =
      .jump ⟨gPreC29 bs fr, gEntryMem fr mem, fr.alloc + 296, "32", some "29"⟩ := by
  have hE : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      .jump ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ := by
    rw [g_gateEntry_step bs fr mem hmax hn hmaxlt, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h27 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ =
      .jump ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
        "29", some "27"⟩ := by
    have h := g_gate27_step_one (stageCalls fr.base fr.arena.win) (gE0 bs fr)
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩
      (BitVec.ofNat 64 bs.length) rfl (by
        show lookupName (gE0 bs fr) "%1" = _
        g_lkE) h27o
    rw [step_stateAt (s := ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
      "27", some "entry"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h29 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
        "29", some "27"⟩ =
      .jump ⟨gPreC29 bs fr, gEntryMem fr mem, fr.alloc + 296, "32", some "29"⟩ := by
    have h := g_gate29_step_one bs fr (("%28", .int 1 1) :: gE0 bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "29" (some "27") fr.data (gB0 bs) rfl
      (by show lookupName (("%28", .int 1 1) :: gE0 bs fr) "%0" = _; g_lkE)
      (by
        show readBytes (gEntryMem fr mem) fr.data 1 = some (natToBytes (gB0 bs).toNat 1)
        exact g_load0 bs fr mem hpre hpos)
      h31
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gPreC29]
  exact ⟨hE, h27, h29⟩

private theorem g_gate_armD_mid {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem) (h3 : 3 ≤ bs.length)
    (h35 : evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69)) = 1)
    (h39 : evalICmp .eq (gB2 bs) (BitVec.ofInt 8 (-65)) = 0) :
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨gPreC29 bs fr, gEntryMem fr mem, fr.alloc + 296, "32", some "29"⟩ =
      .jump ⟨gPreD35 bs fr, gEntryMem fr mem, fr.alloc + 296, "36", some "32"⟩ ∧
    LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
        ⟨gPreD35 bs fr, gEntryMem fr mem, fr.alloc + 296, "36", some "32"⟩ =
      .jump ⟨gXD bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "36"⟩ := by
  have h32 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gPreC29 bs fr, gEntryMem fr mem, fr.alloc + 296, "32", some "29"⟩ =
      .jump ⟨gPreD35 bs fr, gEntryMem fr mem, fr.alloc + 296, "36", some "32"⟩ := by
    have h := g_gate32_step_one_components bs fr (gPreC29 bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "32" (some "29") fr.data (gB1 bs) rfl
      (by
        show lookupName (gPreC29 bs fr) "%0" = _
        simp only [gPreC29]
        g_lkE)
      (by
        show readBytes (gEntryMem fr mem) (fr.data + 1) 1 = some (natToBytes (gB1 bs).toNat 1)
        exact g_load1 bs fr mem hpre h3)
      h35
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gPreD35]
  have h36 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gPreD35 bs fr, gEntryMem fr mem, fr.alloc + 296, "36", some "32"⟩ =
      .jump ⟨gXD bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "36"⟩ := by
    have h := g_gate36_step_zero_components bs fr (gPreD35 bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "36" (some "32") fr.data (gB2 bs) rfl
      (by
        show lookupName (gPreD35 bs fr) "%0" = _
        simp only [gPreD35]
        g_lkE)
      (by
        show readBytes (gEntryMem fr mem) (fr.data + 2) 1 = some (natToBytes (gB2 bs).toNat 1)
        exact g_load2 bs fr mem hpre h3)
      h39
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gXD]
  exact ⟨h32, h36⟩

/-- The three zero prefix bytes and the padded document, read as one window at
`fr.arena.win - 3`: the gate's `memset` and `memcpy` staged them at
`fr.arena.window = fr.arena.win - 3` (`gMem3`), and the frame's later writes are
apart from that region. -/
private theorem g_window_prefix {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) (hpre : StagePre fr mem)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    readBytes (gGateMem bs fr mem) (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
      = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAbase, -⟩ := hpre'
  have hwin : fr.arena.win - 3 = fr.arena.window := by
    rw [fr.arena.hWin]; omega
  have hxca : RegionsApart fr.arena.window 3 fr.xcarry 16 := by
    simp only [RegionsApart, StageFrame.xcarry]
    rcases hAbase with h | h
    · right
      have hw := s_window_lo fr.arena
      omega
    · left
      have hwe := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega
  have hca : RegionsApart fr.arena.window 3 fr.carry 24 := by
    simp only [RegionsApart, StageFrame.carry]
    rcases hAbase with h | h
    · right
      have hw := s_window_lo fr.arena
      omega
    · left
      have hwe := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega
  have hwinbs : RegionsApart fr.arena.window 3 fr.arena.win bs.length := by
    simp only [RegionsApart, fr.arena.hWin]; omega
  have hwin3 : RegionsApart fr.arena.window 3 (fr.arena.win + bs.length) 128 := by
    simp only [RegionsApart, fr.arena.hWin]; omega
  have hp3 : readBytes (gGateMem bs fr mem) fr.arena.window 3
      = some (List.replicate 3 0) := by
    unfold gGateMem gMem56 gMem3
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _
        (by simpa only [RegionsApart, List.length_replicate] using hca),
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _
        (by simpa only [RegionsApart, List.length_replicate] using hxca),
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _
        (by simpa only [RegionsApart, List.length_replicate] using hwinbs),
      LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ _ _ _
        (by simpa only [RegionsApart, List.length_replicate] using hwin3)]
    exact LeanLLVM.readBytes_writeBytes_same _ _
  have hp3' : readBytes (gGateMem bs fr mem) (fr.arena.win - 3) 3
      = some (List.replicate 3 0) := by
    rwa [hwin]
  have hw : readBytes (gGateMem bs fr mem) fr.arena.win (64 * blocksOf bs.length)
      = some (padded bs) := g_win_padded bs fr mem hpre hsep hn
  have hcomb := LeanLLVM.Refinement.JsonEntrySteps.readBytes_append
    (gGateMem bs fr mem) 3 (fr.arena.win - 3) (List.replicate 3 0)
    (64 * blocksOf bs.length) (padded bs) hp3'
    (by rw [show fr.arena.win - 3 + 3 = fr.arena.win from by have hw3 := fr.arena.hWin; omega]; exact hw)
  simpa [LeanLLVM.Refinement.JsonUtf8IR.utf8Window, padded, List.append_assoc] using hcomb

/-- The `%69` cell at the accepted gate head: block `56`'s `inttoptr` of the
window base, read past the cells block `73` binds. -/
private theorem g_env69 {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (x : Env) (hbase : fr.base + arenaBytes bs < 2 ^ 64) (hn : bs.length ≤ 2 ^ 30 - 1) :
    lookupName (gEnvAt bs fr x) "%69" = some (.ptr fr.arena.window) := by
  simp only [gEnvAt, gCells73, gCells73B, gCells73A, gCells56, gCells41, cells,
    List.cons_append, List.nil_append, lookupName]
  rw [if_neg (by decide : ¬ ("%79" = "%69")),
      if_neg (by decide : ¬ ("%78" = "%69")),
      if_neg (by decide : ¬ ("%77" = "%69")),
      if_neg (by decide : ¬ ("%76" = "%69")),
      if_neg (by decide : ¬ ("%75" = "%69")),
      if_neg (by decide : ¬ ("%74" = "%69")),
      if_neg (by decide : ¬ ("%72" = "%69")),
      if_neg (by decide : ¬ ("%71" = "%69")),
      if_neg (by decide : ¬ ("%70" = "%69")),
      if_pos trivial]
  rw [g68_toNat bs fr hbase hn]

private theorem g_gate_armA {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) (hpos : 0 < bs.length) (hpre : StagePre fr mem)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (h3 : ¬ 3 ≤ bs.length) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  have hz : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 0 := by
    apply g_ugt_zero
    rw [g_ofNat_toNat (g_lt64 hn), show (BitVec.ofInt 64 2).toNat = 2 from by decide]
    omega
  have hread : readBytes (gEntryMem fr mem) fr.data bs.length = some bs :=
    g_entryMem_data fr mem hpre
  have hdw : RegionsApart fr.data bs.length fr.arena.window 3 :=
    g_data_apart bs fr mem hpre (s_window_lo fr.arena) (by
      have h := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega)
  have hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128 :=
    g_data_apart bs fr mem hpre (by have h := s_win_lo fr.arena; omega) (g_win_plus fr.arena)
  have hE : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      .jump ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ := by
    rw [g_gateEntry_step bs fr mem hmax hn hmaxlt, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h27 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ =
      .jump ⟨gXA bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "27"⟩ := by
    have h := g_gate27_step_zero (stageCalls fr.base fr.arena.win) (gE0 bs fr)
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩
      (BitVec.ofNat 64 bs.length) rfl (by
        show lookupName (gE0 bs fr) "%1" = _
        g_lkE) hz
    rw [step_stateAt (s := ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
      "27", some "entry"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gXA]
  have h41 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gXA bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "27"⟩ =
      .jump ⟨gCells41 bs fr ++ gXA bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ := by
    have h := g_gate41_step bs fr (gXA bs fr)
      ⟨gXA bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "27"⟩ rfl (by
        show lookupName (gXA bs fr) "%1" = _
        g_lkE) hbase0
    rw [step_stateAt (s := ⟨gXA bs fr, gEntryMem fr mem, fr.alloc + 296,
      "41", some "27"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h56 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells41 bs fr ++ gXA bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ =
      .jump ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ := by
    have h := g_gate56_step bs fr (gCells41 bs fr ++ gXA bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "56" (some "41") rfl
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%53" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%45" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%46" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%47" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%1" = _; g_lkE)
      (by show lookupName (gCells41 bs fr ++ gXA bs fr) "%0" = _; g_lkE)
      (by
        show lookupName (gCells41 bs fr ++ gXA bs fr) "%13" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXA bs fr) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXA bs fr) "%15" = _
        g_lkG)
      hbase hn hpos hread hdw hdn
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h73 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ =
      .jump ⟨gEnvAt bs fr (gXA bs fr), gGateMem bs fr mem, fr.alloc + 296,
        "80", some "73"⟩ := by
    have h := g_gate73_step bs fr (gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr))
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩
      fr.masks (g43 bs) rfl
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr)) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr)) "%43" = _
        g_lkG)
    rw [step_stateAt (s := ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXA bs fr),
      gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gEnvAt, gGateMem]
  refine ⟨gGateMem bs fr mem, gEnvAt bs fr (gXA bs fr), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine g_gate_head bs fr mem (gEnvAt bs fr (gXA bs fr)) hn hpos hpre hsep hbase0 hbase
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%79" = _
      g_lkH
      rw [g43_toNat hn, show (BitVec.ofInt 64 1).toNat = 1 from by decide]
      by_cases hle : blocksOf bs.length ≤ 1
      · have hb1 : blocksOf bs.length = 1 := by
          have hp : 1 ≤ blocksOf bs.length := by
            unfold blocksOf
            exact Nat.div_pos (by omega) (by decide)
          omega
        rw [if_pos hle, hb1]
        rfl
      · rw [if_neg hle, g43_eq hn]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%70" = _
      g_lkH
      rw [g70n_eq bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%60" = _
      g_lkH
      rw [g59_toNat bs fr hbase]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%64" = _
      g_lkH
      rw [g63_toNat bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%9" = _
      g_lkH
      rfl
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%13" = _
      g_lkH
      rw [g_alloca13_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%14" = _
      g_lkH
      rw [g_alloca14_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%15" = _
      g_lkH
      rw [g_alloca15_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%74" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat = 8 from by decide]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%75" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat = 16 from by decide]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%76" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat = 24 from by decide]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%77" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat = 32 from by decide]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%78" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat = 40 from by decide]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%16" = _
      g_lkH
      rw [g_alloca16_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXA bs fr)) "%1" = _
      simp only [gEnvAt, gXA, gE0]
      g_strip
      exact g_env_lk1 bs fr
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%0" = _
    simp only [gEnvAt, gXA, gE0]
    g_strip
    exact g_env_lk0 bs fr
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%47" = _
    g_lkH
    rw [g47_eq hn]
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%67" = _
    g_lkH
    rw [g66_toNat bs fr hbase hn]
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%11" = _
    simp only [gEnvAt, gXA, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%17" = _
    simp only [gEnvAt, gXA, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%12" = _
    simp only [gEnvAt, gXA, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXA bs fr)) "%10" = _
    simp only [gEnvAt, gXA, gE0]
    g_strip
    rw [lookupName_cons_self]
    rfl
  · exact g_env69 bs fr _ hbase hn
  · exact g_window_prefix bs fr mem hpre hsep hn hbase
  · exact gGateMem_frame bs fr mem
  · refine ⟨Path.step trivial hE (Path.step trivial h27 (Path.step trivial h41
      (Path.step trivial h56 (Path.step trivial h73 (Path.nil _))))), ?_⟩
    simp [Path.length, stageGateBudget]

private theorem g_gate_armB {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) (hpos : 0 < bs.length) (hpre : StagePre fr mem)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (h3 : 3 ≤ bs.length)
    (h27o : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (h31 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 0) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  have hread : readBytes (gEntryMem fr mem) fr.data bs.length = some bs :=
    g_entryMem_data fr mem hpre
  have hdw : RegionsApart fr.data bs.length fr.arena.window 3 :=
    g_data_apart bs fr mem hpre (s_window_lo fr.arena) (by
      have h := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega)
  have hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128 :=
    g_data_apart bs fr mem hpre (by have h := s_win_lo fr.arena; omega) (g_win_plus fr.arena)
  have hE : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (EntryState tapeStagingFunction fr.args mem fr.alloc) =
      .jump ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ := by
    rw [g_gateEntry_step bs fr mem hmax hn hmaxlt, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h27 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩ =
      .jump ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
        "29", some "27"⟩ := by
    have h := g_gate27_step_one (stageCalls fr.base fr.arena.win) (gE0 bs fr)
      ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296, "27", some "entry"⟩
      (BitVec.ofNat 64 bs.length) rfl (by
        show lookupName (gE0 bs fr) "%1" = _
        g_lkE) h27o
    rw [step_stateAt (s := ⟨gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
      "27", some "entry"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h29 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨("%28", .int 1 1) :: gE0 bs fr, gEntryMem fr mem, fr.alloc + 296,
        "29", some "27"⟩ =
      .jump ⟨gXB bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "29"⟩ := by
    have h := g_gate29_step_zero bs fr (("%28", .int 1 1) :: gE0 bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "29" (some "27") fr.data (gB0 bs) rfl
      (by show lookupName (("%28", .int 1 1) :: gE0 bs fr) "%0" = _; g_lkE)
      (by
        show readBytes (gEntryMem fr mem) fr.data 1 = some (natToBytes (gB0 bs).toNat 1)
        exact g_load0 bs fr mem hpre hpos)
      h31
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gXB]
  have h41 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gXB bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "29"⟩ =
      .jump ⟨gCells41 bs fr ++ gXB bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ := by
    have h := g_gate41_step bs fr (gXB bs fr)
      ⟨gXB bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "29"⟩ rfl (by
        show lookupName (gXB bs fr) "%1" = _
        g_lkE) hbase0
    rw [step_stateAt (s := ⟨gXB bs fr, gEntryMem fr mem, fr.alloc + 296,
      "41", some "29"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h56 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells41 bs fr ++ gXB bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ =
      .jump ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ := by
    have h := g_gate56_step bs fr (gCells41 bs fr ++ gXB bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "56" (some "41") rfl
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%53" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%45" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%46" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%47" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%1" = _; g_lkE)
      (by show lookupName (gCells41 bs fr ++ gXB bs fr) "%0" = _; g_lkE)
      (by
        show lookupName (gCells41 bs fr ++ gXB bs fr) "%13" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXB bs fr) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXB bs fr) "%15" = _
        g_lkG)
      hbase hn hpos hread hdw hdn
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h73 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ =
      .jump ⟨gEnvAt bs fr (gXB bs fr), gGateMem bs fr mem, fr.alloc + 296,
        "80", some "73"⟩ := by
    have h := g_gate73_step bs fr (gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr))
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩
      fr.masks (g43 bs) rfl
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr)) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr)) "%43" = _
        g_lkG)
    rw [step_stateAt (s := ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXB bs fr),
      gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gEnvAt, gGateMem]
  refine ⟨gGateMem bs fr mem, gEnvAt bs fr (gXB bs fr), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine g_gate_head bs fr mem (gEnvAt bs fr (gXB bs fr)) hn hpos hpre hsep hbase0 hbase
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%79" = _
      g_lkH
      rw [g43_toNat hn, show (BitVec.ofInt 64 1).toNat = 1 from by decide]
      by_cases hle : blocksOf bs.length ≤ 1
      · have hb1 : blocksOf bs.length = 1 := by
          have hp : 1 ≤ blocksOf bs.length := by
            unfold blocksOf
            exact Nat.div_pos (by omega) (by decide)
          omega
        rw [if_pos hle, hb1]
        rfl
      · rw [if_neg hle, g43_eq hn]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%70" = _
      g_lkH
      rw [g70n_eq bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%60" = _
      g_lkH
      rw [g59_toNat bs fr hbase]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%64" = _
      g_lkH
      rw [g63_toNat bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%9" = _
      g_lkH
      rfl
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%13" = _
      g_lkH
      rw [g_alloca13_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%14" = _
      g_lkH
      rw [g_alloca14_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%15" = _
      g_lkH
      rw [g_alloca15_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%74" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat = 8 from by decide]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%75" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat = 16 from by decide]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%76" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat = 24 from by decide]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%77" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat = 32 from by decide]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%78" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat = 40 from by decide]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%16" = _
      g_lkH
      rw [g_alloca16_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXB bs fr)) "%1" = _
      simp only [gEnvAt, gXB, gE0]
      g_strip
      exact g_env_lk1 bs fr
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%0" = _
    simp only [gEnvAt, gXB, gE0]
    g_strip
    exact g_env_lk0 bs fr
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%47" = _
    g_lkH
    rw [g47_eq hn]
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%67" = _
    g_lkH
    rw [g66_toNat bs fr hbase hn]
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%11" = _
    simp only [gEnvAt, gXB, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%17" = _
    simp only [gEnvAt, gXB, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%12" = _
    simp only [gEnvAt, gXB, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXB bs fr)) "%10" = _
    simp only [gEnvAt, gXB, gE0]
    g_strip
    rw [lookupName_cons_self]
    rfl
  · exact g_env69 bs fr _ hbase hn
  · exact g_window_prefix bs fr mem hpre hsep hn hbase
  · exact gGateMem_frame bs fr mem
  · refine ⟨Path.step trivial hE (Path.step trivial h27 (Path.step trivial h29
      (Path.step trivial h41 (Path.step trivial h56 (Path.step trivial h73 (Path.nil _)))))), ?_⟩
    simp [Path.length, stageGateBudget]

private theorem g_gate_armC {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) (hpos : 0 < bs.length) (hpre : StagePre fr mem)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (h3 : 3 ≤ bs.length)
    (h27o : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (h31 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 1)
    (h35 : evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69)) = 0) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  have hread : readBytes (gEntryMem fr mem) fr.data bs.length = some bs :=
    g_entryMem_data fr mem hpre
  have hdw : RegionsApart fr.data bs.length fr.arena.window 3 :=
    g_data_apart bs fr mem hpre (s_window_lo fr.arena) (by
      have h := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega)
  have hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128 :=
    g_data_apart bs fr mem hpre (by have h := s_win_lo fr.arena; omega) (g_win_plus fr.arena)
  obtain ⟨hE, h27, h29⟩ :=
    g_gate_armCD_early bs fr mem hmax hn hmaxlt hpos hpre h3 h27o h31
  have h32 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gPreC29 bs fr, gEntryMem fr mem, fr.alloc + 296, "32", some "29"⟩ =
      .jump ⟨gXC bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "32"⟩ := by
    have h := g_gate32_step_zero_components bs fr (gPreC29 bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "32" (some "29") fr.data (gB1 bs) rfl
      (by
        show lookupName (gPreC29 bs fr) "%0" = _
        simp only [gPreC29]
        g_lkE)
      (by
        show readBytes (gEntryMem fr mem) (fr.data + 1) 1 = some (natToBytes (gB1 bs).toNat 1)
        exact g_load1 bs fr mem hpre h3)
      h35
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gXC]
  have h41 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gXC bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "32"⟩ =
      .jump ⟨gCells41 bs fr ++ gXC bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ := by
    have h := g_gate41_step bs fr (gXC bs fr)
      ⟨gXC bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "32"⟩ rfl (by
        show lookupName (gXC bs fr) "%1" = _
        g_lkE) hbase0
    rw [step_stateAt (s := ⟨gXC bs fr, gEntryMem fr mem, fr.alloc + 296,
      "41", some "32"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h56 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells41 bs fr ++ gXC bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ =
      .jump ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ := by
    have h := g_gate56_step bs fr (gCells41 bs fr ++ gXC bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "56" (some "41") rfl
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%53" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%45" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%46" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%47" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%1" = _; g_lkE)
      (by show lookupName (gCells41 bs fr ++ gXC bs fr) "%0" = _; g_lkE)
      (by
        show lookupName (gCells41 bs fr ++ gXC bs fr) "%13" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXC bs fr) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXC bs fr) "%15" = _
        g_lkG)
      hbase hn hpos hread hdw hdn
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h73 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ =
      .jump ⟨gEnvAt bs fr (gXC bs fr), gGateMem bs fr mem, fr.alloc + 296,
        "80", some "73"⟩ := by
    have h := g_gate73_step bs fr (gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr))
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩
      fr.masks (g43 bs) rfl
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr)) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr)) "%43" = _
        g_lkG)
    rw [step_stateAt (s := ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXC bs fr),
      gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gEnvAt, gGateMem]
  refine ⟨gGateMem bs fr mem, gEnvAt bs fr (gXC bs fr), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine g_gate_head bs fr mem (gEnvAt bs fr (gXC bs fr)) hn hpos hpre hsep hbase0 hbase
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%79" = _
      g_lkH
      rw [g43_toNat hn, show (BitVec.ofInt 64 1).toNat = 1 from by decide]
      by_cases hle : blocksOf bs.length ≤ 1
      · have hb1 : blocksOf bs.length = 1 := by
          have hp : 1 ≤ blocksOf bs.length := by
            unfold blocksOf
            exact Nat.div_pos (by omega) (by decide)
          omega
        rw [if_pos hle, hb1]
        rfl
      · rw [if_neg hle, g43_eq hn]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%70" = _
      g_lkH
      rw [g70n_eq bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%60" = _
      g_lkH
      rw [g59_toNat bs fr hbase]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%64" = _
      g_lkH
      rw [g63_toNat bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%9" = _
      g_lkH
      rfl
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%13" = _
      g_lkH
      rw [g_alloca13_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%14" = _
      g_lkH
      rw [g_alloca14_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%15" = _
      g_lkH
      rw [g_alloca15_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%74" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat = 8 from by decide]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%75" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat = 16 from by decide]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%76" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat = 24 from by decide]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%77" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat = 32 from by decide]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%78" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat = 40 from by decide]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%16" = _
      g_lkH
      rw [g_alloca16_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXC bs fr)) "%1" = _
      simp only [gEnvAt, gXC, gPreC29, gE0]
      g_strip
      exact g_env_lk1 bs fr
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%0" = _
    simp only [gEnvAt, gXC, gPreC29, gE0]
    g_strip
    exact g_env_lk0 bs fr
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%47" = _
    g_lkH
    rw [g47_eq hn]
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%67" = _
    g_lkH
    rw [g66_toNat bs fr hbase hn]
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%11" = _
    simp only [gEnvAt, gXC, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%17" = _
    simp only [gEnvAt, gXC, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%12" = _
    simp only [gEnvAt, gXC, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXC bs fr)) "%10" = _
    simp only [gEnvAt, gXC, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
    rfl
  · exact g_env69 bs fr _ hbase hn
  · exact g_window_prefix bs fr mem hpre hsep hn hbase
  · exact gGateMem_frame bs fr mem
  · refine ⟨Path.step trivial hE (Path.step trivial h27 (Path.step trivial h29
      (Path.step trivial h32 (Path.step trivial h41 (Path.step trivial h56
        (Path.step trivial h73 (Path.nil _))))))), ?_⟩
    simp [Path.length, stageGateBudget]

private theorem g_gate_armD {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem)
    (hmax : bs.length ≤ l.maxInput) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmaxlt : l.maxInput < 2 ^ 64) (hpos : 0 < bs.length) (hpre : StagePre fr mem)
    (hbase0 : 0 < fr.base) (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (h3 : 3 ≤ bs.length)
    (h27o : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1)
    (h31 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 1)
    (h35 : evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69)) = 1)
    (h39 : evalICmp .eq (gB2 bs) (BitVec.ofInt 8 (-65)) = 0) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  have hread : readBytes (gEntryMem fr mem) fr.data bs.length = some bs :=
    g_entryMem_data fr mem hpre
  have hdw : RegionsApart fr.data bs.length fr.arena.window 3 :=
    g_data_apart bs fr mem hpre (s_window_lo fr.arena) (by
      have h := s_win_end fr.arena
      have hw := fr.arena.hWin
      omega)
  have hdn : RegionsApart fr.data bs.length (fr.arena.win + bs.length) 128 :=
    g_data_apart bs fr mem hpre (by have h := s_win_lo fr.arena; omega) (g_win_plus fr.arena)
  obtain ⟨hE, h27, h29⟩ :=
    g_gate_armCD_early bs fr mem hmax hn hmaxlt hpos hpre h3 h27o h31
  obtain ⟨h32, h36⟩ :=
    g_gate_armD_mid bs fr mem hpre h3 h35 h39
  have h41 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gXD bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "36"⟩ =
      .jump ⟨gCells41 bs fr ++ gXD bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ := by
    have h := g_gate41_step bs fr (gXD bs fr)
      ⟨gXD bs fr, gEntryMem fr mem, fr.alloc + 296, "41", some "36"⟩ rfl (by
        show lookupName (gXD bs fr) "%1" = _
        g_lkE) hbase0
    rw [step_stateAt (s := ⟨gXD bs fr, gEntryMem fr mem, fr.alloc + 296,
      "41", some "36"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h56 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells41 bs fr ++ gXD bs fr, gEntryMem fr mem, fr.alloc + 296,
        "56", some "41"⟩ =
      .jump ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ := by
    have h := g_gate56_step bs fr (gCells41 bs fr ++ gXD bs fr) (gEntryMem fr mem)
      (fr.alloc + 296) "56" (some "41") rfl
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%53" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%45" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%46" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%47" = _; g_lkG)
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%1" = _; g_lkE)
      (by show lookupName (gCells41 bs fr ++ gXD bs fr) "%0" = _; g_lkE)
      (by
        show lookupName (gCells41 bs fr ++ gXD bs fr) "%13" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXD bs fr) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells41 bs fr ++ gXD bs fr) "%15" = _
        g_lkG)
      hbase hn hpos hread hdw hdn
    rw [h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0]
  have h73 : LeanLLVM.step (stageCalls fr.base fr.arena.win) tapeStagingFunction
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩ =
      .jump ⟨gEnvAt bs fr (gXD bs fr), gGateMem bs fr mem, fr.alloc + 296,
        "80", some "73"⟩ := by
    have h := g_gate73_step bs fr (gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr))
      ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr),
        gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩
      fr.masks (g43 bs) rfl
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr)) "%14" = _
        g_lkG)
      (by
        show lookupName (gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr)) "%43" = _
        g_lkG)
    rw [step_stateAt (s := ⟨gCells56 bs fr ++ (gCells41 bs fr ++ gXD bs fr),
      gMem56 bs fr (gEntryMem fr mem), fr.alloc + 296, "73", some "56"⟩) h, gJump_eq]
    simp only [gJump, gJ, gEntryOut, gE0, gEnvAt, gGateMem]
  refine ⟨gGateMem bs fr mem, gEnvAt bs fr (gXD bs fr), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine g_gate_head bs fr mem (gEnvAt bs fr (gXD bs fr)) hn hpos hpre hsep hbase0 hbase
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%79" = _
      g_lkH
      rw [g43_toNat hn, show (BitVec.ofInt 64 1).toNat = 1 from by decide]
      by_cases hle : blocksOf bs.length ≤ 1
      · have hb1 : blocksOf bs.length = 1 := by
          have hp : 1 ≤ blocksOf bs.length := by
            unfold blocksOf
            exact Nat.div_pos (by omega) (by decide)
          omega
        rw [if_pos hle, hb1]
        rfl
      · rw [if_neg hle, g43_eq hn]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%70" = _
      g_lkH
      rw [g70n_eq bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%60" = _
      g_lkH
      rw [g59_toNat bs fr hbase]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%64" = _
      g_lkH
      rw [g63_toNat bs fr hbase hn]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%9" = _
      g_lkH
      rfl
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%13" = _
      g_lkH
      rw [g_alloca13_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%14" = _
      g_lkH
      rw [g_alloca14_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%15" = _
      g_lkH
      rw [g_alloca15_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%74" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 8)).toNat = 8 from by decide]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%75" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 16)).toNat = 16 from by decide]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%76" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 24)).toNat = 24 from by decide]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%77" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 32)).toNat = 32 from by decide]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%78" = _
      g_lkH
      rw [show (BitVec.signExtend 64 (BitVec.ofInt 64 40)).toNat = 40 from by decide]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%16" = _
      g_lkH
      rw [g_alloca16_sum bs fr]
    · show lookupName (gEnvAt bs fr (gXD bs fr)) "%1" = _
      simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
      g_strip
      exact g_env_lk1 bs fr
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%0" = _
    simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
    g_strip
    exact g_env_lk0 bs fr
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%47" = _
    g_lkH
    rw [g47_eq hn]
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%67" = _
    g_lkH
    rw [g66_toNat bs fr hbase hn]
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%11" = _
    simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%17" = _
    simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%12" = _
    simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
  · show lookupName (gEnvAt bs fr (gXD bs fr)) "%10" = _
    simp only [gEnvAt, gXD, gPreD35, gPreC29, gE0]
    g_strip
    rw [lookupName_cons_self]
    rfl
  · exact g_env69 bs fr _ hbase hn
  · exact g_window_prefix bs fr mem hpre hsep hn hbase
  · exact gGateMem_frame bs fr mem
  · refine ⟨Path.step trivial hE (Path.step trivial h27 (Path.step trivial h29
      (Path.step trivial h32 (Path.step trivial h36 (Path.step trivial h41
        (Path.step trivial h56 (Path.step trivial h73 (Path.nil _)))))))), ?_⟩
    simp [Path.length, stageGateBudget]



section
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

private theorem stageGate_run_head_full {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget
  := by
  have hsep := stageLoop_separated_of_pre (base := fr.base) bs fr mem hpre hbase0 hbase
  by_cases h3 : 3 ≤ bs.length
  · have h27o : evalICmp .ugt (BitVec.ofNat 64 bs.length) (BitVec.ofInt 64 2) = 1 := by
      apply g_ugt_one
      rw [g_ofNat_toNat (g_lt64 hn), show (BitVec.ofInt 64 2).toNat = 2 from by decide]
      omega
    by_cases h31 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 1
    · by_cases h35 : evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69)) = 1
      · by_cases h39 : evalICmp .eq (gB2 bs) (BitVec.ofInt 8 (-65)) = 1
        · exfalso
          apply hnotBom
          have hb0 : bs[0]? = some 0xEF := by
            have h := g_evalICmp_eq_one h31
            have h1 : (gB0 bs).toNat = 239 := by
              rw [h]
              decide
            have h2 : (bs.getD 0 0).toNat = 239 := by
              rw [← gB0_toNat bs]
              exact h1
            have h3' : bs.getD 0 0 = 0xEF := by
              rw [← UInt8.toNat_inj]
              rw [h2, show (0xEF : UInt8).toNat = 239 from by decide]
            rw [g_getElem?_getD0 hpos, h3']
          have hb1 : bs[1]? = some 0xBB := by
            have h := g_evalICmp_eq_one h35
            have h1 : (gB1 bs).toNat = 187 := by
              rw [h]
              decide
            have h2 : (bs.getD 1 0).toNat = 187 := by
              rw [← gB1_toNat bs]
              exact h1
            have h3' : bs.getD 1 0 = 0xBB := by
              rw [← UInt8.toNat_inj]
              rw [h2, show (0xBB : UInt8).toNat = 187 from by decide]
            have hg : bs[1]? = some (bs.getD 1 0) := by
              cases bs with
              | nil => simp at h3
              | cons b rest =>
                  cases rest with
                  | nil => simp at h3
                  | cons b' rest => rfl
            rw [hg, h3']
          have hb2 : bs[2]? = some 0xBF := by
            have h := g_evalICmp_eq_one h39
            have h1 : (gB2 bs).toNat = 191 := by
              rw [h]
              decide
            have h2 : (bs.getD 2 0).toNat = 191 := by
              rw [← gB2_toNat bs]
              exact h1
            have h3' : bs.getD 2 0 = 0xBF := by
              rw [← UInt8.toNat_inj]
              rw [h2, show (0xBF : UInt8).toNat = 191 from by decide]
            have hg : bs[2]? = some (bs.getD 2 0) := by
              cases bs with
              | nil => simp at h3
              | cons b rest =>
                  cases rest with
                  | nil => simp at h3
                  | cons b' rest =>
                      cases rest with
                      | nil => simp at h3
                      | cons b'' rest => rfl
            rw [hg, h3']
          exact ⟨h3, hb0, hb1, hb2⟩
        · have h390 : evalICmp .eq (gB2 bs) (BitVec.ofInt 8 (-65)) = 0 := by
            rcases bitVec1_eq_zero_or_one (evalICmp .eq (gB2 bs) (BitVec.ofInt 8 (-65))) with h | h
            · exact h
            · exact absurd h h39
          exact g_gate_armD bs fr mem hmax hn hmaxlt hpos hpre hbase0 hbase hsep h3 h27o h31 h35
            h390
      · have h350 : evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69)) = 0 := by
          rcases bitVec1_eq_zero_or_one (evalICmp .eq (gB1 bs) (BitVec.ofInt 8 (-69))) with h | h
          · exact h
          · exact absurd h h35
        exact g_gate_armC bs fr mem hmax hn hmaxlt hpos hpre hbase0 hbase hsep h3 h27o h31 h350
    · have h310 : evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17)) = 0 := by
        rcases bitVec1_eq_zero_or_one (evalICmp .eq (gB0 bs) (BitVec.ofInt 8 (-17))) with h | h
        · exact h
        · exact absurd h h31
      exact g_gate_armB bs fr mem hmax hn hmaxlt hpos hpre hbase0 hbase hsep h3 h27o h310
  · exact g_gate_armA bs fr mem hmax hn hmaxlt hpos hpre hbase0 hbase hsep h3



end

/-- **The gate's head row**, at the frozen proposition: from the ABI entry state
to the loop head at `pc = "80"`, `pre = some "73"`, with the loop head's base
case and the gate's budget. -/
theorem stageGate_run_head {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  obtain ⟨memg, envg, hhead, -, -, -, p, hp⟩ :=
    stageGate_run_head_full (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  exact ⟨memg, envg, hhead, p, hp⟩

/-- **The accepted gate head with its `win-3` window and `%69` cell.**  At the
loop head the gate has staged the three zero prefix bytes and the padded
document as one window at `fr.arena.win - 3`, and `%69` holds the window base;
these are the two facts the staged UTF-8 call and the tail walk read. -/
theorem stageGate_run_head_window {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget := by
  obtain ⟨memg, envg, hhead, h69, hwin, -, p, hp⟩ :=
    stageGate_run_head_full (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  exact ⟨memg, envg, hhead, h69, hwin, p, hp⟩

/-- **The gate's head row with its memory frame.**  The gate's run leaves every
byte outside `stageGateMemWrites` as it was, and reaches the loop head with the
`win-3` window and `%69` bound. -/
theorem stageGate_run_head_frame {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env),
      StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      readBytes memg (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length (blocksOf bs.length)) ∧
      UnchangedOutside mem memg (stageGateMemWrites bs fr) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget :=
  stageGate_run_head_full (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
    hbase0 halloc hbase

/-- **The gate's path**, at the frozen row's proposition: from the ABI entry
state to the loop head at `pc = "80"`, `pre = some "73"`, with the loop head's
base case and the gate's budget. -/
theorem stageGate_run {l : Limits} (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hpos : 0 < bs.length)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env),
      StageLoopHead bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
        0 0 0 0 false memg envg ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }),
        p.length ≤ stageGateBudget
  := by
  obtain ⟨memg, envg, hhead, p, hp⟩ :=
    stageGate_run_head (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0
      halloc hbase
  exact ⟨memg, envg, hhead.1, p, hp⟩

#print axioms stageGate_run
#print axioms stageGate_run_head -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageGate_run_head_window -- expected: [propext, Classical.choice, Quot.sound]

/-! ### The one-block witness -/

private def w1_bs : List UInt8 := [0x22, 0x41, 0x22]

private def w1_limits : Limits :=
  { maxInput := 2 ^ 30 - 1, maxDepth := 128, maxTokens := 1048576 }

private def w1_arena : StageArena w1_bs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def w1_frame : StageFrame w1_limits w1_bs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := w1_arena }

private def w1_mem0 : Mem := writeBytes [] 0 (List.replicate 20000 0)
private def w1_mem1 : Mem := writeBytes w1_mem0 64 w1_bs
private def w1_mem2 : Mem := writeBytes w1_mem1 4096 (List.replicate 48 0)
private def w1_mem3 : Mem := writeBytes w1_mem2 8192 (wordBytes 8 0)
private def w1_mem4 : Mem := writeBytes w1_mem3 8384 (List.replicate 16 0)
private def w1_mem : Mem := writeBytes w1_mem4 8312 (List.replicate 24 0)

private theorem w1_len : w1_bs.length = 3 := by decide

private theorem w1_blocks : blocksOf w1_bs.length = 1 := by decide

private theorem w1_arenaBytes : arenaBytes w1_bs = 1065 := by decide

private theorem w1_hpre : StagePre w1_frame w1_mem := by
  dsimp only [StagePre, StageFrame.xcount, StageFrame.xcarry, StageFrame.carry,
    w1_frame, w1_mem, w1_mem4, w1_mem3, w1_mem2, w1_mem1, w1_mem0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8312 64 w1_bs.length (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8384 64 w1_bs.length (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8192 64 w1_bs.length (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 4096 64 w1_bs.length (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8312 4096 48 (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8384 4096 48 (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8192 4096 48 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8312 8192 8 (Or.inl (by decide))]
    rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8384 8192 8 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_frame _ _ 8312 8384 16 (Or.inr (by decide))]
    exact readBytes_writeBytes_same _ _
  · exact readBytes_writeBytes_same _ _
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · rw [w1_arenaBytes]
    unfold RegionsApart; decide
  · rw [w1_arenaBytes]
    refine LeanLLVM.Refinement.hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes
      (hasBytes_writeBytes (LeanLLVM.Refinement.hasBytes_writeBytes ?_))))
    exact ⟨_, LeanLLVM.Refinement.JsonEntrySteps.readBytes_writeBytes_seg [] (List.replicate 20000 0) 0 1024 1065
      (by decide) (by rw [List.length_replicate]; decide)⟩

private theorem w1_hn : w1_bs.length ≤ 2 ^ 30 - 1 := by decide

private theorem w1_hpos : 0 < w1_bs.length := by decide

private theorem w1_hmax : w1_bs.length ≤ w1_limits.maxInput := by decide

private theorem w1_hmaxlt : w1_limits.maxInput < 2 ^ 64 := by decide

private theorem w1_hbase0 : 0 < w1_frame.base := by decide

private theorem w1_halloc : w1_frame.alloc + 296 < 2 ^ 64 := by decide

private theorem w1_hbase : w1_frame.base + arenaBytes w1_bs < 2 ^ 64 := by decide

private theorem w1_hstage : ∃ s : Staged, stage w1_limits w1_bs = .ok s := by
  have hg : stageGate w1_limits w1_bs = .ok () := by decide
  unfold stage
  rw [hg]
  exact ⟨_, rfl⟩

private theorem w1_hnotBom :
    ¬ (w1_bs.length ≥ 3 ∧ w1_bs[0]? = some 0xEF ∧ w1_bs[1]? = some 0xBB ∧
      w1_bs[2]? = some 0xBF) := by
  decide

/-- The gate row is inhabited: the three-byte document at `w1_frame` and `w1_mem`,
the small fixture the one-block witness uses. -/
example : ∃ (memg : Mem) (envg : Env),
    StageLoopHead w1_bs w1_frame.arena w1_frame.carry w1_frame.xcarry w1_frame.entw
      w1_frame.xcount w1_frame.masks 0 0 0 0 false memg envg ∧
    ∃ (p : Path (stageCalls w1_frame.base w1_frame.arena.win) tapeStagingFunction
        (fun _ => True)
        (EntryState tapeStagingFunction w1_frame.args w1_mem w1_frame.alloc)
        { env := envg, mem := memg, next := w1_frame.alloc + 296, pc := "80",
          pre := some "73" }),
      p.length ≤ stageGateBudget :=
  stageGate_run (base := w1_frame.base) w1_bs w1_frame w1_mem w1_hpre w1_hn w1_hpos w1_hmax
    w1_hmaxlt w1_hnotBom w1_hbase0 w1_halloc w1_hbase

end LeanLLVM.Refinement.JsonTapeStaging
