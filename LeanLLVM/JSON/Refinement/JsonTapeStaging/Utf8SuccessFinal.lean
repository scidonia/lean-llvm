/-
The staging slice's composed UTF-8 success row at the delegate body
`@leanllvm_json_tape`.

The gate and the block loop are proved over `stageCalls`; the post-loop rows
(`120`'s call branch, the tail walk, the writer block) over `stageCallsUtf8`.
This module composes the success chain:

* the gate/loop `Path` to the loop's exit at `pc = "120"`, transferred to the
  resolving environment by `Path.transferStageCalls`;
* block `120`'s accepted branch (`staging_utf8_call_branch`), which lands at
  `pc = "124"` because the staged window is a valid UTF-8 prefix — the verdict
  comes from `stage l bs = .ok s`, not from a separate hypothesis;
* the tail-completeness walk (`staging_tail_branch_to_prefilter`), which lands
  at `pc = "168"` with `pre = some "163"` because `kTailComplete bs` holds for
  the same reason;
* block `168`'s control effect (`block168_control`) to its terminator.

**The carried cells.**  The loop exit is conditioned on the register cells the
post-loop rows read (`%0`-`%6`, `%10`, `%11`, `%13`-`%15`, `%69`, `%70`, `%88`,
`%111`) held at the loop exit.  The tail row exposes only `%121`/`%111` at its
endpoint, so this module proves by induction on the composed `Path` that a block
which defines none of those registers leaves them alone
(`denoteCode_lookupName`), together with a finite check of the pinned body over
the post-loop reachable blocks: every block reachable from `"120"` defines none
of them, and its successors stay in that set.

**The writer's call facts.**  The `lifetime.end` markers and the `memset` are
not assumed: `stageCallsUtf8` answers them definitionally, so `hlife`/`hmemset`
are proved from the environment's own branches.

**Deferred.**  The loop lane supplies the loop's whole `Path` to `pc = "120"`
entered from `pre = some "80"`, the staged streams, and the register cells the
post-loop rows read, as separate hypotheses.  `StageLoopWindow` itself carries
only the window base `%69`, the window read, and `LoopWritesApart`, whose proof
is the loop lane's.  The empty `%117` arm, block `202`'s `%203 = anyHi`, and the
inline fast lane `@leanllvm_json_tape_flat` are outside this row.

**Axiom expectations.**  Each theorem is pinned at the end of the module with
its observed exact set.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.CallsBridge
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Post
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8TailB
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Success
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Dispatch
import LeanLLVM.JSON.Refinement.JsonTapeStaging.GateRun
import LeanLLVM.JSON.Refinement.JsonTapeValueResumeUniversal
import LeanLLVM.JSON.Refinement.PipelineBodyFacts

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-! ### The loop lane's interface

The gate and block loop are not assembled here.  A consumer supplies the loop's
whole path and the two facts the post-loop rows read at its exit: the window the
gate wrote and the frame the loop's own writes leave it under. -/

/-- The loop's write set is apart from the window prefix `[a, a + n)`: the entry
stream, the escape stream, the entry word slot, the escape carry pair, the escape
count, the classifier carry slot and the 48-byte mask record all avoid it. -/
def LoopWritesApart {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (a n : Nat) : Prop :=
  RegionsApart a n fr.arena.ep (4 * fr.arena.epWords) ∧
  RegionsApart a n fr.arena.xp (4 * fr.arena.xpWords) ∧
  RegionsApart a n fr.entw 8 ∧
  RegionsApart a n fr.xcarry 16 ∧
  RegionsApart a n fr.xcount 8 ∧
  RegionsApart a n fr.carry 24 ∧
  RegionsApart a n fr.masks 48

/-- **The loop exit interface.**  At the loop's exit (whose whole `Path` to
`pc = "120"` from `pre = some "80"` is a separate hypothesis), the gate's window
prefix is intact at `fr.arena.win - 3` and the window base `%69` is bound. -/
structure StageLoopWindow (l : Limits) (bs : List UInt8) (fr : StageFrame l bs)
    (st120 : State) : Prop where
  h69 : lookupName st120.env "%69" = some (.ptr fr.arena.window)
  hwin3 : readBytes st120.mem (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
    = some (utf8Window bs bs.length (blocksOf bs.length))
  hframe : LoopWritesApart bs fr (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)

/-! ### Small facts -/

/-- The equality test reads as the two-valued `if` the writer block's phi sees. -/
theorem evalICmp_eq_if {w : Nat} (x y : BitVec w) :
    evalICmp .eq x y = (if x = y then (1 : BitVec 1) else 0) := by
  show BitVec.ofBool (decide (x = y)) = _
  by_cases h : x = y <;> simp [h]

/-- The window read the tail walk needs, from the gate's three-prefix-byte read. -/
theorem readBytes_padded_of_window {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) {mem : Mem}
    (hwin : readBytes mem (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
      = some (utf8Window bs bs.length (blocksOf bs.length))) :
    readBytes mem fr.arena.win (64 * blocksOf bs.length) = some (padded bs) := by
  obtain ⟨-, h2⟩ :=
    readBytes_split mem (fr.arena.win - 3) 3 (64 * blocksOf bs.length) hwin
  have hsum : (fr.arena.win - 3) + 3 = fr.arena.win := by
    have := fr.arena.hWin
    omega
  rw [hsum] at h2
  rw [h2, show List.drop 3 (utf8Window bs bs.length (blocksOf bs.length)) = padded bs from by
    simp [utf8Window, padded]]

/-- **The staged window is a valid UTF-8 prefix.**  Staging succeeded, so the
gate's DFA verdict is zero and its tail test holds; the window relation follows. -/
theorem utf8WinPrefix_of_stage_ok (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) :
    utf8WinPrefix (utf8Window bs bs.length (blocksOf bs.length)) := by
  have hv := stage_ok_kUtf8Verdict l bs st h
  unfold kUtf8Verdict at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hstage0, -⟩ := hv
  rw [decide_eq_true_eq] at hstage0
  have hm :=
    (JsonUtf8Fused.klStage_eq_zero_iff bs bs.length (blocksOf bs.length) true rfl rfl).mp
      hstage0
  have hvp :=
    (JsonUtf8Spec.klErrAll_window_iff bs bs.length (blocksOf bs.length) rfl rfl).mp hm
  simpa [utf8WinPrefix, utf8Window] using hvp

/-- Staging's tail test holds: the walk lands at `168` on a success. -/
theorem kTailComplete_of_stage_ok (l : Limits) (bs : List UInt8) (st : Staged)
    (h : stage l bs = .ok st) : kTailComplete bs = true := by
  have hv := stage_ok_kUtf8Verdict l bs st h
  unfold kUtf8Verdict at hv
  rw [Bool.and_eq_true] at hv
  exact hv.2

/-! ### Blocks that leave the carried registers alone

The loop exit's cells are read by the post-loop rows.  A block defines a name
through `Instr.dst?`; `denoteCode_lookupName` says a name no instruction of the
block defines survives its run.  The post-loop reachable blocks are the ones the
tail, the prefilter and the walk call can visit. -/

/-- The register cells the post-loop rows read at the loop exit. -/
def carriedNames : List String :=
  ["%0", "%1", "%2", "%3", "%4", "%5", "%6", "%9", "%10", "%11", "%12",
   "%13", "%14", "%15", "%17", "%47", "%60", "%64", "%67", "%69", "%70",
   "%88", "%111"]

/-- A block defines none of `carriedNames`. -/
def CellFree (b : Block) : Bool :=
  carriedNames.all fun x => decide (x ∉ b.instrs.filterMap Instr.dst?)

/-- The blocks reachable from the loop exit `"120"` without re-entering the gate
or the loop. -/
def postLoopReach : List String :=
  ["120", "124", "145", "127", "130", "134", "137", "141", "149", "154",
   "157", "160", "163", "167", "168", "180", "182", "186", "188", "195",
   "199", "202", "245"]

/-- A block found by name has that name. -/
private theorem findBlockList_name {bs : List Block} {n : String} {b : Block}
    (h : findBlockList bs n = some b) : b.name = n := by
  induction bs with
  | nil => simp [findBlockList] at h
  | cons b0 rest ih =>
      simp only [findBlockList] at h
      split at h
      · cases h
        assumption
      · exact ih h

/-- **The post-loop blocks define none of the carried cells and keep their
successors in the same set.**  A finite check of the pinned body. -/
theorem tapeStaging_postLoop_safe :
    tapeStagingFunction.blocks.all (fun b =>
      if decide (b.name ∈ postLoopReach) then
        b.term.targets.all (fun t => decide (t ∈ postLoopReach)) && CellFree b
      else true) = true := by
  decide

/-- A post-loop block is `CellFree` and its successors are post-loop blocks. -/
theorem postLoop_safe {b : Block} (hb : b ∈ tapeStagingFunction.blocks)
    (hname : b.name ∈ postLoopReach) :
    (∀ t ∈ b.term.targets, t ∈ postLoopReach) ∧ CellFree b = true := by
  have hall := List.all_eq_true.mp tapeStaging_postLoop_safe b hb
  rw [decide_eq_true_eq.mpr hname] at hall
  simp only [eq_self_iff_true, ite_true, Bool.and_eq_true] at hall
  obtain ⟨htargets, hfree⟩ := hall
  refine ⟨fun t ht => of_decide_eq_true (List.all_eq_true.mp htargets t ht), hfree⟩

/-- A `CellFree` block leaves every carried lookup where it was. -/
theorem cellFree_lookup {calls : Calls} {b : Block} (hfree : CellFree b = true)
    {s s1 : State} (hcode : denoteCode calls b.instrs s = some s1) :
    ∀ x ∈ carriedNames, lookupName s1.env x = lookupName s.env x := by
  intro x hx
  have hxfree : x ∉ b.instrs.filterMap Instr.dst? := by
    have h := List.all_eq_true.mp hfree x hx
    simpa using of_decide_eq_true h
  exact denoteCode_lookupName calls b.instrs x
    (fun i hi hdst => hxfree (List.mem_filterMap.mpr ⟨i, hi, hdst⟩)) s s1 hcode

/-- A jump's successor's predecessor field is the jumping state's `pc`. -/
theorem execTerm_jump_pre {s s' : State} {t : Term} (h : execTerm s t = .jump s') :
    s'.pre = some s.pc := by
  cases t with
  | ret ty v =>
      cases v with
      | none => cases ty <;> simp only [execTerm] at h <;> cases h
      | some val =>
          cases ty <;> simp only [execTerm] at h <;>
            first | cases h | (split at h <;> cases h)
  | br d =>
      simp only [execTerm] at h
      cases h
      rfl
  | condbr c t1 f =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
  | switch ty v d cs =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
  | unreachable =>
      simp only [execTerm] at h
      cases h

/-- A jump's successor's predecessor field is the jumping state's `pc`. -/
theorem step_jump_pre {calls : Calls} {f : Function} {s s' : State}
    (h : LeanLLVM.step calls f s = .jump s') : s'.pre = some s.pc := by
  unfold LeanLLVM.step at h
  cases hf : f.findBlock s.pc with
  | none => simp only [hf] at h; cases h
  | some b =>
      simp only [hf] at h
      cases hc : denoteCode calls b.instrs s with
      | none => simp only [hc] at h; cases h
      | some s1 =>
          simp only [hc] at h
          have hpc : s1.pc = s.pc := PipelineBodyFacts.denoteCode_pc hc
          rw [execTerm_jump_pre h, hpc]

/-- A `Path` of length zero ends where it starts. -/
theorem Path.eq_of_length_zero {calls : Calls} {f : Function} {ok : String → Prop}
    {s e : State} (p : Path calls f ok s e) (h : p.length = 0) : e = s := by
  cases p with
  | nil => rfl
  | step hok hstep rest =>
      simp only [Path.length] at h
      omega

/-- A `Path` of at most one step is the empty path or one jump; in the latter
case its endpoint is entered from its start. -/
theorem Path.length_le_one_pre {calls : Calls} {f : Function} {ok : String → Prop}
    {s e : State} (p : Path calls f ok s e) (hlen : p.length ≤ 1) (hne : e ≠ s) :
    e.pre = some s.pc := by
  cases p with
  | nil => exact absurd rfl hne
  | step hok hstep rest =>
      have hzero : rest.length = 0 := by
        simp only [Path.length] at hlen
        omega
      have heq : _ = _ := Path.eq_of_length_zero rest hzero
      rw [heq]
      exact step_jump_pre hstep

/-! ### Terminator facts -/

/-- A jump leaves the environment of the state the terminator ran at. -/
theorem execTerm_jump_env {s s' : State} {t : Term} (h : execTerm s t = .jump s') :
    s'.env = s.env := by
  cases t with
  | ret ty v =>
      cases v with
      | none => cases ty <;> simp only [execTerm] at h <;> cases h
      | some val =>
          cases ty <;> simp only [execTerm] at h <;>
            first | cases h | (split at h <;> cases h)
  | br d =>
      simp only [execTerm] at h
      cases h
      rfl
  | condbr c t1 f =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
  | switch ty v d cs =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
  | unreachable =>
      simp only [execTerm] at h
      cases h

/-- A jump target is a terminator target. -/
theorem execTerm_jump_targets {s s' : State} {t : Term} (h : execTerm s t = .jump s') :
    s'.pc ∈ t.targets := by
  cases t with
  | ret ty v =>
      cases v with
      | none => cases ty <;> simp only [execTerm] at h <;> cases h
      | some val =>
          cases ty <;> simp only [execTerm] at h <;>
            first | cases h | (split at h <;> cases h)
  | br d =>
      simp only [execTerm] at h
      cases h
      simp [Term.targets]
  | condbr c t1 f =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals first | (cases h; simp [Term.targets]) | cases h
  | switch ty v d cs =>
      exact execTerm_switch_jump_targets s ty v d cs s' h
  | unreachable =>
      simp only [execTerm] at h
      cases h

/-! ### Carrying the loop exit's cells through the post-loop path -/

/-- **A post-loop path carries the carried cells.**  The induction is over the
path itself: each admitted block defines none of the carried names, so its run
leaves them alone, and `tapeStaging_postLoop_safe` keeps the successor in the
post-loop set. -/
theorem path_carried {calls : Calls} {s e : State}
    (p : Path calls tapeStagingFunction (fun _ => True) s e)
    (hstart : s.pc ∈ postLoopReach) :
    e.pc ∈ postLoopReach ∧
    ∀ x ∈ carriedNames, lookupName e.env x = lookupName s.env x := by
  induction p with
  | nil => exact ⟨hstart, fun x _ => rfl⟩
  | @step s s' e hok hstep rest ih =>
      unfold LeanLLVM.step at hstep
      cases hb : tapeStagingFunction.findBlock s.pc with
      | none => simp only [hb] at hstep; cases hstep
      | some b =>
          simp only [hb] at hstep
          cases hcode : denoteCode calls b.instrs s with
          | none => simp only [hcode] at hstep; cases hstep
          | some s1 =>
              simp only [hcode] at hstep
              have hbname : b.name = s.pc := findBlockList_name hb
              have hname : b.name ∈ postLoopReach := by rw [hbname]; exact hstart
              obtain ⟨htargets, hfree⟩ :=
                postLoop_safe (findBlockList_mem hb) hname
              have hlook := cellFree_lookup hfree hcode
              have heqenv : s'.env = s1.env := execTerm_jump_env hstep
              have htarget : s'.pc ∈ b.term.targets := execTerm_jump_targets hstep
              have hsucc : s'.pc ∈ postLoopReach := htargets s'.pc htarget
              obtain ⟨hpcE, hlookE⟩ := ih hsucc
              refine ⟨hpcE, ?_⟩
              intro x hx
              have h1' : lookupName s'.env x = lookupName s1.env x := by
                rw [heqenv]
              exact (hlookE x hx).trans (h1'.trans (hlook x hx))

/-! ### The writer's call facts from the environment -/

/-- `lifetime.end` leaves the caller's state alone. -/
theorem stageCallsUtf8_lifetime_end (arena win : Nat) (w : Int) (a next : Nat)
    (m : Mem) :
    stageCallsUtf8 arena win "llvm.lifetime.end.p0"
        [.int 64 (BitVec.ofInt 64 w), .ptr a] m next =
      some ⟨voidRet, m, next⟩ := by
  simp [stageCallsUtf8, utf8Symbol, stageCalls]

/-- The 24-byte `memset` zeroes the writer's last three words. -/
theorem stageCallsUtf8_memset24 (arena win a next : Nat) (m : Mem) :
    stageCallsUtf8 arena win "llvm.memset.p0.i64"
        [.ptr a, .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
         .int 1 (BitVec.ofInt 1 0)] m next =
      some ⟨voidRet, writeBytes m a (List.replicate 24 0), next⟩ := by
  have h24 : (BitVec.ofInt 64 24).toNat = 24 := by decide
  have h0 : (BitVec.ofInt 8 0).toNat = 0 := by decide
  simp [stageCallsUtf8, utf8Symbol, stageCalls, h24, h0]


/-! ### C4x helpers

The endpoint facts the walk-call row reads: the walk cells at block 202's entry,
the document and sink reads at block 168's memory, the staged streams under the
writer block, and the quote-edge correlation.  The arena bounds are the loop
lane's arithmetic, restated here because this module cannot import the loop
row (which imports this one). -/

/-- The loop's write regions, as `stageLoopWrites` spells them. -/
def loopWriteList {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) :
    List (Nat × Nat) :=
  [(fr.arena.ep, 4 * fr.arena.epWords), (fr.arena.xp, 4 * fr.arena.xpWords),
   (fr.entw, 8), (fr.xcarry, 16), (fr.xcount, 8), (fr.carry, 24), (fr.masks, 48)]

theorem escapePositionsFrom_length_le' {bs : List UInt8} {st : ClassState} :
    (escapePositionsFrom bs st).length ≤ bs.length := by
  unfold escapePositionsFrom
  simpa using (List.length_filter_le _ (List.range bs.length))

theorem escapeGo_length_le (bs : List UInt8) (f i : Nat) :
    (kEscapeGo bs f i).length ≤ 64 * f := by
  induction f generalizing i with
  | zero => simp [kEscapeGo]
  | succ f ih =>
      simp only [kEscapeGo, kEscapeBlock, List.length_append, List.length_map]
      have hb := escapePositionsFrom_length_le' (bs := kBlock bs i) (st := kCarry bs i)
      rw [kBlock_length] at hb
      have := ih (i + 1)
      omega

theorem c4x_positionsOf_length_le (m : BitVec 64) (base : Nat) :
    (positionsOf m base).length ≤ 64 := by
  unfold positionsOf BitLanes.setLanes
  have h := List.length_filter_le (fun i => m.getLsbD i) (List.range 64)
  simpa using h

theorem flatten_map_length_le (l : List Nat) (f : Nat → List Nat)
    (hf : ∀ i, (f i).length ≤ 64) :
    (l.map f).flatten.length ≤ 64 * l.length := by
  induction l with
  | nil => simp
  | cons i rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map,
        List.length_cons]
      have h := hf i
      omega

theorem kEntryPositions_length_le (bs : List UInt8) :
    (kEntryPositions bs).length ≤ 64 * blocksOf bs.length := by
  unfold kEntryPositions
  rw [kEntryWords_length]
  simpa [List.length_range] using
    flatten_map_length_le (List.range (blocksOf bs.length))
      (fun i => positionsOf ((kEntryWords bs).getD i 0) (64 * i))
      (fun i => c4x_positionsOf_length_le _ _)

/-! #### The arena's pieces inside its own extent -/

private theorem c_align16_le (a : Nat) : align16 a ≤ a := by
  unfold align16
  simpa [Nat.mul_comm] using Nat.div_mul_le_self a 16

private theorem c_align16_gt (a : Nat) : a < align16 a + 16 := by
  unfold align16
  have hq := Nat.div_add_mod a 16
  have hr := Nat.mod_lt a (by decide : 0 < 16)
  omega

private theorem c_align16_add (a m : Nat) : align16 (a + 16 * m) = align16 a + 16 * m := by
  unfold align16
  rw [show a + 16 * m = 16 * m + a by omega]
  rw [Nat.mul_add_div (by decide : 0 < 16) m a]
  omega

private theorem c_four_epWords {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) :
    4 * epWordsOf bs = 16 * (16 * blocksOf bs.length + 2) := by
  have h : epWordsOf bs = 64 * blocksOf bs.length + 8 := rfl
  rw [h]
  omega

private theorem c_xp_eq {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.xp = ar.ep + 4 * ar.epWords := by
  have h4 : 4 * epWordsOf bs = 16 * (16 * blocksOf bs.length + 2) := c_four_epWords ar
  have h16 : 4 * ar.epWords = 16 * (16 * blocksOf bs.length + 2) := by
    have h : ar.epWords = 64 * blocksOf bs.length + 8 := rfl
    rw [h]
    omega
  calc ar.xp = align16 (base + 15 + 4 * epWordsOf bs) := ar.hXp
    _ = align16 (base + 15) + 16 * (16 * blocksOf bs.length + 2) := by
      rw [h4, c_align16_add]
    _ = ar.ep + 4 * ar.epWords := by rw [ar.hEp, h16]

private theorem c_ep_bounds {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.ep ∧ ar.ep ≤ base + 15 := by
  have h1 : align16 (base + 15) ≤ base + 15 := c_align16_le _
  have h2 : base + 15 < align16 (base + 15) + 16 := c_align16_gt _
  rw [ar.hEp]
  omega

private theorem c_win_end {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.win + 64 * blocksOf bs.length ≤ base + arenaBytes bs := by
  have hxp := c_xp_eq ar
  have hep := (c_ep_bounds ar).2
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

private theorem c_ep_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.ep + 4 * ar.epWords ≤ base + arenaBytes bs := by
  have h1 := c_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := c_win_end ar
  omega

private theorem c_xp_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.xp := by
  have h0 := (c_ep_bounds ar).1
  have h1 := c_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  omega

private theorem c_xp_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.xp + 4 * ar.xpWords ≤ base + arenaBytes bs := by
  show ar.xp + 4 * xpWordsOf bs ≤ base + arenaBytes bs
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := c_win_end ar
  omega

/-- A region inside the slot block, apart from the whole slot block, is apart
from the region. -/
theorem apart_slot {a k X w len : Nat} (h : RegionsApart a k X 296)
    (hw0 : X ≤ w) (hw1 : w + len ≤ X + 296) : RegionsApart a k w len := by
  rcases h with h | h
  · left; omega
  · right; omega

/-- A sub-region of an apart region is apart. -/
theorem apart_sub {a E a' k b m : Nat} (h : RegionsApart a E b m)
    (h0 : a ≤ a') (h1 : a' + k ≤ a + E) : RegionsApart a' k b m := by
  rcases h with h | h
  · left; omega
  · right; omega

/-- The entry stream is apart from the slot block. -/
theorem epApartAlloc {bs : List UInt8} {base : Nat} (ar : StageArena bs base) {X : Nat}
    (hAbase : RegionsApart X 296 base (arenaBytes bs)) :
    RegionsApart ar.ep (4 * ar.epWords) X 296 := by
  have hep0 := (c_ep_bounds ar).1
  have hephi := c_ep_hi ar
  rcases hAbase with h | h
  · right; omega
  · left; omega

/-- The escape stream is apart from the slot block. -/
theorem xpApartAlloc {bs : List UInt8} {base : Nat} (ar : StageArena bs base) {X : Nat}
    (hAbase : RegionsApart X 296 base (arenaBytes bs)) :
    RegionsApart ar.xp (4 * ar.xpWords) X 296 := by
  have hxp0 := c_xp_lo ar
  have hxphi := c_xp_hi ar
  rcases hAbase with h | h
  · right; omega
  · left; omega

/-- A read framed past block 168's three writes. -/
theorem block168Mem_readEq {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) {a k : Nat}
    (h1 : RegionsApart a k (fr.alloc + 80) 24)
    (h2 : RegionsApart a k fr.tw 40)
    (h3 : RegionsApart a k (fr.tw + 40) 24) :
    readBytes (block168Mem mem fr) a k = readBytes mem a k := by
  unfold block168Mem block168MemPre
  rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.tw + 40) a k
        (by rcases h3 with h | h
            · left; simpa using h
            · right; simpa using h),
      JsonEntrySteps.readBytes_writeBytes_frame _ _ fr.tw a k
        (by rcases h2 with h | h
            · left; simpa using h
            · right; simpa [writerFields_length] using h),
      JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.alloc + 80) a k
        (by rcases h1 with h | h
            · left; simpa using h
            · right; simpa [limitBytes_length] using h)]

theorem block168Mem_read {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) {a k : Nat} {v : List UInt8}
    (h : readBytes mem a k = some v)
    (h1 : RegionsApart a k (fr.alloc + 80) 24)
    (h2 : RegionsApart a k fr.tw 40)
    (h3 : RegionsApart a k (fr.tw + 40) 24) :
    readBytes (block168Mem mem fr) a k = some v := by
  rw [block168Mem_readEq fr mem h1 h2 h3]; exact h

/-- The walk cells minus `%170`, which block 168 defines. -/
def walkCellList : List String :=
  ["%10", "%9", "%0", "%70", "%1", "%60", "%111", "%64", "%67", "%47",
   "%11", "%17", "%12"]

theorem p168_cellfree_all :
    walkCellList.all (fun n =>
      p168.instrs.all (fun i => decide (i.dst? ≠ some n))) = true := by
  decide

theorem p168_cellfree {n : String} (hn : n ∈ walkCellList) :
    ∀ i ∈ p168.instrs, i.dst? ≠ some n := by
  have h := List.all_eq_true.mp p168_cellfree_all n hn
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem WalkCells.setPc {l : Limits} {bs : List UInt8} {fr : StageFrame l bs}
    {s : State} (h : WalkCells fr s) (pc : String) (pre : Option String) :
    WalkCells fr { s with pc := pc, pre := pre } := by
  cases h with
  | mk tw xc d0 win n ep epLen epArg xp sc sb s80 s216 s104 =>
      exact ⟨tw, xc, d0, win, n, ep, epLen, epArg, xp, sc, sb, s80, s216, s104⟩

/-! ### The composed success row -/

/-- **The staging slice's UTF-8 success row.**  From the gate's frame, a staged
document's loop exit (`pc = "120"`, `pre = some "80"`, the staged streams, the
quote accumulator and entry count), and the window interface `StageLoopWindow`,
the accepted UTF-8 call, the tail walk and the writer block reach the block-168
terminator at `"180"` or `"202"`, with the writer's sixty-four bytes and the
three limits in memory and the two phi cells `%169`/`%170` bound.

The bound is the loop's `stageGateBudget + blocksOf bs.length + 2`, the UTF-8
call's `utf8Budget bs.length`, the tail's `tailBudgetB bs.length`, one control
step for block 168's terminator, and twenty of slack. -/
theorem staging_utf8_success_final (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem} {st120 : State}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hpos : 0 < bs.length) (hmaxTokens : bs.length ≤ l.maxTokens)
    (hbound : bs.length ≤ 2 ^ 30 - 1) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64) (hlen64 : bs.length < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (pLoop : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction
      (fun _ => True) (EntryState tapeStagingFunction fr.args mem fr.alloc) st120)
    (hlenLoop : pLoop.length ≤ stageGateBudget + blocksOf bs.length + 2)
    (hpc120 : st120.pc = "120") (hpre120 : st120.pre = some "80")
    (hstaged : StageStaged bs fr st120.mem)
    (h88 : lookupName st120.env "%88" =
      some (.int 64 (kQuotePrefix bs (blocksOf bs.length))))
    (h111 : lookupName st120.env "%111" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)))
    (hwindow : StageLoopWindow l bs fr st120)
    (h1 : lookupName st120.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h70 : lookupName st120.env "%70" = some (.ptr fr.arena.win))
    (h0 : lookupName st120.env "%0" = some (.ptr fr.data))
    (h2 : lookupName st120.env "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput)))
    (h3 : lookupName st120.env "%3" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)))
    (h4 : lookupName st120.env "%4" = some (.int 64 (BitVec.ofNat 64 l.maxTokens)))
    (h5 : lookupName st120.env "%5" = some (.ptr fr.recv))
    (h6 : lookupName st120.env "%6" = some (.int 64 (BitVec.ofNat 64 fr.cap)))
    (h10 : lookupName st120.env "%10" = some (.ptr fr.tw))
    (h11 : lookupName st120.env "%11" = some (.ptr (fr.alloc + 80)))
    (h13 : lookupName st120.env "%13" = some (.ptr fr.carry))
    (h14 : lookupName st120.env "%14" = some (.ptr fr.masks))
    (h15 : lookupName st120.env "%15" = some (.ptr fr.xcarry))
    (h9 : lookupName st120.env "%9" = some (.ptr fr.xcount))
    (h60 : lookupName st120.env "%60" = some (.ptr fr.arena.ep))
    (h64 : lookupName st120.env "%64" = some (.ptr fr.arena.xp))
    (h12 : lookupName st120.env "%12" = some (.ptr (fr.alloc + 104)))
    (h17 : lookupName st120.env "%17" = some (.ptr (fr.alloc + 216)))
    (h47 : lookupName st120.env "%47" =
      some (.int 64 (BitVec.ofNat 64 (bs.length + 64))))
    (h67 : lookupName st120.env "%67" = some (.ptr fr.arena.scratch))
    (hframe120 : UnchangedOutside mem st120.mem
      (stageGateMemWrites bs fr ++ loopWriteList fr))
    {tail : List UInt8} (htail : tail.length = 72)
    {g : Nat} (hsink0 : readBytes mem g 80 = some (sinkSource tail))
    (hgout : RegionsApart g 80 fr.out 48)
    (hgbase : RegionsApart g 80 fr.base (arenaBytes bs))
    (hgalloc : RegionsApart g 80 fr.alloc 296) :
    ∃ (st168 st : State)
      (p : Path (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + utf8Budget bs.length +
        tailBudgetB bs.length + 21 ∧
      st168.pc = "168" ∧ st168.pre = some "163" ∧
      (st.pc = "180" ∨ st.pc = "202") ∧ st.pre = some "168" ∧
      lookupName st.env "%169" =
        some (.int 1 (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0)) ∧
      lookupName st.env "%170" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      st.mem = block168Mem st168.mem fr ∧
      readBytes st.mem fr.tw 64 = some (writerBytes fr) ∧
      readBytes st.mem (fr.alloc + 80) 24 = some (limitBytes l) ∧
      WalkCells fr st ∧
      readBytes st.mem fr.data bs.length = some bs ∧
      (kQuotePrefix bs (blocksOf bs.length) = 0 ↔ st.pc = "202") ∧
      StageStaged bs fr st.mem ∧
      readBytes st.mem g 80 = some (sinkSource tail) := by
  -- the loop exit is destructed so the rows' literal start states are definitional
  cases st120 with
  | mk env120 mem120 next120 pc120 pre120 =>
  have hpc120' : pc120 = "120" := hpc120
  have hpre120' : pre120 = some "80" := hpre120
  subst pc120
  subst pre120
  -- the pre's regions and the 120 reads they frame
  obtain ⟨hdatamem, houtmem, hxcmem, hxcarrymem, hcarrymem, hdout, hdbase, hobase,
    hadata, haout, habase, hbytes⟩ := hpre
  have hep0 := (c_ep_bounds fr.arena).1
  have hephi := c_ep_hi fr.arena
  have hxp0 := c_xp_lo fr.arena
  have hxphi := c_xp_hi fr.arena
  have hslot_tw : fr.tw = fr.alloc + 8 := rfl
  have hslot_xc : fr.xcount = fr.alloc := rfl
  have hslot_carry : fr.carry = fr.alloc + 120 := rfl
  have hslot_xcarry : fr.xcarry = fr.alloc + 192 := rfl
  have hslot_entw : fr.entw = fr.alloc + 208 := rfl
  have hslot_masks : fr.masks = fr.alloc + 144 := rfl
  have houtData : ∀ x, fr.data ≤ x → x < fr.data + bs.length →
      ∀ r ∈ stageGateMemWrites bs fr ++ loopWriteList fr,
        ¬ (r.1 ≤ x ∧ x < r.1 + r.2) := by
    rcases hdout with hd | hd <;> rcases hdbase with hb | hb <;>
      rcases hadata with ha | ha
    all_goals
      intro x hx0 hx1 r hr
      rintro ⟨hle, hlt⟩
      simp only [stageGateMemWrites, loopWriteList, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals simp only [Prod.fst, Prod.snd] at hle hlt; omega
  have houtG : ∀ x, g ≤ x → x < g + 80 →
      ∀ r ∈ stageGateMemWrites bs fr ++ loopWriteList fr,
        ¬ (r.1 ≤ x ∧ x < r.1 + r.2) := by
    rcases hgout with hd | hd <;> rcases hgbase with hb | hb <;>
      rcases hgalloc with ha | ha
    all_goals
      intro x hx0 hx1 r hr
      rintro ⟨hle, hlt⟩
      simp only [stageGateMemWrites, loopWriteList, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals simp only [Prod.fst, Prod.snd] at hle hlt; omega
  have hdata120 : readBytes mem120 fr.data bs.length = some bs := by
    rw [JsonEntrySteps.readBytes_congr_bytes (m' := mem120) (m := mem) (a := fr.data)
      (n := bs.length) (fun j hj => hframe120 (fr.data + j)
        (fun r hr => houtData (fr.data + j) (by omega) (by omega) r hr))]
    exact hdatamem
  have hsink120 : readBytes mem120 g 80 = some (sinkSource tail) := by
    rw [JsonEntrySteps.readBytes_congr_bytes (m' := mem120) (m := mem) (a := g) (n := 80)
      (fun j hj => hframe120 (g + j)
        (fun r hr => houtG (g + j) (by omega) (by omega) r hr))]
    exact hsink0
  -- the gate/loop path over the resolving environment
  let pT := Path.transferStageCalls pLoop
  have hlenT : pT.length = pLoop.length := Path.length_transferStageCalls pLoop
  have hstartpc : ("120" : String) ∈ postLoopReach := by decide
  -- the UTF-8 call's branch
  obtain ⟨err', mem', st124, p120p, hlen120, hrun, h01, hposta, hmemA,
    hpc124, hmem124, h121A, h122A, h123A⟩ :=
    staging_utf8_call_branch l bs env120 next120
      (kQuotePrefix bs (blocksOf bs.length)) hwindow.hwin3
      (by have := fr.arena.hWin; omega) (by omega)
      (by omega) hpos h88 h1 h70
  have hprefix : utf8WinPrefix (utf8Window bs bs.length (blocksOf bs.length)) :=
    utf8WinPrefix_of_stage_ok l bs s hstage
  have herr0 : err' = 0 := hposta.mpr hprefix
  have hpc124' : st124.pc = "124" := by
    rw [hpc124, ite_eq_left herr0]
  -- the accepted step leaves the start and lands at `124` entered from `120`
  have hne124 : st124 ≠ (⟨env120, mem120, next120, "120", some "80"⟩ : State) := by
    intro h
    have hp := congrArg State.pc h
    rw [hpc124'] at hp
    have hp' : ("124" : String) = "120" := by
      simp at hp
    exact absurd hp' (by decide)
  have hpre124 : st124.pre = some "120" := by
    have hl := Path.length_le_one_pre p120p (by simpa [utf8Budget] using hlen120) hne124
    simpa using hl
  obtain ⟨hpc124R, hlook120⟩ :=
    path_carried (calls := stageCallsUtf8 fr.base fr.arena.win) p120p hstartpc
  -- the cells the accepted step carried to `124`
  have h69at : lookupName st124.env "%69" = some (.ptr fr.arena.window) :=
    (hlook120 "%69" (by simp [carriedNames])).trans hwindow.h69
  have h70at : lookupName st124.env "%70" = some (.ptr fr.arena.win) :=
    (hlook120 "%70" (by simp [carriedNames])).trans h70
  have h1at : lookupName st124.env "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) :=
    (hlook120 "%1" (by simp [carriedNames])).trans h1
  -- destruct the accepted endpoint so the walk's literal start is definitional
  cases st124 with
  | mk env124 mem124 next124 pc124 pre124 =>
  have hpc124'' : pc124 = "124" := hpc124'
  have hpre124' : pre124 = some "120" := hpre124
  subst pc124
  subst pre124
  have hmem124' : mem124 = mem120 := hmem124
  have hwinT : readBytes mem124 fr.arena.win (64 * blocksOf bs.length)
      = some (padded bs) := by
    rw [hmem124']
    exact readBytes_padded_of_window fr hwindow.hwin3
  obtain ⟨b168, st168, pTail, hb168, hlenTail, hpc168, hmem168, hend168, h121T,
    h111T⟩ :=
    staging_tail_branch_to_prefilter l bs env124 next124 hwinT hpos
      (by omega) h1at h70at h69at
  -- the tail lands at `168`
  have htailTrue : b168 = true := by
    rw [hb168]
    exact kTailComplete_of_stage_ok l bs s hstage
  have hpc168' : st168.pc = "168" := by
    rw [hpc168, htailTrue, ite_eq_left rfl]
  have hpre168 : st168.pre = some "163" := by
    rcases hend168 with ⟨-, hp⟩ | hp
    · exact hp
    · rw [hp] at hpc168'
      have hp' : ("167" : String) = "168" := by
        simp at hpc168'
      exact absurd hp' (by decide)
  -- the cells carried to the writer entry
  obtain ⟨-, hlookTail⟩ :=
    path_carried (calls := stageCallsUtf8 fr.base fr.arena.win) pTail hpc124R
  have h0' : lookupName st168.env "%0" = some (.ptr fr.data) :=
    (hlookTail "%0" (by simp [carriedNames])).trans
      ((hlook120 "%0" (by simp [carriedNames])).trans h0)
  have h1' : lookupName st168.env "%1" =
      some (.int 64 (BitVec.ofNat 64 bs.length)) :=
    (hlookTail "%1" (by simp [carriedNames])).trans
      ((hlook120 "%1" (by simp [carriedNames])).trans h1)
  have h2' : lookupName st168.env "%2" =
      some (.int 64 (BitVec.ofNat 64 l.maxInput)) :=
    (hlookTail "%2" (by simp [carriedNames])).trans
      ((hlook120 "%2" (by simp [carriedNames])).trans h2)
  have h3' : lookupName st168.env "%3" =
      some (.int 64 (BitVec.ofNat 64 l.maxDepth)) :=
    (hlookTail "%3" (by simp [carriedNames])).trans
      ((hlook120 "%3" (by simp [carriedNames])).trans h3)
  have h4' : lookupName st168.env "%4" =
      some (.int 64 (BitVec.ofNat 64 l.maxTokens)) :=
    (hlookTail "%4" (by simp [carriedNames])).trans
      ((hlook120 "%4" (by simp [carriedNames])).trans h4)
  have h5' : lookupName st168.env "%5" = some (.ptr fr.recv) :=
    (hlookTail "%5" (by simp [carriedNames])).trans
      ((hlook120 "%5" (by simp [carriedNames])).trans h5)
  have h6' : lookupName st168.env "%6" =
      some (.int 64 (BitVec.ofNat 64 fr.cap)) :=
    (hlookTail "%6" (by simp [carriedNames])).trans
      ((hlook120 "%6" (by simp [carriedNames])).trans h6)
  have h10' : lookupName st168.env "%10" = some (.ptr fr.tw) :=
    (hlookTail "%10" (by simp [carriedNames])).trans
      ((hlook120 "%10" (by simp [carriedNames])).trans h10)
  have h11' : lookupName st168.env "%11" = some (.ptr (fr.alloc + 80)) :=
    (hlookTail "%11" (by simp [carriedNames])).trans
      ((hlook120 "%11" (by simp [carriedNames])).trans h11)
  have h13' : lookupName st168.env "%13" = some (.ptr fr.carry) :=
    (hlookTail "%13" (by simp [carriedNames])).trans
      ((hlook120 "%13" (by simp [carriedNames])).trans h13)
  have h14' : lookupName st168.env "%14" = some (.ptr fr.masks) :=
    (hlookTail "%14" (by simp [carriedNames])).trans
      ((hlook120 "%14" (by simp [carriedNames])).trans h14)
  have h15' : lookupName st168.env "%15" = some (.ptr fr.xcarry) :=
    (hlookTail "%15" (by simp [carriedNames])).trans
      ((hlook120 "%15" (by simp [carriedNames])).trans h15)
  have h9' : lookupName st168.env "%9" = some (.ptr fr.xcount) :=
    (hlookTail "%9" (by simp [carriedNames])).trans
      ((hlook120 "%9" (by simp [carriedNames])).trans h9)
  have h12' : lookupName st168.env "%12" = some (.ptr (fr.alloc + 104)) :=
    (hlookTail "%12" (by simp [carriedNames])).trans
      ((hlook120 "%12" (by simp [carriedNames])).trans h12)
  have h17' : lookupName st168.env "%17" = some (.ptr (fr.alloc + 216)) :=
    (hlookTail "%17" (by simp [carriedNames])).trans
      ((hlook120 "%17" (by simp [carriedNames])).trans h17)
  have h47' : lookupName st168.env "%47" =
      some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) :=
    (hlookTail "%47" (by simp [carriedNames])).trans
      ((hlook120 "%47" (by simp [carriedNames])).trans h47)
  have h60' : lookupName st168.env "%60" = some (.ptr fr.arena.ep) :=
    (hlookTail "%60" (by simp [carriedNames])).trans
      ((hlook120 "%60" (by simp [carriedNames])).trans h60)
  have h64' : lookupName st168.env "%64" = some (.ptr fr.arena.xp) :=
    (hlookTail "%64" (by simp [carriedNames])).trans
      ((hlook120 "%64" (by simp [carriedNames])).trans h64)
  have h67' : lookupName st168.env "%67" = some (.ptr fr.arena.scratch) :=
    (hlookTail "%67" (by simp [carriedNames])).trans
      ((hlook120 "%67" (by simp [carriedNames])).trans h67)
  have h70' : lookupName st168.env "%70" = some (.ptr fr.arena.win) :=
    (hlookTail "%70" (by simp [carriedNames])).trans
      ((hlook120 "%70" (by simp [carriedNames])).trans h70)
  have h111At : lookupName env124 "%111" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) :=
    (hlook120 "%111" (by simp [carriedNames])).trans h111
  have h121' : lookupName st168.env "%121" =
      some (.int 1 (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0)) := by
    rw [h121T, h121A]
    exact congrArg some (by rw [evalICmp_eq_if])
  have h111' : lookupName st168.env "%111" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) :=
    h111T.trans h111At
  -- the endpoint reads at block 168's memory
  have htw : fr.tw = fr.alloc + 8 := rfl
  have h168mem : st168.mem = mem120 := hmem168.trans hmem124'
  have hdata168 : readBytes st168.mem fr.data bs.length = some bs := by
    rw [h168mem]; exact hdata120
  have hsink168 : readBytes st168.mem g 80 = some (sinkSource tail) := by
    rw [h168mem]; exact hsink120
  have hstaged168 : StageStaged bs fr st168.mem := by
    rw [h168mem]; exact hstaged
  have hd1 : RegionsApart fr.data bs.length (fr.alloc + 80) 24 := by
    rcases hadata with h | h
    · right; omega
    · left; omega
  have hd2 : RegionsApart fr.data bs.length fr.tw 40 := by
    rcases hadata with h | h
    · right; omega
    · left; omega
  have hd3 : RegionsApart fr.data bs.length (fr.tw + 40) 24 := by
    rcases hadata with h | h
    · right; omega
    · left; omega
  have hg1 : RegionsApart g 80 (fr.alloc + 80) 24 := by
    rcases hgalloc with h | h
    · left; omega
    · right; omega
  have hg2 : RegionsApart g 80 fr.tw 40 := by
    rcases hgalloc with h | h
    · left; omega
    · right; omega
  have hg3 : RegionsApart g 80 (fr.tw + 40) 24 := by
    rcases hgalloc with h | h
    · left; omega
    · right; omega
  have hdataB : readBytes (block168Mem st168.mem fr) fr.data bs.length = some bs :=
    block168Mem_read fr st168.mem hdata168 hd1 hd2 hd3
  have hsinkB : readBytes (block168Mem st168.mem fr) g 80 = some (sinkSource tail) :=
    block168Mem_read fr st168.mem hsink168 hg1 hg2 hg3
  -- the staged streams and count under block 168's writes
  have hepApart := epApartAlloc fr.arena habase
  have hxpApart := xpApartAlloc fr.arena habase
  have hlenE : (kEntryPositions bs).length ≤ fr.arena.epWords := by
    have h := kEntryPositions_length_le bs
    have hw : fr.arena.epWords = 64 * blocksOf bs.length + 8 := rfl
    omega
  have hlenX : (kEscapePositions bs).length ≤ fr.arena.xpWords := by
    have h := escapeGo_length_le bs (blocksOf bs.length) 0
    have hw : fr.arena.xpWords = 64 * blocksOf bs.length + 72 := rfl
    show (kEscapePositions bs).length ≤ fr.arena.xpWords
    unfold kEscapePositions
    omega
  have hepReadEq (j : Nat) (hj : j < (kEntryPositions bs).length) :
      readBytes (block168Mem st168.mem fr) (fr.arena.ep + 4 * j) 4 =
        readBytes st168.mem (fr.arena.ep + 4 * j) 4 := by
    refine block168Mem_readEq fr st168.mem ?_ ?_ ?_
    · exact apart_slot (apart_sub hepApart (by omega) (by omega))
        (by omega) (by omega)
    · exact apart_slot (apart_sub hepApart (by omega) (by omega))
        (by omega) (by omega)
    · exact apart_slot (apart_sub hepApart (by omega) (by omega))
        (by omega) (by omega)
  have hxpReadEq (j : Nat) (hj : j < (kEscapePositions bs).length) :
      readBytes (block168Mem st168.mem fr) (fr.arena.xp + 4 * j) 4 =
        readBytes st168.mem (fr.arena.xp + 4 * j) 4 := by
    refine block168Mem_readEq fr st168.mem ?_ ?_ ?_
    · exact apart_slot (apart_sub hxpApart (by omega) (by omega))
        (by omega) (by omega)
    · exact apart_slot (apart_sub hxpApart (by omega) (by omega))
        (by omega) (by omega)
    · exact apart_slot (apart_sub hxpApart (by omega) (by omega))
        (by omega) (by omega)
  have hepEq : readLanes32 (block168Mem st168.mem fr) fr.arena.ep
        (kEntryPositions bs).length =
      readLanes32 st168.mem fr.arena.ep (kEntryPositions bs).length :=
    JsonEntrySteps.readLanes32_congr _ _ _ _ (fun j hj => hepReadEq j hj)
  have hxpEq : readLanes32 (block168Mem st168.mem fr) fr.arena.xp
        (kEscapePositions bs).length =
      readLanes32 st168.mem fr.arena.xp (kEscapePositions bs).length :=
    JsonEntrySteps.readLanes32_congr _ _ _ _ (fun j hj => hxpReadEq j hj)
  have hxcEq : readBytes (block168Mem st168.mem fr) fr.xcount 8 =
      readBytes st168.mem fr.xcount 8 := by
    have hxc : fr.xcount = fr.alloc := rfl
    refine block168Mem_readEq fr st168.mem ?_ ?_ ?_
    · rw [hxc]; left; omega
    · rw [hxc, htw]; left; omega
    · rw [hxc, htw]; left; omega
  have hstagedB : StageStaged bs fr (block168Mem st168.mem fr) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hepEq]; exact hstaged168.1
    · rw [hxpEq]; exact hstaged168.2.1
    · rw [hxcEq]; exact hstaged168.2.2
  -- block 168's control effect
  obtain ⟨stB, hcodeB, hpcB, h169B, h170B, hmemB, hterm, -, -⟩ :=
    block168_control (stageCallsUtf8 fr.base fr.arena.win) st168 hpc168' hpre168 h121'
      h111' h2' h3' h4' h5' h6' h0' h1' h11' h10' h13' h14' h15'
      (fun w a => stageCallsUtf8_lifetime_end fr.base fr.arena.win w a st168.next st168.mem)
      (by
        show stageCallsUtf8 fr.base fr.arena.win "llvm.memset.p0.i64"
          [.ptr (fr.tw + 40), .int 8 (BitVec.ofInt 8 0), .int 64 (BitVec.ofInt 64 24),
           .int 1 (BitVec.ofInt 1 0)] (block168MemPre st168.mem fr) st168.next =
          some ⟨voidRet, block168Mem st168.mem fr, st168.next⟩
        exact stageCallsUtf8_memset24 _ _ _ _ _)
  -- the walk cells at the writer block's state
  have hcellsB : WalkCells fr stB := by
    have hcf (n : String) (hn : n ∈ walkCellList) :
        lookupName stB.env n = lookupName st168.env n :=
      denoteCode_lookupName _ _ n (p168_cellfree hn) st168 stB hcodeB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hcf "%10" (by decide)).trans h10'
    · exact (hcf "%9" (by decide)).trans h9'
    · exact (hcf "%0" (by decide)).trans h0'
    · exact (hcf "%70" (by decide)).trans h70'
    · exact (hcf "%1" (by decide)).trans h1'
    · exact (hcf "%60" (by decide)).trans h60'
    · exact (hcf "%111" (by decide)).trans h111'
    · exact h170B
    · exact (hcf "%64" (by decide)).trans h64'
    · exact (hcf "%67" (by decide)).trans h67'
    · exact (hcf "%47" (by decide)).trans h47'
    · exact (hcf "%11" (by decide)).trans h11'
    · exact (hcf "%17" (by decide)).trans h17'
    · exact (hcf "%12" (by decide)).trans h12'
  -- the terminator's branch
  have heval : evalOperand stB (.reg "%169") =
      some (.int 1 (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0)) :=
    evalOperand_reg_of stB.env stB "%169" _ h169B
  have hfind168 : tapeStagingFunction.findBlock st168.pc = some p168 := by
    rw [hpc168']
    exact findBlock_168
  let post := Path.append (Path.append pT p120p) pTail
  rcases bitVec1_eq_zero_or_one
      (if kQuotePrefix bs (blocksOf bs.length) = 0 then 1 else 0) with hz | ho
  · -- `%169 = 0`: the prefilter
    let stF : State := { stB with pc := "180", pre := some stB.pc }
    have hcellsF : WalkCells fr stF := hcellsB.setPc stF.pc stF.pre
    have hqne : kQuotePrefix bs (blocksOf bs.length) ≠ 0 := by
      intro hq0
      rw [hq0] at hz
      exact absurd hz (by decide)
    have hquoteF : (kQuotePrefix bs (blocksOf bs.length) = 0 ↔ stF.pc = "202") := by
      refine ⟨fun hq0 => absurd hq0 hqne, ?_⟩
      intro hpc
      exfalso
      simpa [stF] using hpc
    have hstep : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
        st168 = .jump stF := by
      rw [step_of_block hfind168 hcodeB]
      show execTerm stB p168.term = .jump stF
      rw [show p168.term = .condbr (.reg "%169") "202" "180" from rfl,
        JsonEntrySteps.execTerm_condbr_false heval hz]
    refine ⟨st168, stF, Path.append post (Path.step trivial hstep (Path.nil _)),
      ?_, hpc168', hpre168, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- budget: the loop's bound, the accepted step, the tail and the writer
      rw [Path.length_append, Path.length_append, Path.length_append]
      simp only [Path.length, hlenT]
      have h120' : p120p.length ≤ 1 := by simpa [utf8Budget] using hlen120
      simp only [utf8Budget, tailBudgetB, stageGateBudget] at hlenLoop hlenTail ⊢
      omega
    · show stF.pre = some "168"
      simp [stF, hpcB]
    · simpa [stF] using h169B
    · simpa [stF] using h170B
    · show stF.mem = block168Mem st168.mem fr
      simpa [stF] using hmemB
    · show readBytes stF.mem fr.tw 64 = some (writerBytes fr)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact block168Mem_tw fr st168.mem
    · show readBytes stF.mem (fr.alloc + 80) 24 = some (limitBytes l)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact block168Mem_limits fr st168.mem
    · exact hcellsF
    · show readBytes stF.mem fr.data bs.length = some bs
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hdataB
    · exact hquoteF
    · show StageStaged bs fr stF.mem
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hstagedB
    · show readBytes stF.mem g 80 = some (sinkSource tail)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hsinkB
  · -- `%169 = 1`: the walk call
    let stF : State := { stB with pc := "202", pre := some stB.pc }
    have hcellsF : WalkCells fr stF := hcellsB.setPc stF.pc stF.pre
    have hq0 : kQuotePrefix bs (blocksOf bs.length) = 0 := by
      by_contra hq
      rw [if_neg hq] at ho
      exact absurd ho (by decide)
    have hquoteF : (kQuotePrefix bs (blocksOf bs.length) = 0 ↔ stF.pc = "202") := by
      refine ⟨fun _ => by simp [stF], fun _ => hq0⟩
    have hstep : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
        st168 = .jump stF := by
      rw [step_of_block hfind168 hcodeB]
      show execTerm stB p168.term = .jump stF
      rw [show p168.term = .condbr (.reg "%169") "202" "180" from rfl,
        JsonEntrySteps.execTerm_condbr_true heval ho]
    refine ⟨st168, stF, Path.append post (Path.step trivial hstep (Path.nil _)),
      ?_, hpc168', hpre168, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [Path.length_append, Path.length_append, Path.length_append]
      simp only [Path.length, hlenT]
      have h120' : p120p.length ≤ 1 := by simpa [utf8Budget] using hlen120
      simp only [utf8Budget, tailBudgetB, stageGateBudget] at hlenLoop hlenTail ⊢
      omega
    · show stF.pre = some "168"
      simp [stF, hpcB]
    · simpa [stF] using h169B
    · simpa [stF] using h170B
    · show stF.mem = block168Mem st168.mem fr
      simpa [stF] using hmemB
    · show readBytes stF.mem fr.tw 64 = some (writerBytes fr)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact block168Mem_tw fr st168.mem
    · show readBytes stF.mem (fr.alloc + 80) 24 = some (limitBytes l)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact block168Mem_limits fr st168.mem
    · exact hcellsF
    · show readBytes stF.mem fr.data bs.length = some bs
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hdataB
    · exact hquoteF
    · show StageStaged bs fr stF.mem
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hstagedB
    · show readBytes stF.mem g 80 = some (sinkSource tail)
      rw [show stF.mem = block168Mem st168.mem fr from by simpa [stF] using hmemB]
      exact hsinkB

#print axioms evalICmp_eq_if -- expected: [propext]
#print axioms readBytes_padded_of_window -- expected: [propext, Quot.sound]
#print axioms utf8WinPrefix_of_stage_ok -- expected: [propext, Quot.sound]
#print axioms kTailComplete_of_stage_ok -- expected: [propext, Quot.sound]
#print axioms tapeStaging_postLoop_safe -- expected: [propext]
#print axioms postLoop_safe -- expected: [propext, Quot.sound]
#print axioms cellFree_lookup -- expected: [propext, Quot.sound]
#print axioms execTerm_jump_pre -- expected: [propext, Quot.sound]
#print axioms execTerm_jump_env -- expected: [propext, Quot.sound]
#print axioms execTerm_jump_targets -- expected: [propext, Quot.sound]
#print axioms step_jump_pre -- expected: [propext, Quot.sound]
#print axioms Path.eq_of_length_zero -- expected: [propext, Classical.choice, Quot.sound]
#print axioms Path.length_le_one_pre -- expected: [propext, Classical.choice, Quot.sound]
#print axioms path_carried -- expected: [propext, Quot.sound]
#print axioms stageCallsUtf8_lifetime_end -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageCallsUtf8_memset24 -- expected: [propext, Classical.choice, Quot.sound]
#print axioms staging_utf8_success_final -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
