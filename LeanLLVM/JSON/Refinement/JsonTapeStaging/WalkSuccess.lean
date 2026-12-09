/-
The staging slice's walk-call row.

`staging_walk_success` composes the accepted staging chain to the walk call at
block `202`.  The loop exit is `stageLoop_run_exit`'s single state; the accepted
UTF-8 call, the tail walk and block `168` are `staging_utf8_success_final`'s,
extended with the fourteen walk cells and the document read at its endpoint; the
quote accumulator decides the edge:

* `kQuotePrefix = 0` means no quote lane was seen, so block `168` jumps directly
  to `202`, the model's `anyHi` is false, and block `202`'s phi selects zero;
* `kQuotePrefix ≠ 0` means block `168` jumps to `180`, where the prefilter scans
  the document for `0xB7`/`0xBF` and reaches `202` with the model's byte
  predicate as its result.

Block `202`'s own seven instructions are then executed: the phi selects the
entering edge, the store writes `%203` at `fr.tw + 64`, the sink record is
copied and its first field replaced with `%10`, and the fourteen walk argument
cells are bound.  `%170`, the entry-position argument block `168` carries, and
`%205`, the escape count the prefix loads, are re-exposed individually at `st'`
(`%205` is not one of the fourteen cells).  The row stops at the walk call; the
walk's contract and the post-walk status packing are above it.

**The sink inputs.**  The fixture's `@__const.leanllvm_json_tape.sink` global is
not bound by `EntryState` and its initializer is dropped by the parser, so the
row takes the global's address, its eighty bytes and its separation from the
`any_hi` word as hypotheses: they are the fixture's pinned inputs, not staging
facts.

**The bound.**  The staging chain's bound, the prefilter's own linear scan term
and block `202`'s `denoteCode` bound (`block202Budget`).  The scan is
`Ω(bs.length)` steps, so a constant could not cover the `180` edge.

**Axiom expectations.**  Each theorem is pinned at the end of the module; the
observed set is reported there.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8SuccessFinal
import LeanLLVM.JSON.Refinement.JsonTapeStaging.LoopWindow
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Dispatch
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Prefilter
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkEnv
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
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

/-! ### Budgets -/

/-- Block `202`'s `denoteCode` bound: the seven-instruction prefix is one
`denoteCode` run, and the walk call after it is the walk lane's. -/
def block202Budget : Nat := 1


/-! ### The `%203 = anyHi` bridge

Block `168`'s quote accumulator is `kQuotePrefix`.  The model's `anyHi` is the
conjunction of "a quote lane was seen" and "a `0xB7`/`0xBF` byte occurs"; block
`202`'s phi selects one on the prefilter's hit edges and zero on the miss edges
(including block `168`'s direct `202` edge). -/

/-- The first conjunct of the model's `anyHi`: a quote lane in some block. -/
def quoteAny (bs : List UInt8) : Bool :=
  (List.range (blocksOf bs.length)).any (fun i => decide (quoteWord bs i ≠ 0))

/-- The model's noncharacter byte predicate: a `0xB7` or `0xBF` byte. -/
def noncharByte (bs : List UInt8) : Bool :=
  bs.any (fun c => c = 0xB7 || c = 0xBF)

theorem anyHi_eq (bs : List UInt8) :
    anyHi bs = (quoteAny bs && noncharByte bs) := rfl

/-- A fold of `|||` is zero exactly when every folded word is zero. -/
theorem foldl_or_eq_zero (l : List Nat) (a : BitVec 64) (f : Nat → BitVec 64) :
    l.foldl (fun acc t => acc ||| f t) a = 0 ↔ a = 0 ∧ ∀ t ∈ l, f t = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons t rest ih =>
      rw [List.foldl_cons, ih]
      constructor
      · rintro ⟨h, hrest⟩
        have hor := (BitVec.or_eq_zero_iff).mp h
        refine ⟨hor.1, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hor.2
        · exact hrest x hx
      · rintro ⟨ha, hall⟩
        exact ⟨(BitVec.or_eq_zero_iff).mpr ⟨ha, hall t (by simp)⟩,
          fun x hx => hall x (by simp [hx])⟩

/-- The quote accumulator is zero exactly when every block's quote word is. -/
theorem kQuotePrefix_eq_zero_iff (bs : List UInt8) (i : Nat) :
    kQuotePrefix bs i = 0 ↔ ∀ t ∈ List.range i, quoteWord bs t = 0 := by
  unfold kQuotePrefix
  rw [foldl_or_eq_zero]
  simp

/-- A quote lane anywhere is exactly a non-zero quote accumulator. -/
theorem quoteAny_eq_true_iff (bs : List UInt8) :
    quoteAny bs = true ↔ kQuotePrefix bs (blocksOf bs.length) ≠ 0 := by
  constructor
  · intro h
    rw [quoteAny, List.any_eq_true] at h
    rintro hzero
    obtain ⟨i, hi, hd⟩ := h
    have hall := (kQuotePrefix_eq_zero_iff bs (blocksOf bs.length)).1 hzero
    have hz : quoteWord bs i = 0 := hall i hi
    rw [hz] at hd
    exact absurd hd (by decide)
  · intro hne
    rw [quoteAny]
    by_contra hany
    have hf : (List.range (blocksOf bs.length)).any
        (fun i => decide (quoteWord bs i ≠ 0)) = false := by
      rw [Bool.eq_false_iff]
      exact hany
    rw [List.any_eq_false] at hf
    have hall : ∀ t ∈ List.range (blocksOf bs.length), quoteWord bs t = 0 := by
      intro t ht
      have h := hf t ht
      simpa [decide_eq_false_iff_not] using h
    exact hne ((kQuotePrefix_eq_zero_iff bs (blocksOf bs.length)).2 hall)

/-- A zero quote accumulator makes the model's `anyHi` false. -/
theorem anyHi_eq_false_of_kQuotePrefix_eq_zero {bs : List UInt8}
    (hq : kQuotePrefix bs (blocksOf bs.length) = 0) : anyHi bs = false := by
  have hany : quoteAny bs = false := by
    rw [Bool.eq_false_iff]
    intro ht
    exact (quoteAny_eq_true_iff bs).1 ht hq
  rw [anyHi_eq, hany]
  rfl

/-- A non-zero quote accumulator leaves the model's `anyHi` as the byte
predicate the prefilter computes. -/
theorem anyHi_eq_nonchar_of_kQuotePrefix_ne_zero {bs : List UInt8}
    (hq : kQuotePrefix bs (blocksOf bs.length) ≠ 0) :
    anyHi bs = noncharByte bs := by
  have hany : quoteAny bs = true := (quoteAny_eq_true_iff bs).2 hq
  rw [anyHi_eq, hany]
  rfl

/-! ### The phi's edge values -/

theorem phiIncoming_168 :
    phiIncoming "168" stage202Phi = some (.imm (.int 32 0)) := by decide

theorem phiIncoming_186 :
    phiIncoming "186" stage202Phi = some (.imm (.int 32 0)) := by decide

theorem phiIncoming_199 :
    phiIncoming "199" stage202Phi = some (.imm (.int 32 0)) := by decide

theorem phiIncoming_188 :
    phiIncoming "188" stage202Phi = some (.imm (.int 32 1)) := by decide

theorem phiIncoming_195 :
    phiIncoming "195" stage202Phi = some (.imm (.int 32 1)) := by decide

/-- A prefilter hit selects one in block `202`'s phi. -/
theorem prefilterHit_phi {st : State} (h : prefilterHit st) :
    ∃ pred, st.pre = some pred ∧
      phiIncoming pred stage202Phi = some (.imm (.int 32 1)) := by
  rcases h with h | h
  · exact ⟨"188", h, phiIncoming_188⟩
  · exact ⟨"195", h, phiIncoming_195⟩

/-- A prefilter miss selects zero in block `202`'s phi. -/
theorem prefilterMiss_phi {st : State} (h : prefilterMiss st) :
    ∃ pred, st.pre = some pred ∧
      phiIncoming pred stage202Phi = some (.imm (.int 32 0)) := by
  rcases h with h | h
  · exact ⟨"186", h, phiIncoming_186⟩
  · exact ⟨"199", h, phiIncoming_199⟩

/-! ### The post-loop call facts under the resolving environment -/

/-- `lifetime.start` under `stageCallsUtf8`: the unit is not the marker, so the
plain environment answers. -/
theorem stageCallsUtf8_lifetime_start (arena win : Nat) (v : Int) (a : Nat)
    (mem : Mem) (next : Nat) :
    stageCallsUtf8 arena win "llvm.lifetime.start.p0"
        [.int 64 (BitVec.ofInt 64 v), .ptr a] mem next =
      some ⟨voidRet, mem, next⟩ := by
  simp [stageCallsUtf8, utf8Symbol, stageCalls]

/- The plain environment's `memcpy`: the specific symbol comparisons are
discharged one at a time, so the if-chain is never handed to `whnf`. -/
theorem stageCalls_memcpy (arena win : Nat) (d s : Nat) (bytes : List UInt8)
    (mem : Mem) (next : Nat) (hread : readBytes mem s 80 = some bytes) :
    stageCalls arena win "llvm.memcpy.p0.p0.i64"
        [.ptr d, .ptr s, .int 64 (BitVec.ofInt 64 80),
         .int 1 (BitVec.ofInt 1 0)] mem next =
      some ⟨voidRet, writeBytes mem d bytes, next⟩ := by
  have h80 : (BitVec.ofInt 64 80).toNat = 80 := by decide
  unfold stageCalls
  dsimp only
  rw [if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "malloc")),
      if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "free")),
      if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "llvm.umax.i64")),
      if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "llvm.lifetime.start.p0")),
      if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "llvm.lifetime.end.p0")),
      if_neg (by decide : ¬ ("llvm.memcpy.p0.p0.i64" = "llvm.memset.p0.i64")),
      if_pos (by decide : ("llvm.memcpy.p0.p0.i64" = "llvm.memcpy.p0.p0.i64"))]
  simp only [h80, hread]

/-- The eighty-byte `memcpy`: the plain environment reads the source and writes
it at the destination. -/
theorem stageCallsUtf8_memcpy80 (arena win : Nat) (d g : Nat) (bytes : List UInt8)
    (mem : Mem) (next : Nat) (hread : readBytes mem g 80 = some bytes)
    (hlen : bytes.length = 80) :
    stageCallsUtf8 arena win "llvm.memcpy.p0.p0.i64"
        [.ptr d, .ptr g, .int 64 (BitVec.ofInt 64 80), .int 1 (BitVec.ofInt 1 0)]
        mem next = some ⟨voidRet, writeBytes mem d bytes, next⟩ := by
  have hne : ¬ ("llvm.memcpy.p0.p0.i64" = utf8Symbol) := by
    simp [utf8Symbol]
  unfold stageCallsUtf8
  dsimp only
  rw [if_neg hne]
  exact stageCalls_memcpy arena win d g bytes mem next (by simpa using hread)

/-! ### The walk-call row -/

/-- A read framed past block 202's three writes. -/
theorem stage202Mem_readEq {l : Limits} {bs : List UInt8} {fr : StageFrame l bs}
    {s : State} {tw : Nat} {v : BitVec 32} {sink : Nat} {tail : List UInt8} {a k : Nat}
    (htail : tail.length = 72)
    (h1 : RegionsApart a k (tw + 64) 4)
    (h2 : RegionsApart a k sink 80)
    (h3 : RegionsApart a k sink 8) :
    readBytes (stage202Mem3 s tw v sink tail) a k = readBytes s.mem a k := by
  unfold stage202Mem3 stage202Mem2 stage202Mem1
  rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ sink a k
        (by rcases h3 with h | h
            · left; simpa [wordBytes, natToBytes_length] using h
            · right; simpa [wordBytes, natToBytes_length] using h),
      JsonEntrySteps.readBytes_writeBytes_frame _ _ sink a k
        (by rcases h2 with h | h
            · left; simpa using h
            · right; simpa [sinkSource_length tail htail] using h),
      JsonEntrySteps.readBytes_writeBytes_frame _ _ (tw + 64) a k
        (by rcases h1 with h | h
            · left; simpa using h
            · right; simpa [natToBytes_length] using h)]

/- **Block 202's write set preserves the staged streams and the escape count.**
The three writes (`%203` at `tw + 64`, the sink initializer at `alloc + 216`,
and the writer pointer at the sink) lie inside the slot block or at the sink,
while the arena and `xcount` reads framed here are outside them. -/
theorem stage202Mem_agree {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (sF : State) {v : BitVec 32} {tail : List UInt8}
    (htail : tail.length = 72)
    (habase : RegionsApart fr.alloc 296 fr.base (arenaBytes bs))
    (hxc : fr.xcount = fr.alloc) (htw : fr.tw = fr.alloc + 8)
    (hstaged : StageStaged bs fr sF.mem) :
    StageStaged bs fr (stage202Mem3 sF fr.tw v (fr.alloc + 216) tail) := by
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
  constructor
  · rw [show readLanes32 (stage202Mem3 sF fr.tw v (fr.alloc + 216) tail)
        fr.arena.ep (kEntryPositions bs).length =
      readLanes32 sF.mem fr.arena.ep (kEntryPositions bs).length from by
      apply JsonEntrySteps.readLanes32_congr (m := sF.mem)
        (m' := stage202Mem3 sF fr.tw v (fr.alloc + 216) tail)
        (addr := fr.arena.ep) (n := (kEntryPositions bs).length)
      intro j hj
      refine stage202Mem_readEq (l := l) (bs := bs) (fr := fr) (htail := htail) ?_ ?_ ?_
      · exact apart_slot (apart_sub hepApart (by omega) (by omega)) (by omega) (by omega)
      · exact apart_slot (apart_sub hepApart (by omega) (by omega)) (by omega) (by omega)
      · exact apart_slot (apart_sub hepApart (by omega) (by omega)) (by omega) (by omega)]
    exact hstaged.1
  · constructor
    · rw [show readLanes32 (stage202Mem3 sF fr.tw v (fr.alloc + 216) tail)
          fr.arena.xp (kEscapePositions bs).length =
        readLanes32 sF.mem fr.arena.xp (kEscapePositions bs).length from by
        apply JsonEntrySteps.readLanes32_congr (m := sF.mem)
          (m' := stage202Mem3 sF fr.tw v (fr.alloc + 216) tail)
          (addr := fr.arena.xp) (n := (kEscapePositions bs).length)
        intro j hj
        refine stage202Mem_readEq (l := l) (bs := bs) (fr := fr) (htail := htail) ?_ ?_ ?_
        · exact apart_slot (apart_sub hxpApart (by omega) (by omega)) (by omega) (by omega)
        · exact apart_slot (apart_sub hxpApart (by omega) (by omega)) (by omega) (by omega)
        · exact apart_slot (apart_sub hxpApart (by omega) (by omega)) (by omega) (by omega)]
      exact hstaged.2.1
    · rw [show readBytes (stage202Mem3 sF fr.tw v (fr.alloc + 216) tail) fr.xcount 8 =
          readBytes sF.mem fr.xcount 8 from by
        refine stage202Mem_readEq (l := l) (bs := bs) (fr := fr) (htail := htail) ?_ ?_ ?_
        · rw [hxc, htw]; left; omega
        · rw [hxc]; left; omega
        · rw [hxc]; left; omega]
      exact hstaged.2.2

/-- **The staging slice's walk-call row.**  From the staging frame and the sink
global's pinned bytes, the accepted staging chain, the UTF-8 success tail and
block 168 reach `"202"`; the clean edge enters block 202 directly and the quote
edge runs the prefilter, so `%203` is the model's `anyHi` on both.  Block 202's
seven instructions then bind the twelve walk arguments at `st'`, whose
`WalkEntrySupply` is the walk lane's entry; the document read at `fr.data` and
the sink, writer and limits reads are carried past the block's three writes,
and `%170`'s entry-position value and `%205`'s escape count are read back beside
them. -/
theorem staging_walk_success (bs : List UInt8) (s : Staged)
    {fr : StageFrame Limits.default bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage Limits.default bs = .ok s)
    (hpos : 0 < bs.length) (hmaxTokens : bs.length ≤ Limits.default.maxTokens)
    (hbound : bs.length ≤ 2 ^ 30 - 1) (hmax : bs.length ≤ Limits.default.maxInput)
    (hmaxlt : Limits.default.maxInput < 2 ^ 64) (hlen64 : bs.length < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    {tail : List UInt8} (htail : tail.length = 72)
    {g : Nat}
    (hsink0 : readBytes mem g 80 = some (sinkSource tail))
    (hgout : RegionsApart g 80 fr.out 48)
    (hgbase : RegionsApart g 80 fr.base (arenaBytes bs))
    (hgalloc : RegionsApart g 80 fr.alloc 296) :
    ∃ (st st' : State)
      (p : Path (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (walkStartState fr mem g) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + utf8Budget bs.length
        + tailBudgetB bs.length + 21 + prefilterBudget bs.length + block202Budget ∧
      st.pc = "202" ∧
      denoteCode (stageCallsUtf8 fr.base fr.arena.win) stage202Instrs st = some st' ∧
      st'.pc = "202" ∧
      lookupName st'.env "%203" = some (.int 32 (if anyHi bs then 1 else 0)) ∧
      readBytes st'.mem (fr.tw + 64) 4 =
        some (natToBytes (if anyHi bs then 1 else 0) 4) ∧
      WalkEntrySupply Limits.default bs fr st' ∧
      readBytes st'.mem fr.data bs.length = some bs ∧
      readBytes st'.mem (fr.alloc + 216) 80 = some (sinkBytes fr tail) ∧
      readBytes st'.mem fr.tw 64 = some (writerBytes fr) ∧
      readBytes st'.mem (fr.alloc + 80) 24 = some (limitBytes Limits.default) ∧
      lookupName st'.env "%170" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st'.env "%205" =
        some (.int 64 (BitVec.ofNat 64 (kEscapePositions bs).length)) := by
  have hnotBom := notBom_of_stage_ok hstage
  have hpre' := hpre
  obtain ⟨hdatamem, houtmem, hxcmem, hxcarrymem, hcarrymem, hdout, hdbase, hobase,
    hadata, haout, habase, hbytes⟩ := hpre'
  obtain ⟨st120, p120, hlen120, hpc120, hpre120, hstaged, h88, h111, h69, hwindow,
    h0, h70, h1, h60, h64, h67, h47, h11, h17, h12, h10, h13, h14, h15, h2, h3,
    h4, h5, h6, h9, hframe120⟩ :=
    stageLoop_run_exit Limits.default bs fr.arena fr mem hpre hbound hpos hmax hmaxlt
      hnotBom hbase0 halloc hbase
  obtain ⟨st168, stC, pC, hlenC, hpc168, hpre168, hpcC, hpreC, h169, h170, hmemC,
    hw64C, hlimC, hcellsC, hdataC, hquoteC, hstagedC, hsinkC⟩ :=
    staging_utf8_success_final Limits.default bs s hpre hstage hpos hmaxTokens hbound
      hmax hmaxlt hlen64 hbase0 halloc hbase p120 hlen120 hpc120 hpre120 hstaged h88
      h111 hwindow h1 h70 h0 h2 h3 h4 h5 h6 h10 h11 h13 h14 h15 h9 h60 h64 h12 h17
      h47 h67 hframe120 htail hsink0 hgout hgbase hgalloc
  -- restart the accepted path at the global-bearing start
  let ext := Path.envExtendTrue pC (walkStartState fr mem g) (walkStart_lift fr mem g)
  have hlenProj : ext.2.1.length = pC.length :=
    Path.length_envExtendTrue pC _ _
  obtain ⟨stL, pL, hLiftUp⟩ := ext
  have hLift : Lift stC stL := hLiftUp.down
  have hlenL : pL.length = pC.length := hlenProj
  have hpcEq : stL.pc = stC.pc := hLift.2
  have hpreEq : stC.pre = stL.pre := hLift.1.2.2.1
  have hmemEq : stC.mem = stL.mem := hLift.1.1
  have hnextEq : stC.next = stL.next := hLift.1.2.1
  have hpreL : stL.pre = some "168" := hpreEq.symm.trans hpreC
  have hdataL : readBytes stL.mem fr.data bs.length = some bs := by
    rw [← hmemEq]; exact hdataC
  have hsinkL : readBytes stL.mem g 80 = some (sinkSource tail) := by
    rw [← hmemEq]; exact hsinkC
  have hstagedL : StageStaged bs fr stL.mem := by
    rw [← hmemEq]; exact hstagedC
  have hw64L : readBytes stL.mem fr.tw 64 = some (writerBytes fr) := by
    rw [← hmemEq]; exact hw64C
  have hlimL : readBytes stL.mem (fr.alloc + 80) 24 = some (limitBytes Limits.default) := by
    rw [← hmemEq]; exact hlimC
  have hglobL : lookupName stL.env sinkName = some (.ptr g) :=
    Path.envGlobal pL (v := .ptr g) (walkStartState_glob fr mem g)
  -- the carried cells at the lifted endpoint
  have hcellL (n : String) (hn : n ∈ walkRegNames) {v : Value}
      (hv : lookupName stC.env n = some v) : lookupName stL.env n = some v :=
    (hLift.1.2.2.2 n hn).symm.trans hv
  obtain ⟨c10, c9, c0, c70, c1, c60, c111, c170, c64, c67, c47, c11, c17, c12⟩ :=
    hcellsC
  have hcellsL : WalkCells fr stL :=
    ⟨hcellL "%10" (by decide) c10, hcellL "%9" (by decide) c9,
     hcellL "%0" (by decide) c0, hcellL "%70" (by decide) c70,
     hcellL "%1" (by decide) c1, hcellL "%60" (by decide) c60,
     hcellL "%111" (by decide) c111, hcellL "%170" (by decide) c170,
     hcellL "%64" (by decide) c64, hcellL "%67" (by decide) c67,
     hcellL "%47" (by decide) c47, hcellL "%11" (by decide) c11,
     hcellL "%17" (by decide) c17, hcellL "%12" (by decide) c12⟩
  -- finish: block 202's prefix from any `"202"` entry with the phi's word
  have finish : ∀ (sF : State) (pred : String) (v : BitVec 32),
      (hpcF : sF.pc = "202") → sF.pre = some pred →
      phiIncoming pred stage202Phi = some (.imm (.int 32 v)) →
      v = (if anyHi bs then 1 else 0) →
      WalkCells fr sF → lookupName sF.env sinkName = some (.ptr g) →
      readBytes sF.mem g 80 = some (sinkSource tail) →
      StageStaged bs fr sF.mem →
      readBytes sF.mem fr.data bs.length = some bs →
      readBytes sF.mem fr.tw 64 = some (writerBytes fr) →
      readBytes sF.mem (fr.alloc + 80) 24 = some (limitBytes Limits.default) →
      ∃ st', denoteCode (stageCallsUtf8 fr.base fr.arena.win) stage202Instrs sF = some st' ∧
        st'.pc = "202" ∧
        lookupName st'.env "%203" = some (.int 32 (if anyHi bs then 1 else 0)) ∧
        readBytes st'.mem (fr.tw + 64) 4 =
          some (natToBytes (if anyHi bs then 1 else 0) 4) ∧
        WalkEntrySupply Limits.default bs fr st' ∧
        readBytes st'.mem fr.data bs.length = some bs ∧
        readBytes st'.mem (fr.alloc + 216) 80 = some (sinkBytes fr tail) ∧
        readBytes st'.mem fr.tw 64 = some (writerBytes fr) ∧
        readBytes st'.mem (fr.alloc + 80) 24 = some (limitBytes Limits.default) ∧
        lookupName st'.env "%170" =
          some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
        lookupName st'.env "%205" =
          some (.int 64 (BitVec.ofNat 64 (kEscapePositions bs).length)) := by
    intro sF pred v hpcF hpred hinc hv hcellsF hglobF hsinkF hstagedF hdataF hw64F hlimF
    have hglF : RegionsApart (fr.tw + 64) 4 g 80 :=
      regionsApart_tw64_global fr hgalloc
    have hslF : RegionsApart (fr.tw + 64) 4 (fr.alloc + 216) 80 := by
      have htw : fr.tw = fr.alloc + 8 := rfl
      left; omega
    have hsxF : RegionsApart fr.xcount 8 (fr.alloc + 216) 80 := by
      have hxc : fr.xcount = fr.alloc := rfl
      rw [hxc]; left; omega
    have hstxF : RegionsApart fr.xcount 8 (fr.tw + 64) 4 := by
      have hxc : fr.xcount = fr.alloc := rfl
      have htw : fr.tw = fr.alloc + 8 := rfl
      rw [hxc, htw]; left; omega
    have hsinkMem : readBytes (stage202Mem1 sF fr.tw v) g 80 =
        some (sinkSource tail) := by
      rw [JsonEntrySteps.readBytes_writeBytes_frame _ _ (fr.tw + 64) g 80
        (by
          rcases hglF with h | h
          · right; simpa [natToBytes_length] using h
          · left; simpa using h)]
      exact hsinkF
    have hx0F : readBytes sF.mem fr.xcount 8 =
        some (wordBytes 8 (kEscapePositions bs).length) := hstagedF.2.2
    have heF : (kEscapePositions bs).length < 2 ^ 64 :=
      kEscapePositions_length_lt bs hbound
    obtain ⟨st', hden, hpc', h203, h204, h205, hstore, hs80, hs8, henv, hmemS⟩ :=
      stage202_prefix_denote (stageCallsUtf8 fr.base fr.arena.win) sF.env sF
        hpred hinc hcellsF.tw hcellsF.slot216 hglobF hcellsF.xcount htail hsinkF
        hx0F heF
        (stageCallsUtf8_lifetime_start fr.base fr.arena.win 80 (fr.alloc + 216)
          (stage202Mem1 sF fr.tw v) sF.next)
        (stageCallsUtf8_memcpy80 fr.base fr.arena.win (fr.alloc + 216) g
          (sinkSource tail) (stage202Mem1 sF fr.tw v) sF.next hsinkMem
          (sinkSource_length tail htail))
        hglF hslF hsxF hstxF
    have hden' : denoteCode (stageCallsUtf8 fr.base fr.arena.win) stage202Instrs sF =
        some st' := by simpa [stateAt] using hden
    -- the walk cells at `st'`
    have hcell' (n : String) (hn5 : n ≠ "%205") (hn4 : n ≠ "%204") (hn3 : n ≠ "%203")
        {val : Value} (hv : lookupName sF.env n = some val) :
        lookupName st'.env n = some val := by
      rw [henv]
      exact (lookup_stage202Env3_other (e := (kEscapePositions bs).length)
        (tw := fr.tw) (v := v) (env := sF.env) hn5 hn4 hn3).trans hv
    -- the staged streams and count under block 202's writes
    have htw : fr.tw = fr.alloc + 8 := rfl
    have hxc : fr.xcount = fr.alloc := rfl
    have hstaged' : WalkStaged fr st'.mem := by
      rw [hmemS]
      exact ⟨(stage202Mem_agree fr sF htail habase hxc htw hstagedF).1,
        (stage202Mem_agree fr sF htail habase hxc htw hstagedF).2.1⟩
    have hvNat : (if anyHi bs then (1#32) else (0#32)).toNat =
        (if anyHi bs then (1 : Nat) else 0) := by
      split <;> simp
    refine ⟨st', hden', hpc'.trans hpcF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hv] using h203
    · simpa [hv, hvNat] using hstore
    · have hcount' : readBytes st'.mem fr.xcount 8 =
          some (wordBytes 8 (kEscapePositions bs).length) := by
        rw [hmemS]
        rw [stage202Mem_readEq (l := Limits.default) (bs := bs) (fr := fr)
          (sink := fr.alloc + 216) (tw := fr.tw) (htail := htail)
          (h1 := by rw [hxc, htw]; left; omega)
          (h2 := by rw [hxc]; left; omega)
          (h3 := by rw [hxc]; left; omega)]
        exact hstagedF.2.2
      refine ⟨hstaged', hcount', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hcell' "%0" (by decide) (by decide) (by decide) hcellsF.data0)
      · exact (hcell' "%70" (by decide) (by decide) (by decide) hcellsF.win)
      · exact (hcell' "%1" (by decide) (by decide) (by decide) hcellsF.n)
      · exact (hcell' "%60" (by decide) (by decide) (by decide) hcellsF.ep)
      · exact (hcell' "%111" (by decide) (by decide) (by decide) hcellsF.epLen)
      · exact (hcell' "%64" (by decide) (by decide) (by decide) hcellsF.xp)
      · exact (hcell' "%67" (by decide) (by decide) (by decide) hcellsF.scratch)
      · exact (hcell' "%47" (by decide) (by decide) (by decide) hcellsF.scratchBytes)
      · exact (hcell' "%11" (by decide) (by decide) (by decide) hcellsF.slot80)
      · exact (hcell' "%17" (by decide) (by decide) (by decide) hcellsF.slot216)
      · exact (hcell' "%12" (by decide) (by decide) (by decide) hcellsF.slot104)
    · -- the document read is outside the prefix's three writes
      have hdocTw : RegionsApart fr.data bs.length (fr.tw + 64) 4 := by
        rw [htw]
        rcases hadata with h | h
        · right; omega
        · left; omega
      have hdocSink : RegionsApart fr.data bs.length (fr.alloc + 216) 80 := by
        rcases hadata with h | h
        · right; omega
        · left; omega
      have hdocSink8 : RegionsApart fr.data bs.length (fr.alloc + 216) 8 := by
        rcases hadata with h | h
        · right; omega
        · left; omega
      rw [show st'.mem = stage202Mem3 sF fr.tw v (fr.alloc + 216) tail from hmemS]
      rw [stage202Mem_readEq (l := Limits.default) (bs := bs) (fr := fr) (s := sF)
        (tw := fr.tw) (v := v) (sink := fr.alloc + 216) (tail := tail)
        (a := fr.data) (k := bs.length) (htail := htail)
        (h1 := hdocTw) (h2 := hdocSink) (h3 := hdocSink8)]
      exact hdataF
    · simpa using hs80
    · rw [show st'.mem = stage202Mem3 sF fr.tw v (fr.alloc + 216) tail from hmemS]
      rw [stage202Mem_readEq (l := Limits.default) (bs := bs) (fr := fr) (htail := htail)
        (a := fr.tw) (k := 64) (sink := fr.alloc + 216) (tw := fr.tw)
        (h1 := by have htw : fr.tw = fr.alloc + 8 := rfl; left; omega)
        (h2 := by have htw : fr.tw = fr.alloc + 8 := rfl; left; omega)
        (h3 := by have htw : fr.tw = fr.alloc + 8 := rfl; left; omega)]
      exact hw64F
    · rw [show st'.mem = stage202Mem3 sF fr.tw v (fr.alloc + 216) tail from hmemS]
      rw [stage202Mem_readEq (l := Limits.default) (bs := bs) (fr := fr) (htail := htail)
        (a := fr.alloc + 80) (k := 24) (sink := fr.alloc + 216) (tw := fr.tw)
        (h1 := by have htw : fr.tw = fr.alloc + 8 := rfl; right; omega)
        (h2 := by left; omega)
        (h3 := by left; omega)]
      exact hlimF
    · exact (hcell' "%170" (by decide) (by decide) (by decide) hcellsF.epArg)
    · simpa using h205
  -- the clean edge
  rcases hpcC with hpc180 | hpc202
  · have hpc180L : stL.pc = "180" := hpcEq.trans hpc180
    have hqne : kQuotePrefix bs (blocksOf bs.length) ≠ 0 := by
      intro hq0
      have hp202 : stC.pc = "202" := hquoteC.mp hq0
      have : stL.pc = "202" := hpcEq.trans hp202
      rw [hpc180L] at this
      exact absurd this (by decide)
    have hany : anyHi bs = noncharByte bs := anyHi_eq_nonchar_of_kQuotePrefix_ne_zero hqne
    have hlimit := prefilter_limit hmax hbound
    obtain ⟨b, st202, pPre, hb, hplen, hpc202, hmem202, hhit, hmiss, hcells202⟩ :=
      staging_prefilter Limits.default bs (stageCallsUtf8 fr.base fr.arena.win) stL
        hpc180L hlimit hdataL hcellsL
    have hdata202 : readBytes st202.mem fr.data bs.length = some bs := by
      rw [hmem202]; exact hdataL
    have hsink202 : readBytes st202.mem g 80 = some (sinkSource tail) := by
      rw [hmem202]; exact hsinkL
    have hstaged202 : StageStaged bs fr st202.mem := by
      rw [hmem202]; exact hstagedL
    have hw64202 : readBytes st202.mem fr.tw 64 = some (writerBytes fr) := by
      rw [hmem202]; exact hw64L
    have hlim202 : readBytes st202.mem (fr.alloc + 80) 24 =
        some (limitBytes Limits.default) := by
      rw [hmem202]; exact hlimL
    have hglob202 : lookupName st202.env sinkName = some (.ptr g) := Path.envGlobal pPre hglobL
    let pAll := Path.append pL pPre
    have hlenAll : pAll.length = pL.length + pPre.length := Path.length_append _ _
    by_cases hbtrue : b = true
    · obtain ⟨pred, hpred, hinc⟩ := prefilterHit_phi (hhit hbtrue)
      have hbeq : (bs.any (fun c => decide (c = 0xB7) || decide (c = 0xBF))) =
          bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) := by
        simp [Bool.or_eq_true]
      have hanyT : anyHi bs = true := by
        rw [hany]
        show (bs.any (fun c => decide (c = 0xB7) || decide (c = 0xBF))) = true
        rw [hbeq, ← hb, hbtrue]
      have hv : ((if b then 1 else 0) : BitVec 32) = (if anyHi bs then 1 else 0) := by
        rw [hbtrue, hanyT]
      have hinc' : phiIncoming pred stage202Phi =
          some (.imm (.int 32 (if anyHi bs then 1 else 0))) := by
        rw [← hv]; simpa [hbtrue] using hinc
      obtain ⟨st', hden, hpc', h203, hstore, hsupply, hdoc', hs80, hw64', hlim', h170',
        h205f⟩ :=
        finish st202 pred (if anyHi bs then 1 else 0) hpc202 hpred hinc' rfl hcells202
          hglob202 hsink202 hstaged202 hdata202 hw64202 hlim202
      refine ⟨st202, st', pAll, ?_, hpc202, hden, hpc', h203, hstore, hsupply, hdoc',
        hs80, hw64', hlim', h170', h205f⟩
      rw [hlenAll, hlenL]
      have hbound := Nat.add_le_add hlenC hplen
      have hpb : prefilterBudget bs.length = 2 * (bs.length / 32) + 65 := rfl
      rw [hpb] at hbound
      simp only [stageGateBudget, utf8Budget, tailBudgetB, block202Budget] at hbound ⊢
      rw [hpb]
      omega
    · have hbfalse : b = false := by
        cases hb' : b
        · rfl
        · exact absurd hb' hbtrue
      obtain ⟨pred, hpred, hinc⟩ := prefilterMiss_phi (hmiss hbfalse)
      have hbeq : (bs.any (fun c => decide (c = 0xB7) || decide (c = 0xBF))) =
          bs.any (fun c => decide (c = 0xB7 ∨ c = 0xBF)) := by
        simp [Bool.or_eq_true]
      have hanyF : anyHi bs = false := by
        rw [hany]
        show (bs.any (fun c => decide (c = 0xB7) || decide (c = 0xBF))) = false
        rw [hbeq, ← hb, hbfalse]
      have hv : ((if b then 1 else 0) : BitVec 32) = (if anyHi bs then 1 else 0) := by
        rw [hbfalse, hanyF]
      have hinc' : phiIncoming pred stage202Phi =
          some (.imm (.int 32 (if anyHi bs then 1 else 0))) := by
        rw [← hv]; simpa [hbtrue] using hinc
      obtain ⟨st', hden, hpc', h203, hstore, hsupply, hdoc', hs80, hw64', hlim', h170',
        h205f⟩ :=
        finish st202 pred (if anyHi bs then 1 else 0) hpc202 hpred hinc' rfl hcells202
          hglob202 hsink202 hstaged202 hdata202 hw64202 hlim202
      refine ⟨st202, st', pAll, ?_, hpc202, hden, hpc', h203, hstore, hsupply, hdoc',
        hs80, hw64', hlim', h170', h205f⟩
      rw [hlenAll, hlenL]
      have hbound := Nat.add_le_add hlenC hplen
      have hpb : prefilterBudget bs.length = 2 * (bs.length / 32) + 65 := rfl
      rw [hpb] at hbound
      simp only [stageGateBudget, utf8Budget, tailBudgetB, block202Budget] at hbound ⊢
      rw [hpb]
      omega

  · have hpc202L : stL.pc = "202" := hpcEq.trans hpc202
    have hq0 : kQuotePrefix bs (blocksOf bs.length) = 0 :=
      hquoteC.mpr (hpcEq.symm.trans hpc202L)
    have hany : anyHi bs = false := anyHi_eq_false_of_kQuotePrefix_eq_zero hq0
    obtain ⟨st', hden, hpc', h203, hstore, hsupply, hdoc', hs80, hw64', hlim', h170',
      h205f⟩ :=
      finish stL "168" 0 hpc202L hpreL (by simpa using phiIncoming_168) (by simp [hany])
        hcellsL hglobL hsinkL hstagedL hdataL hw64L hlimL
    refine ⟨stL, st', pL, ?_, hpc202L, hden, hpc', h203, hstore, hsupply, hdoc', hs80,
      hw64', hlim', h170', h205f⟩
    rw [hlenL]
    have hpb : prefilterBudget bs.length = 2 * (bs.length / 32) + 65 := rfl
    simp only [stageGateBudget, utf8Budget, tailBudgetB, block202Budget] at ⊢
    rw [hpb]
    have hc := hlenC
    simp only [stageGateBudget, utf8Budget, tailBudgetB] at hc
    exact le_trans hc (by omega)
#print axioms staging_walk_success -- expected: [propext, Classical.choice, Quot.sound]
#print axioms phiIncoming_168 -- expected: [propext]
#print axioms phiIncoming_186 -- expected: [propext]
#print axioms phiIncoming_199 -- expected: [propext]
#print axioms phiIncoming_188 -- expected: [propext]
#print axioms phiIncoming_195 -- expected: [propext]
#print axioms prefilterHit_phi -- expected: [propext]
#print axioms prefilterMiss_phi -- expected: [propext]
#print axioms anyHi_eq -- expected: [propext, Quot.sound]
#print axioms foldl_or_eq_zero -- expected: [propext, Quot.sound]
#print axioms kQuotePrefix_eq_zero_iff -- expected: [propext, Quot.sound]
#print axioms quoteAny_eq_true_iff -- expected: [propext, Quot.sound]
#print axioms anyHi_eq_false_of_kQuotePrefix_eq_zero -- expected: [propext, Quot.sound]
#print axioms anyHi_eq_nonchar_of_kQuotePrefix_ne_zero -- expected: [propext, Quot.sound]
#print axioms stageCalls_memcpy -- expected: [propext, Quot.sound]
#print axioms stage202Mem_readEq -- expected: [propext, Quot.sound]
#print axioms stageCallsUtf8_lifetime_start -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageCallsUtf8_memcpy80 -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stage202Mem_agree -- expected: [propext, Classical.choice, Quot.sound]


end LeanLLVM.Refinement.JsonTapeStaging
