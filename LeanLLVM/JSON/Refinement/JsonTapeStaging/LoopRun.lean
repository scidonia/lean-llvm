/-
The staging loop's whole run, against the frozen statements of `Base.lean`.

`stageLoop_run` is the block loop's run row: from the ABI entry state of the
document gate, through the gate's length, byte-order-mark and arena blocks to
the loop head at `pre = some "73"`, through the block loop's iterations and the
exit at `120`, ending with the staged entry and escape arrays, the escape count
and the quote accumulator `%88`.

The gate path is taken from the public `stageGate_run_head` of `GateRun.lean`,
which reaches the loop head with the seven gate cells resolved.  This module
proves the loop iterations above that head: a strong induction in which the
first iteration takes the `pre = "73"` phis (the four literals), every later
iteration takes the `pre = "80"` phis (the backedge registers), the shared
rest-body denotation is used at every index, and the last iteration exits
through the `%116` test.  The write separation the loop rows need is derived
from `StagePre` and the arena's own alignment equations, not assumed.

The three `example`s at the end are the non-triviality witnesses: a one-block
document (the gate head goes straight to the exit), a two-block document (the
first body reaches the head, the second exits), and a three-block document (the
gate, one middle body, the exit).  Each is a concrete `StageArena`, `StageFrame`
and `Mem` with every hypothesis of `stageLoop_run` proved.

**Axiom expectations.**  The expected pin line is
`[propext, Classical.choice, Quot.sound]`; a narrower observed footprint is
reported as observed.  The module contains no proof holes and no native
decision procedures.
-/

import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.GateRun
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8SuccessFinal
import LeanLLVM.Refinement.PathTransport

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanLLVM.Refinement.JsonTapeStaging


/-! ### The loop body and the write separations it needs -/

section
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.PipelineBodyFacts

/-! ### The block, pinned -/

private def stageBlock80 : Block := tapeStagingFunction.blocks[11]'(by decide)

private theorem findBlock_stage80 :
    tapeStagingFunction.findBlock "80" = some stageBlock80 := by
  decide

private theorem stageBlock80_instrs :
    stageBlock80.instrs =
      [Instr.phi "%81" (Ty.int 64) [("73", lit 64 0), ("80", Operand.reg "%115")],
       Instr.phi "%82" (Ty.int 64) [("73", lit 64 0), ("80", Operand.reg "%111")],
       Instr.phi "%83" (Ty.int 64) [("73", lit 64 0), ("80", Operand.reg "%104")],
       Instr.phi "%84" (Ty.int 64) [("73", lit 64 0), ("80", Operand.reg "%88")],
       Instr.binop "%85" (BinOp.shl) 64 (Operand.reg "%81") (lit 64 6),
       Instr.gep "%86" (Ty.int 8) (Operand.reg "%70") (Operand.reg "%85"),
       Instr.callVoid "llvm.lifetime.start.p0"
         [(Ty.int 64, lit 64 8), (Ty.ptr, Operand.reg "%16")],
       Instr.callVoid "leanllvm_json_s1_masks"
         [(Ty.ptr, Operand.reg "%86"), (Ty.ptr, Operand.reg "%13"),
          (Ty.ptr, Operand.reg "%14")],
       Instr.load "%87" (Ty.int 64) (Operand.reg "%14"),
       Instr.binop "%88" (BinOp.or) 64 (Operand.reg "%87") (Operand.reg "%84"),
       Instr.load "%89" (Ty.int 64) (Operand.reg "%74"),
       Instr.load "%90" (Ty.int 64) (Operand.reg "%75"),
       Instr.load "%91" (Ty.int 64) (Operand.reg "%76"),
       Instr.binop "%92" (BinOp.or) 64 (Operand.reg "%87") (Operand.reg "%91"),
       Instr.binop "%93" (BinOp.or) 64 (Operand.reg "%92") (Operand.reg "%89"),
       Instr.binop "%94" (BinOp.or) 64 (Operand.reg "%93") (Operand.reg "%90"),
       Instr.binop "%95" (BinOp.xor) 64 (Operand.reg "%94") (lit 64 (-1)),
       Instr.binop "%96" (BinOp.xor) 64 (Operand.reg "%90") (lit 64 (-1)),
       Instr.binop "%97" (BinOp.and) 64 (Operand.reg "%89") (Operand.reg "%96"),
       Instr.binop "%98" (BinOp.shl) 64 (Operand.reg "%95") (lit 64 1),
       Instr.binop "%99" (BinOp.or) 64 (Operand.reg "%98") (Operand.reg "%83"),
       Instr.binop "%100" (BinOp.xor) 64 (Operand.reg "%99") (lit 64 (-1)),
       Instr.binop "%101" (BinOp.and) 64 (Operand.reg "%100") (Operand.reg "%95"),
       Instr.binop "%102" (BinOp.or) 64 (Operand.reg "%97") (Operand.reg "%101"),
       Instr.binop "%103" (BinOp.or) 64 (Operand.reg "%102") (Operand.reg "%87"),
       Instr.binop "%104" (BinOp.lshr) 64 (Operand.reg "%95") (lit 64 63),
       Instr.binop "%105" (BinOp.sub) 64 (Operand.reg "%1") (Operand.reg "%85"),
       Instr.icmp "%106" (IPred.ult) 64 (Operand.reg "%105") (lit 64 64),
       Instr.binop "%107" (BinOp.shl) 64 (lit 64 (-1)) (Operand.reg "%105"),
       Instr.binop "%108" (BinOp.xor) 64 (Operand.reg "%107") (lit 64 (-1)),
       Instr.select "%109" (Ty.int 64) (Operand.reg "%106") (Operand.reg "%108")
         (lit 64 (-1)),
       Instr.binop "%110" (BinOp.and) 64 (Operand.reg "%103") (Operand.reg "%109"),
       Instr.store (Ty.int 64) (Operand.reg "%110") (Operand.reg "%16"),
       Instr.call "%111" (Ty.int 64) "leanllvm_json_entry_b8"
         [(Ty.ptr, Operand.reg "%16"), (Ty.int 64, Operand.reg "%81"),
          (Ty.int 64, lit 64 1), (Ty.ptr, Operand.reg "%60"),
          (Ty.int 64, Operand.reg "%82")],
       Instr.load "%112" (Ty.int 64) (Operand.reg "%77"),
       Instr.load "%113" (Ty.int 64) (Operand.reg "%78"),
       Instr.load "%114" (Ty.int 64) (Operand.reg "%75"),
       Instr.callVoid "leanllvm_json_escape_list"
         [(Ty.int 64, Operand.reg "%112"), (Ty.int 64, Operand.reg "%113"),
          (Ty.int 64, Operand.reg "%114"), (Ty.int 64, Operand.reg "%81"),
          (Ty.ptr, Operand.reg "%64"), (Ty.ptr, Operand.reg "%9"),
          (Ty.ptr, Operand.reg "%15")],
       Instr.callVoid "llvm.lifetime.end.p0"
         [(Ty.int 64, lit 64 8), (Ty.ptr, Operand.reg "%16")],
       Instr.binop "%115" (BinOp.add) 64 (Operand.reg "%81") (lit 64 1),
       Instr.icmp "%116" (IPred.eq) 64 (Operand.reg "%115") (Operand.reg "%79")] := by
  decide

/-! ### The model's prefix arithmetic -/

private theorem kEntryPrefix_succ (bs : List UInt8) (i : Nat) :
    kEntryPrefix bs i ++ kEntryBlock bs i = kEntryPrefix bs (i + 1) := by
  unfold kEntryPrefix kEntryBlock
  rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
    List.flatten_singleton, kEntryWord_stage1]

private theorem kEntryPrefix_blocks (bs : List UInt8) :
    kEntryPrefix bs (blocksOf bs.length) = kEntryPositions bs := by
  unfold kEntryPrefix
  exact (kEntryPositions_eq bs).symm

private theorem kEscapeGo_add (bs : List UInt8) :
    ∀ (a b i : Nat),
      kEscapeGo bs (a + b) i = kEscapeGo bs a i ++ kEscapeGo bs b (a + i) := by
  intro a
  induction a with
  | zero =>
      intro b i
      simp only [Nat.zero_add, kEscapeGo, List.nil_append]
  | succ a ih =>
      intro b i
      have h1 : a + 1 + b = (a + b) + 1 := by omega
      have h3 : kEscapeGo bs (a + 1) i =
          (kEscapeBlock bs i).map (fun p => 64 * i + p) ++ kEscapeGo bs a (i + 1) := rfl
      have h2 : a + (i + 1) = a + 1 + i := by omega
      rw [h1, kEscapeGo, ih b (i + 1), h2, h3, List.append_assoc]

private theorem kEscapePrefix_succ (bs : List UInt8) (i : Nat) :
    kEscapePrefix bs i ++ kEscapeBlockAt bs i = kEscapePrefix bs (i + 1) := by
  unfold kEscapePrefix kEscapeBlockAt
  rw [kEscapeGo_add bs i 1 0]
  simp only [Nat.add_zero, kEscapeGo, List.append_nil]

private theorem kEscapePrefix_blocks (bs : List UInt8) :
    kEscapePrefix bs (blocksOf bs.length) = kEscapePositions bs := rfl

private theorem kQuotePrefix_succ (bs : List UInt8) (i : Nat) :
    kQuotePrefix bs (i + 1) = kQuotePrefix bs i ||| quoteWord bs i := by
  unfold kQuotePrefix
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

private theorem positionsOf_length_le (m : BitVec 64) (b : Nat) :
    (positionsOf m b).length ≤ 64 := by
  rw [positionsOf_length, BitLanes.ctpop_eq_setLanes_length]
  exact BitLanes.setLanes_length_le m

private theorem kEntryPrefix_length_le (bs : List UInt8) :
    ∀ i, (kEntryPrefix bs i).length ≤ 64 * i := by
  intro i
  induction i with
  | zero => simp [kEntryPrefix]
  | succ i ih =>
      rw [← kEntryPrefix_succ]
      have hb : (positionsOf (stage1Word bs i) (64 * i)).length ≤ 64 :=
        positionsOf_length_le _ _
      simp only [kEntryBlock, kEntryWord_stage1, List.length_append]
      omega

private theorem kEscapeBlockAt_length_le (bs : List UInt8) (i : Nat) :
    (kEscapeBlockAt bs i).length ≤ 64 := by
  unfold kEscapeBlockAt
  rw [List.length_map]
  have h := escapePositionsFrom_length_le (kBlock bs i) (kCarry bs i)
  rw [kBlock_length] at h
  exact h

private theorem kEscapePrefix_length_le (bs : List UInt8) :
    ∀ i, (kEscapePrefix bs i).length ≤ 64 * i := by
  intro i
  induction i with
  | zero => simp [kEscapePrefix, kEscapeGo]
  | succ i ih =>
      rw [← kEscapePrefix_succ]
      have hb := kEscapeBlockAt_length_le bs i
      simp only [List.length_append]
      omega

/-! ### The entry word's chain -/

private abbrev litv (w : Nat) (v : Int) : BitVec w := BitVec.ofInt w v

private abbrev negOne : BitVec 64 := litv 64 (-1)

/-- `%i <<< 6`: the byte offset of a block. -/
private abbrev sh6 (i : BitVec 64) : BitVec 64 := i <<< (litv 64 6).toNat

/-- The head's `%104`/`%83`: the previous block's lane sixty-three as a word. -/
private abbrev prev01 (prevS : Bool) : BitVec 64 := BitVec.ofNat 64 (if prevS then 1 else 0)

private abbrev v92 (q w : BitVec 64) : BitVec 64 := q ||| w
private abbrev v93 (q d w : BitVec 64) : BitVec 64 := v92 q w ||| d
private abbrev v94 (q d im w : BitVec 64) : BitVec 64 := v93 q d w ||| im
private abbrev v95 (q d im w : BitVec 64) : BitVec 64 := v94 q d im w ^^^ negOne
private abbrev v96 (im : BitVec 64) : BitVec 64 := im ^^^ negOne
private abbrev v97 (d im : BitVec 64) : BitVec 64 := d &&& v96 im
private abbrev v98 (q d im w : BitVec 64) : BitVec 64 := v95 q d im w <<< (litv 64 1).toNat
private abbrev v99 (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v98 q d im w ||| prev01 prevS
private abbrev v100 (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v99 q d im w prevS ^^^ negOne
private abbrev v101 (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v100 q d im w prevS &&& v95 q d im w
private abbrev v102 (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v97 d im ||| v101 q d im w prevS
private abbrev v103 (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v102 q d im w prevS ||| q
private abbrev v104 (q d im w : BitVec 64) : BitVec 64 := v95 q d im w >>> (litv 64 63).toNat

private abbrev v105 (n i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 n - sh6 (BitVec.ofNat 64 i)

private abbrev v106 (n i : Nat) : BitVec 1 := evalICmp .ult (v105 n i) (litv 64 64)
private abbrev v107 (n i : Nat) : BitVec 64 := negOne <<< (v105 n i).toNat
private abbrev v108 (n i : Nat) : BitVec 64 := v107 n i ^^^ negOne
private abbrev v109 (n i : Nat) : BitVec 64 :=
  if v106 n i = 1 then v108 n i else negOne

private abbrev stage80Raw (n i : Nat) (q d im w : BitVec 64) (prevS : Bool) : BitVec 64 :=
  v103 q d im w prevS &&& v109 n i

private theorem litv_one_toNat : (litv 64 1).toNat = 1 := by decide

private theorem litv_six_toNat : (litv 64 6).toNat = 6 := by decide

private theorem litv_negOne_eq : negOne = BitVec.allOnes 64 := by decide

private theorem xor_negOne (x : BitVec 64) : x ^^^ negOne = ~~~x := by
  rw [litv_negOne_eq, JsonS1MasksSteps.xor_allOnes_eq_not]

private theorem prev01_eq (prevS : Bool) : prev01 prevS = (if prevS then 1 else 0) := by
  cases prevS <;> rfl

private theorem signExt64_toNat (x : BitVec 64) : (x.signExtend 64).toNat = x.toNat := by
  simp [BitVec.signExtend]

private theorem ofNat64_sub {n i : Nat} (hi : i ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 i = BitVec.ofNat 64 (n - i) := by
  apply BitVec.eq_of_toNat_eq
  have hle : BitVec.ofNat 64 i ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
    omega
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem sh6_ofNat_toNat {i : Nat} (h : i < 2 ^ 58) :
    (sh6 (BitVec.ofNat 64 i)).toNat = 64 * i := by
  have himod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hpow : (2 : Nat) ^ (litv 64 6).toNat = 64 := by decide
  show (BitVec.ofNat 64 i <<< (litv 64 6).toNat).toNat = 64 * i
  rw [BitVec.toNat_shiftLeft (x := BitVec.ofNat 64 i) (n := (litv 64 6).toNat),
    BitVec.toNat_ofNat, himod, Nat.shiftLeft_eq, hpow, Nat.mul_comm i 64,
    Nat.mod_eq_of_lt (by omega)]

private theorem sh6_ofNat_eq {i : Nat} (h : i < 2 ^ 58) :
    sh6 (BitVec.ofNat 64 i) = BitVec.ofNat 64 (64 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [sh6_ofNat_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem v109_eq_limMask {n i : Nat} (hi : i < 2 ^ 58) (hlt : 64 * i < n)
    (hhi : n ≤ 64 * (i + 1)) (hn64 : n < 2 ^ 64) :
    v109 n i = limMask (n - 64 * i) := by
  have h105 : v105 n i = BitVec.ofNat 64 (n - 64 * i) := by
    unfold v105
    rw [sh6_ofNat_eq hi]
    exact ofNat64_sub (by omega) hn64
  have htoNat : (v105 n i).toNat = n - 64 * i := by
    rw [h105, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h64 : (litv 64 64).toNat = 64 := by decide
  have h106 : v106 n i = (1 : BitVec 1) ↔ n - 64 * i < 64 := by
    unfold v106
    rw [evalICmp_ult_one_iff, htoNat, h64]
  have hlt64 : n - 64 * i < 2 ^ 64 := by omega
  by_cases h : n - 64 * i < 64
  · have hv : v106 n i = 1 := h106.2 h
    simp only [v109, if_pos hv]
    have hc : v108 n i = ~~~(negOne <<< (n - 64 * i)) := by
      simp only [v108, v107]
      rw [htoNat, xor_negOne]
    rw [hc]
    rw [show ~~~(negOne <<< (n - 64 * i)) = clampWord (n - 64 * i) from by
      rw [clampWord, if_pos h]]
    exact clampWord_eq_limMask _ hlt64
  · have hv : ¬ (v106 n i = 1) := fun hh => h (h106.1 hh)
    simp only [v109, if_neg hv]
    show negOne = limMask (n - 64 * i)
    rw [limMask, if_neg (by omega)]

private theorem stage80_v103 (q d im w : BitVec 64) (prevS : Bool) :
    v103 q d im w prevS =
      (~~~(q ||| d ||| im ||| w) &&&
        ~~~((( ~~~(q ||| d ||| im ||| w)) <<< 1) ||| (if prevS then 1 else 0)) |||
        (d &&& ~~~im) ||| q) := by
  have h94 : v94 q d im w = q ||| d ||| im ||| w := by
    simp only [v94, v93, v92]
    ac_rfl
  rw [← prev01_eq]
  simp only [v103, v102, v101, v100, v99, v98, v97, v96, v95, h94,
    xor_negOne, litv_one_toNat]
  ac_rfl

private theorem stage80_word_eq (bs : List UInt8) (i : Nat) (prevS : Bool)
    (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hprev : prevS = stage1PrevS bs i)
    (hlo : 64 * i < bs.length) (hhi : bs.length ≤ 64 * (i + 1))
    (hi58 : i < 2 ^ 58) (hn64 : bs.length < 2 ^ 64) :
    stage80Raw bs.length i q d im w prevS = kEntryWord bs i prevS := by
  have hEntry := entryWord_at_block bs i prevS (bs.length) q d im w hq hd him hw hprev rfl
  rw [← hEntry.1]
  have hlim := v109_eq_limMask (n := bs.length) (i := i) hi58 hlo hhi hn64
  simp only [stage80Raw, stage80_v103, hlim]

/-! ### The block's environment builders -/

private def stage80Out (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) : Env :=
  cells
    [("%116", .int 1 (evalICmp .eq (BitVec.ofNat 64 i + litv 64 1)
      (BitVec.ofNat 64 (blocksOf bs.length)))),
     ("%115", .int 64 (BitVec.ofNat 64 i + litv 64 1)),
     ("%114", .int 64 im),
     ("%113", .int 64 ctl),
     ("%112", .int 64 bsw),
     ("%111", .int 64 (BitVec.ofNat 64 k')),
     ("%110", .int 64 (stage80Raw bs.length i q d im w prevS)),
     ("%109", .int 64 (v109 bs.length i)),
     ("%108", .int 64 (v108 bs.length i)),
     ("%107", .int 64 (v107 bs.length i)),
     ("%106", .int 1 (v106 bs.length i)),
     ("%105", .int 64 (v105 bs.length i)),
     ("%104", .int 64 (v104 q d im w)),
     ("%103", .int 64 (v103 q d im w prevS)),
     ("%102", .int 64 (v102 q d im w prevS)),
     ("%101", .int 64 (v101 q d im w prevS)),
     ("%100", .int 64 (v100 q d im w prevS)),
     ("%99", .int 64 (v99 q d im w prevS)),
     ("%98", .int 64 (v98 q d im w)),
     ("%97", .int 64 (v97 d im)),
     ("%96", .int 64 (v96 im)),
     ("%95", .int 64 (v95 q d im w)),
     ("%94", .int 64 (v94 q d im w)),
     ("%93", .int 64 (v93 q d w)),
     ("%92", .int 64 (v92 q w)),
     ("%91", .int 64 w),
     ("%90", .int 64 im),
     ("%89", .int 64 d),
     ("%88", .int 64 (q ||| quote)),
     ("%87", .int 64 q),
     ("%86", .ptr (win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)),
     ("%85", .int 64 (sh6 (BitVec.ofNat 64 i))),
     ("%84", .int 64 quote),
     ("%83", .int 64 (prev01 prevS)),
     ("%82", .int 64 (BitVec.ofNat 64 k)),
         ("%81", .int 64 (BitVec.ofNat 64 i))]
    env

private theorem stage80Out_88 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80Out env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%88" = some (.int 64 (q ||| quote)) := by
  simp only [stage80Out, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem stage80Out_111 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80Out env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%111" = some (.int 64 (BitVec.ofNat 64 k')) := by
  simp only [stage80Out, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

/-! ### The two-argument void call, as a chain step

The lifetime markers take an eight-byte size and a pointer.  `BlockEval`'s chain
steps cover the three-pointer and five-argument forms; this is the two-argument
`void` form the markers need, and its `denoteCode` lift. -/

private theorem step_callVoid2 (calls : Calls) (env : Env) (s : State) (callee : String)
    (o1 o2 : Operand) {v1 v2 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [v1, v2] s.mem s.next = some r) :
    evalInstr calls (stateAt env s)
        (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)]) =
      some (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hargs : evalOperands (stateAt env s) [(Ty.int 64, o1), (Ty.ptr, o2)] =
      some [v1, v2] := by
    simp only [evalOperands, h1, h2]
  have hc' : calls callee [v1, v2] (stateAt env s).mem (stateAt env s).next
      = some r := hc
  simp only [evalInstr, hargs, hc']
  rfl

private theorem denoteCode_callVoid2 (calls : Calls) (env : Env) (s : State)
    (callee : String) (o1 o2 : Operand) {v1 v2 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [v1, v2] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  rw [denoteCode_cons_of _ _ _ _ _ (step_callVoid2 calls env s callee o1 o2 h1 h2 hc)]

/-! ### Block 80 in segments

The block split at stable states, each segment closed from its own builder and
the segments appended with `denoteCode_append_apply`, so every call's outcome is
fixed before the next segment reads the memory it wrote. -/

private def stage80PhiCells (i k : Nat) (quote : BitVec 64) (prevS : Bool) :
    List (String × Value) :=
  [("%84", .int 64 quote),
   ("%83", .int 64 (prev01 prevS)),
   ("%82", .int 64 (BitVec.ofNat 64 k)),
   ("%81", .int 64 (BitVec.ofNat 64 i))]

private def stage80GeoCells (win i : Nat) : List (String × Value) :=
  [("%86", .ptr (win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)),
   ("%85", .int 64 (sh6 (BitVec.ofNat 64 i)))]

private def stage80ArithCells (bs : List UInt8) (i : Nat) (q d im w : BitVec 64)
    (prevS : Bool) (quote : BitVec 64) : List (String × Value) :=
  [("%110", .int 64 (stage80Raw bs.length i q d im w prevS)),
   ("%109", .int 64 (v109 bs.length i)),
   ("%108", .int 64 (v108 bs.length i)),
   ("%107", .int 64 (v107 bs.length i)),
   ("%106", .int 1 (v106 bs.length i)),
   ("%105", .int 64 (v105 bs.length i)),
   ("%104", .int 64 (v104 q d im w)),
   ("%103", .int 64 (v103 q d im w prevS)),
   ("%102", .int 64 (v102 q d im w prevS)),
   ("%101", .int 64 (v101 q d im w prevS)),
   ("%100", .int 64 (v100 q d im w prevS)),
   ("%99", .int 64 (v99 q d im w prevS)),
   ("%98", .int 64 (v98 q d im w)),
   ("%97", .int 64 (v97 d im)),
   ("%96", .int 64 (v96 im)),
   ("%95", .int 64 (v95 q d im w)),
   ("%94", .int 64 (v94 q d im w)),
   ("%93", .int 64 (v93 q d w)),
   ("%92", .int 64 (v92 q w)),
   ("%91", .int 64 w),
   ("%90", .int 64 im),
   ("%89", .int 64 d),
   ("%88", .int 64 (q ||| quote)),
   ("%87", .int 64 q)]

private def stage80Call2Cells (k' : Nat) (bsw ctl im : BitVec 64) :
    List (String × Value) :=
  [("%114", .int 64 im), ("%113", .int 64 ctl), ("%112", .int 64 bsw),
   ("%111", .int 64 (BitVec.ofNat 64 k'))]

private def stage80Tail2Cells (bs : List UInt8) (i : Nat) : List (String × Value) :=
  [("%116", .int 1 (evalICmp .eq (BitVec.ofNat 64 i + litv 64 1)
      (BitVec.ofNat 64 (blocksOf bs.length)))),
   ("%115", .int 64 (BitVec.ofNat 64 i + litv 64 1))]

private def stage80Phis : List Instr :=
  [.phi "%81" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%115")],
   .phi "%82" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%111")],
   .phi "%83" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%104")],
   .phi "%84" (.int 64) [("73", .imm (.int 64 (BitVec.ofInt 64 0))),
     ("80", .reg "%88")]]

private def stage80Geo : List Instr :=
  [.binop "%85" .shl 64 (.reg "%81") (.imm (.int 64 (BitVec.ofInt 64 6))),
   .gep "%86" (.int 8) (.reg "%70") (.reg "%85")]

private def stage80Calls1 : List Instr :=
  [.callVoid "llvm.lifetime.start.p0" [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))),
     (.ptr, .reg "%16")],
   .callVoid "leanllvm_json_s1_masks" [(.ptr, .reg "%86"), (.ptr, .reg "%13"),
     (.ptr, .reg "%14")]]

private def stage80Arith : List Instr :=
  [.load "%87" (.int 64) (.reg "%14"),
   .binop "%88" .or 64 (.reg "%87") (.reg "%84"),
   .load "%89" (.int 64) (.reg "%74"),
   .load "%90" (.int 64) (.reg "%75"),
   .load "%91" (.int 64) (.reg "%76"),
   .binop "%92" .or 64 (.reg "%87") (.reg "%91"),
   .binop "%93" .or 64 (.reg "%92") (.reg "%89"),
   .binop "%94" .or 64 (.reg "%93") (.reg "%90"),
   .binop "%95" .xor 64 (.reg "%94") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%96" .xor 64 (.reg "%90") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%97" .and 64 (.reg "%89") (.reg "%96"),
   .binop "%98" .shl 64 (.reg "%95") (.imm (.int 64 (BitVec.ofInt 64 1))),
   .binop "%99" .or 64 (.reg "%98") (.reg "%83"),
   .binop "%100" .xor 64 (.reg "%99") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%101" .and 64 (.reg "%100") (.reg "%95"),
   .binop "%102" .or 64 (.reg "%97") (.reg "%101"),
   .binop "%103" .or 64 (.reg "%102") (.reg "%87"),
   .binop "%104" .lshr 64 (.reg "%95") (.imm (.int 64 (BitVec.ofInt 64 63))),
   .binop "%105" .sub 64 (.reg "%1") (.reg "%85"),
   .icmp "%106" .ult 64 (.reg "%105") (.imm (.int 64 (BitVec.ofInt 64 64))),
   .binop "%107" .shl 64 (.imm (.int 64 (BitVec.ofInt 64 (-1)))) (.reg "%105"),
   .binop "%108" .xor 64 (.reg "%107") (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .select "%109" (.int 64) (.reg "%106") (.reg "%108")
     (.imm (.int 64 (BitVec.ofInt 64 (-1)))),
   .binop "%110" .and 64 (.reg "%103") (.reg "%109")]

private def stage80StoreSeg : List Instr :=
  [.store (.int 64) (.reg "%110") (.reg "%16")]

private def stage80Call2 : List Instr :=
  [.call "%111" (.int 64) "leanllvm_json_entry_b8"
     [(.ptr, .reg "%16"), (.int 64, .reg "%81"),
      (.int 64, .imm (.int 64 (BitVec.ofInt 64 1))),
      (.ptr, .reg "%60"), (.int 64, .reg "%82")],
   .load "%112" (.int 64) (.reg "%77"),
   .load "%113" (.int 64) (.reg "%78"),
   .load "%114" (.int 64) (.reg "%75")]

private def stage80EscSeg : List Instr :=
  [.callVoid "leanllvm_json_escape_list"
     [(.int 64, .reg "%112"), (.int 64, .reg "%113"), (.int 64, .reg "%114"),
      (.int 64, .reg "%81"), (.ptr, .reg "%64"), (.ptr, .reg "%9"),
      (.ptr, .reg "%15")]]

private def stage80LifetimeEndSeg : List Instr :=
  [.callVoid "llvm.lifetime.end.p0" [(.int 64, .imm (.int 64 (BitVec.ofInt 64 8))),
     (.ptr, .reg "%16")]]

private def stage80Tail2 : List Instr :=
  [.binop "%115" .add 64 (.reg "%81") (.imm (.int 64 (BitVec.ofInt 64 1))),
   .icmp "%116" .eq 64 (.reg "%115") (.reg "%79")]

/-- Block 80 without its four phis: the segments the two heads share. -/
private def stage80Rest : List Instr :=
  stage80Geo ++ stage80Calls1 ++ stage80Arith ++ stage80StoreSeg ++
    stage80Call2 ++ stage80EscSeg ++ stage80LifetimeEndSeg ++ stage80Tail2

private theorem stage80_split :
    stageBlock80.instrs = stage80Phis ++ stage80Rest := by
  rw [stageBlock80_instrs]
  rfl
macro "stage80_run_finish" : tactic => `(tactic|
  (all_goals (try (first
     | (simp only [cells]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        first | rw [lookupName_cons_self] | assumption | rfl)
     | exact evalOperand_reg_of _ _ _ _ (by assumption)
     | exact evalOperand_lit_of _ _ _
     | assumption
     | rfl
     | decide))
   all_goals (try (first
     | assumption
     | exact evalOperand_reg_of _ _ _ _ (by assumption)
     | rfl))
   all_goals (try rfl)
   all_goals (try (simp only [cells, State.bindAll] <;> rfl))))

/-- Resolve a register read against the composition's own builders. -/
macro "stage80_run_lk" : tactic => `(tactic|
  (simp only [cells, stage80PhiCells, stage80GeoCells,
      stage80ArithCells, stage80Call2Cells, stage80Tail2Cells]
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   (first | rw [lookupName_cons_self] | assumption | rfl)))

private theorem stage80_phis_80 (calls : Calls) (env : Env) (s : State) (i k : Nat)
    (quote : BitVec 64) (prevS : Bool)
    (hpre : s.pre = some "80")
    (h115 : lookupName env "%115" = some (.int 64 (BitVec.ofNat 64 i)))
    (h111 : lookupName env "%111" = some (.int 64 (BitVec.ofNat 64 k)))
    (h104 : lookupName env "%104" = some (.int 64 (prev01 prevS)))
    (h88 : lookupName env "%88" = some (.int 64 quote)) :
    denoteCode calls stage80Phis (stateAt env s) =
      some (stateAt (cells (stage80PhiCells i k quote prevS) env) s) := by
  unfold stage80Phis stage80PhiCells
  block_eval

/-- The first head's phis: entered from `73`, the four sources are the literals
the gate's block set. -/
private theorem stage80_phis_73 (calls : Calls) (env : Env) (s : State)
    (hpre : s.pre = some "73") :
    denoteCode calls stage80Phis (stateAt env s) =
      some (stateAt (cells (stage80PhiCells 0 0 (litv 64 0) false) env) s) := by
  unfold stage80Phis stage80PhiCells
  block_eval
private theorem stage80_geo (calls : Calls) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (env : Env) (s : State) (i : Nat)
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h70 : lookupName env "%70" = some (.ptr ar.win))
    (hgep : (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat < 2 ^ 63) :
    denoteCode calls stage80Geo (stateAt env s) =
      some (stateAt (cells (stage80GeoCells ar.win i) env) s) := by
  unfold stage80Geo stage80GeoCells
  rw [denoteCode_shl_imm _ _ _ "%85" "%81" (x := BitVec.ofNat 64 i)
    (c := BitVec.ofInt 64 6) ?_ _]
  rw [denoteCode_gep8_reg _ _ _ "%86" "%70" "%85" (a := ar.win)
    (idx := BitVec.ofNat 64 i <<< (BitVec.ofInt 64 6).toNat) ?_ ?_ hgep _]
  stage80_run_finish

private theorem stage80_calls1 (calls : Calls) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (env : Env) (s : State) (i : Nat)
    (entw carry masks : Nat) (m1 : Mem)
    (h86 : lookupName env "%86" = some (.ptr (ar.win +
      (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)))
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h13 : lookupName env "%13" = some (.ptr carry))
    (h14 : lookupName env "%14" = some (.ptr masks))
    (hls : calls "llvm.lifetime.start.p0" [.int 64 (litv 64 8), .ptr entw]
      s.mem s.next = some { ret := voidRet, mem := s.mem, next := s.next })
    (hc : calls "leanllvm_json_s1_masks"
      [.ptr (ar.win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat),
       .ptr carry, .ptr masks] s.mem s.next =
      some { ret := voidRet, mem := m1, next := s.next }) :
    denoteCode calls stage80Calls1 (stateAt env s) =
      some (stateAt env { s with mem := m1 }) := by
  unfold stage80Calls1
  rw [denoteCode_callVoid2 _ _ _ "llvm.lifetime.start.p0"
    (.imm (.int 64 (BitVec.ofInt 64 8))) (.reg "%16") ?_ ?_ ?_ _]
  rw [denoteCode_callVoid3 _ _ _ "leanllvm_json_s1_masks"
    (.reg "%86") (.reg "%13") (.reg "%14") ?_ ?_ ?_ ?_ _]
  stage80_run_finish

private theorem stage80_arith (calls : Calls) (bs : List UInt8) (env : Env) (s : State)
    (i masks : Nat) (q d im w : BitVec 64) (prevS : Bool) (quote : BitVec 64)
    (h14 : lookupName env "%14" = some (.ptr masks))
    (h74 : lookupName env "%74" = some (.ptr (masks + 8)))
    (h75 : lookupName env "%75" = some (.ptr (masks + 16)))
    (h76 : lookupName env "%76" = some (.ptr (masks + 24)))
    (h83 : lookupName env "%83" = some (.int 64 (prev01 prevS)))
    (h84 : lookupName env "%84" = some (.int 64 quote))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h85 : lookupName env "%85" = some (.int 64 (sh6 (BitVec.ofNat 64 i))))
    (h87 : readBytes s.mem masks 8 = some (natToBytes q.toNat 8))
    (h89 : readBytes s.mem (masks + 8) 8 = some (natToBytes d.toNat 8))
    (h90 : readBytes s.mem (masks + 16) 8 = some (natToBytes im.toNat 8))
    (h91 : readBytes s.mem (masks + 24) 8 = some (natToBytes w.toNat 8)) :
    denoteCode calls stage80Arith (stateAt env s) =
      some (stateAt (cells (stage80ArithCells bs i q d im w prevS quote) env) s) := by
  unfold stage80Arith stage80ArithCells
  rw [denoteCode_load64 _ _ _ (d := "%87") (p := "%14") (a := masks) (v := q) ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%88" "%87" "%84" ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%89") (p := "%74") (a := masks + 8) (v := d) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%90") (p := "%75") (a := masks + 16) (v := im) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%91") (p := "%76") (a := masks + 24) (v := w) ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%92" "%87" "%91" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%93" "%92" "%89" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%94" "%93" "%90" ?_ ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%95" "%94" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%96" "%90" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_and_reg _ _ _ "%97" "%89" "%96" ?_ ?_ _]
  rw [denoteCode_shl_imm _ _ _ "%98" "%95" (c := (BitVec.ofInt 64 1)) ?_ _]
  rw [denoteCode_or_reg _ _ _ "%99" "%98" "%83" ?_ ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%100" "%99" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_and_reg _ _ _ "%101" "%100" "%95" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%102" "%97" "%101" ?_ ?_ _]
  rw [denoteCode_or_reg _ _ _ "%103" "%102" "%87" ?_ ?_ _]
  rw [denoteCode_lshr_imm _ _ _ "%104" "%95" (c := (BitVec.ofInt 64 63)) ?_ _]
  rw [denoteCode_sub_reg _ _ _ "%105" "%1" "%85" ?_ ?_ _]
  rw [denoteCode_icmp_ult_imm _ _ _ "%106" "%105" (c := (BitVec.ofInt 64 64)) ?_ _]
  rw [denoteCode_shl_lit _ _ _ "%107" "%105" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_xor_imm _ _ _ "%108" "%107" (c := (BitVec.ofInt 64 (-1))) ?_ _]
  rw [denoteCode_select_bit_imm _ _ _ "%109" "%106" "%108"
    (y := (BitVec.ofInt 64 (-1))) ?_ ?_ _]
  rw [denoteCode_and_reg _ _ _ "%110" "%103" "%109" ?_ ?_ _]
  stage80_run_finish

private theorem stage80_store (calls : Calls) (bs : List UInt8) (env : Env) (s : State)
    (entw i : Nat) (q d im w : BitVec 64) (prevS : Bool)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h110 : lookupName env "%110" = some (.int 64 (stage80Raw bs.length i q d im w prevS))) :
    denoteCode calls stage80StoreSeg (stateAt env s) =
      some (stateAt env
        ({ s with mem := (writeBytes s.mem entw
            (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8)) })) := by
  unfold stage80StoreSeg
  rw [denoteCode_store64 _ _ _ "%110" "%16"
    (x := stage80Raw bs.length i q d im w prevS) ?_ ?_ _]
  stage80_run_finish

private theorem stage80_call2 (calls : Calls) (bs : List UInt8) (env : Env) (s : State)
    (m3 : Mem) (i k k' : Nat) (bsw ctl im : BitVec 64) (entw masks : Nat)
    {base : Nat} (ar : StageArena bs base)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h82 : lookupName env "%82" = some (.int 64 (BitVec.ofNat 64 k)))
    (h60 : lookupName env "%60" = some (.ptr ar.ep))
    (h77 : lookupName env "%77" = some (.ptr (masks + 32)))
    (h78 : lookupName env "%78" = some (.ptr (masks + 40)))
    (h75 : lookupName env "%75" = some (.ptr (masks + 16)))
    (hc : calls "leanllvm_json_entry_b8"
      [.ptr entw, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1),
       .ptr ar.ep, .int 64 (BitVec.ofNat 64 k)] s.mem s.next =
      some { ret := .int 64 (BitVec.ofNat 64 k'), mem := m3, next := s.next })
    (h112 : readBytes m3 (masks + 32) 8 = some (natToBytes bsw.toNat 8))
    (h113 : readBytes m3 (masks + 40) 8 = some (natToBytes ctl.toNat 8))
    (h114 : readBytes m3 (masks + 16) 8 = some (natToBytes im.toNat 8)) :
    denoteCode calls stage80Call2 (stateAt env s) =
      some (stateAt (cells (stage80Call2Cells k' bsw ctl im) env) { s with mem := m3 }) := by
  unfold stage80Call2 stage80Call2Cells
  rw [denoteCode_call5 _ _ _ "%111" "leanllvm_json_entry_b8"
    (o1 := .reg "%16") (o2 := .reg "%81") (o4 := .reg "%60") (o5 := .reg "%82")
    (v1 := .ptr entw) (v2 := .int 64 (BitVec.ofNat 64 i))
    (v4 := .ptr ar.ep) (v5 := .int 64 (BitVec.ofNat 64 k))
    (c3 := (BitVec.ofInt 64 1)) ?_ ?_ ?_ ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%112") (p := "%77") (a := masks + 32) (v := bsw) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%113") (p := "%78") (a := masks + 40) (v := ctl) ?_ ?_ _]
  rw [denoteCode_load64 _ _ _ (d := "%114") (p := "%75") (a := masks + 16) (v := im) ?_ ?_ _]
  stage80_run_finish

private theorem stage80_esc (calls : Calls) (env : Env) (s : State) (m4 : Mem)
    (bsw ctl im : BitVec 64) (i : Nat) (xp xcount xcarry : Nat)
    (h112 : lookupName env "%112" = some (.int 64 bsw))
    (h113 : lookupName env "%113" = some (.int 64 ctl))
    (h114 : lookupName env "%114" = some (.int 64 im))
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h64 : lookupName env "%64" = some (.ptr xp))
    (h9 : lookupName env "%9" = some (.ptr xcount))
    (h15 : lookupName env "%15" = some (.ptr xcarry))
    (hc : calls "leanllvm_json_escape_list"
      [.int 64 bsw, .int 64 ctl, .int 64 im, .int 64 (BitVec.ofNat 64 i),
       .ptr xp, .ptr xcount, .ptr xcarry] s.mem s.next =
      some { ret := voidRet, mem := m4, next := s.next }) :
    denoteCode calls stage80EscSeg (stateAt env s) =
      some (stateAt env { s with mem := m4 }) := by
  unfold stage80EscSeg
  rw [denoteCode_callVoid_escape _ _ _ _ _ _ _ _ _ _ _
    h112 h113 h114 h81 h64 h9 h15 hc _]
  rfl

private theorem stage80_lifetime_end (calls : Calls) (env : Env) (s : State)
    (entw : Nat)
    (h16 : lookupName env "%16" = some (.ptr entw))
    (hc : calls "llvm.lifetime.end.p0" [.int 64 (litv 64 8), .ptr entw]
      s.mem s.next = some { ret := voidRet, mem := s.mem, next := s.next }) :
    denoteCode calls stage80LifetimeEndSeg (stateAt env s) =
      some (stateAt env s) := by
  unfold stage80LifetimeEndSeg
  rw [denoteCode_callVoid2 _ _ _ "llvm.lifetime.end.p0"
    (.imm (.int 64 (BitVec.ofInt 64 8))) (.reg "%16") ?_ ?_ ?_ _]
  stage80_run_finish

private theorem stage80_tail2 (calls : Calls) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (env : Env) (s : State) (i : Nat)
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h79 : lookupName env "%79" =
      some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length)))) :
    denoteCode calls stage80Tail2 (stateAt env s) =
      some (stateAt (cells (stage80Tail2Cells bs i) env) s) := by
  unfold stage80Tail2 stage80Tail2Cells
  rw [denoteCode_add_imm _ _ _ "%115" "%81" (c := (BitVec.ofInt 64 1)) ?_ _]
  rw [denoteCode_icmp_eq_reg _ _ _ "%116" "%115" "%79" ?_ ?_ _]
  stage80_run_finish

/-! ### The block's denotation -/

/-- The rest's environment: block 80's cells after its four phis.  The phis'
cells (`%81`-`%84`) belong to the incoming environment, so this is `stage80Out`
without its last four entries. -/
private def stage80RestOut (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) : Env :=
  cells
    [("%116", .int 1 (evalICmp .eq (BitVec.ofNat 64 i + litv 64 1)
      (BitVec.ofNat 64 (blocksOf bs.length)))),
     ("%115", .int 64 (BitVec.ofNat 64 i + litv 64 1)),
     ("%114", .int 64 im),
     ("%113", .int 64 ctl),
     ("%112", .int 64 bsw),
     ("%111", .int 64 (BitVec.ofNat 64 k')),
     ("%110", .int 64 (stage80Raw bs.length i q d im w prevS)),
     ("%109", .int 64 (v109 bs.length i)),
     ("%108", .int 64 (v108 bs.length i)),
     ("%107", .int 64 (v107 bs.length i)),
     ("%106", .int 1 (v106 bs.length i)),
     ("%105", .int 64 (v105 bs.length i)),
     ("%104", .int 64 (v104 q d im w)),
     ("%103", .int 64 (v103 q d im w prevS)),
     ("%102", .int 64 (v102 q d im w prevS)),
     ("%101", .int 64 (v101 q d im w prevS)),
     ("%100", .int 64 (v100 q d im w prevS)),
     ("%99", .int 64 (v99 q d im w prevS)),
     ("%98", .int 64 (v98 q d im w)),
     ("%97", .int 64 (v97 d im)),
     ("%96", .int 64 (v96 im)),
     ("%95", .int 64 (v95 q d im w)),
     ("%94", .int 64 (v94 q d im w)),
     ("%93", .int 64 (v93 q d w)),
     ("%92", .int 64 (v92 q w)),
     ("%91", .int 64 w),
     ("%90", .int 64 im),
     ("%89", .int 64 d),
     ("%88", .int 64 (q ||| quote)),
     ("%87", .int 64 q),
     ("%86", .ptr (win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)),
     ("%85", .int 64 (sh6 (BitVec.ofNat 64 i)))]
    env

private theorem stage80RestOut_116 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%116" = some (.int 1 (evalICmp .eq
        (BitVec.ofNat 64 i + litv 64 1) (BitVec.ofNat 64 (blocksOf bs.length)))) := by
  simp only [stage80RestOut, cells]
  rw [lookupName_cons_self]

private theorem stage80RestOut_115 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%115" = some (.int 64 (BitVec.ofNat 64 i + litv 64 1)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem stage80RestOut_111 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%111" = some (.int 64 (BitVec.ofNat 64 k')) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem stage80RestOut_104 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%104" = some (.int 64 (v104 q d im w)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem stage80RestOut_88 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%88" = some (.int 64 (q ||| quote)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]
/-- Block 80's segments after its phis, at the four backedge cells the phis
installed.  This is `LoopExit`'s `stage80_denote` with the phi run factored out:
it is stated at the caller's state `s`, so the two heads (`pre = some "73"` and
`pre = some "80"`) share it. -/
private theorem stage80_rest (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (calls : Calls) (carry xcarry entw xcount masks i k : Nat) (quote : BitVec 64)
    (prevS : Bool)
    (s : State) (env : Env) (q d im w bsw ctl : BitVec 64) (k' : Nat) (m1 m3 m4 : Mem)
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h82 : lookupName env "%82" = some (.int 64 (BitVec.ofNat 64 k)))
    (h83 : lookupName env "%83" = some (.int 64 (prev01 prevS)))
    (h84 : lookupName env "%84" = some (.int 64 quote))
    (h79 : lookupName env "%79" =
      some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))))
    (h70 : lookupName env "%70" = some (.ptr ar.win))
    (h60 : lookupName env "%60" = some (.ptr ar.ep))
    (h64 : lookupName env "%64" = some (.ptr ar.xp))
    (h9 : lookupName env "%9" = some (.ptr xcount))
    (h13 : lookupName env "%13" = some (.ptr carry))
    (h14 : lookupName env "%14" = some (.ptr masks))
    (h15 : lookupName env "%15" = some (.ptr xcarry))
    (h16 : lookupName env "%16" = some (.ptr entw))
    (h74 : lookupName env "%74" = some (.ptr (masks + 8)))
    (h75 : lookupName env "%75" = some (.ptr (masks + 16)))
    (h76 : lookupName env "%76" = some (.ptr (masks + 24)))
    (h77 : lookupName env "%77" = some (.ptr (masks + 32)))
    (h78 : lookupName env "%78" = some (.ptr (masks + 40)))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hposGep : (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat < 2 ^ 63)
    (hcallMasks : calls "leanllvm_json_s1_masks"
      [.ptr (ar.win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat),
       .ptr carry, .ptr masks] s.mem s.next = some { ret := voidRet, mem := m1, next := s.next })
    (hq : readBytes m1 masks 8 = some (natToBytes q.toNat 8))
    (hd : readBytes m1 (masks + 8) 8 = some (natToBytes d.toNat 8))
    (him : readBytes m1 (masks + 16) 8 = some (natToBytes im.toNat 8))
    (hw : readBytes m1 (masks + 24) 8 = some (natToBytes w.toNat 8))
    (hcallEntry : calls "leanllvm_json_entry_b8"
      [.ptr entw, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
       .int 64 (BitVec.ofNat 64 k)]
      (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8)) s.next
      = some { ret := .int 64 (BitVec.ofNat 64 k'), mem := m3, next := s.next })
    (hbsw : readBytes m3 (masks + 32) 8 = some (natToBytes bsw.toNat 8))
    (hctl : readBytes m3 (masks + 40) 8 = some (natToBytes ctl.toNat 8))
    (him3 : readBytes m3 (masks + 16) 8 = some (natToBytes im.toNat 8))
    (hcallEsc : calls "leanllvm_json_escape_list"
      [.int 64 bsw, .int 64 ctl, .int 64 im, .int 64 (BitVec.ofNat 64 i),
       .ptr ar.xp, .ptr xcount, .ptr xcarry] m3 s.next
      = some { ret := voidRet, mem := m4, next := s.next })
    (hcallLifetimeStart : calls "llvm.lifetime.start.p0"
      [.int 64 (litv 64 8), .ptr entw] s.mem s.next =
      some { ret := voidRet, mem := s.mem, next := s.next })
    (hcallLifetimeEnd : calls "llvm.lifetime.end.p0"
      [.int 64 (litv 64 8), .ptr entw] m4 s.next =
      some { ret := voidRet, mem := m4, next := s.next }) :
    denoteCode calls stage80Rest
        (stateAt env s) =
      some (stateAt (stage80RestOut env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k
        quote prevS q d im w bsw ctl k') { s with mem := m4, next := s.next }) := by
  unfold stage80Rest
  simp only [List.append_assoc]
  let env2 : Env := cells (stage80GeoCells ar.win i) env
  let env3 : Env := cells (stage80ArithCells bs i q d im w prevS quote) env2
  let env4 : Env := cells (stage80Call2Cells k' bsw ctl im) env3
  have henv2 : env2 = cells (stage80GeoCells ar.win i) env := rfl
  have henv3 : env3 = cells (stage80ArithCells bs i q d im w prevS quote) env2 := rfl
  have henv4 : env4 = cells (stage80Call2Cells k' bsw ctl im) env3 := rfl
  have h86_2 : lookupName env2 "%86" = some (.ptr (ar.win +
      (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)) := by
    simp only [henv4, henv3, henv2]; stage80_run_lk
  have h16_2 : lookupName env2 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h13_2 : lookupName env2 "%13" = some (.ptr carry) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h14_2 : lookupName env2 "%14" = some (.ptr masks) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h83_2 : lookupName env2 "%83" = some (.int 64 (prev01 prevS)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h84_2 : lookupName env2 "%84" = some (.int 64 quote) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h74_2 : lookupName env2 "%74" = some (.ptr (masks + 8)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h75_2 : lookupName env2 "%75" = some (.ptr (masks + 16)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h76_2 : lookupName env2 "%76" = some (.ptr (masks + 24)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h1_2 : lookupName env2 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [henv4, henv3, henv2]
    stage80_run_lk
  have h85_2 : lookupName env2 "%85" = some (.int 64 (sh6 (BitVec.ofNat 64 i))) := by
    simp only [henv4, henv3, henv2]
    stage80_run_lk
  have h16_3 : lookupName env3 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h110_3 : lookupName env3 "%110" =
      some (.int 64 (stage80Raw bs.length i q d im w prevS)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h81_3 : lookupName env3 "%81" = some (.int 64 (BitVec.ofNat 64 i)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h82_3 : lookupName env3 "%82" = some (.int 64 (BitVec.ofNat 64 k)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h60_3 : lookupName env3 "%60" = some (.ptr ar.ep) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h77_3 : lookupName env3 "%77" = some (.ptr (masks + 32)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h78_3 : lookupName env3 "%78" = some (.ptr (masks + 40)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h75_3 : lookupName env3 "%75" = some (.ptr (masks + 16)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h112_4 : lookupName env4 "%112" = some (.int 64 bsw) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h113_4 : lookupName env4 "%113" = some (.int 64 ctl) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h114_4 : lookupName env4 "%114" = some (.int 64 im) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h81_4 : lookupName env4 "%81" = some (.int 64 (BitVec.ofNat 64 i)) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h64_4 : lookupName env4 "%64" = some (.ptr ar.xp) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h9_4 : lookupName env4 "%9" = some (.ptr xcount) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h15_4 : lookupName env4 "%15" = some (.ptr xcarry) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h16_4 : lookupName env4 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have h79_4 : lookupName env4 "%79" =
      some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))) := by simp only [henv4, henv3, henv2]; stage80_run_lk
  have hseg2 := stage80_geo calls bs ar env s i h81 h70 hposGep
  have hseg3 := stage80_calls1 calls bs ar env2 s i entw carry masks m1
    h86_2 h16_2 h13_2 h14_2 hcallLifetimeStart hcallMasks
  have hseg4 := stage80_arith calls bs env2 { s with mem := m1 } i masks q d im w
    prevS quote h14_2 h74_2 h75_2 h76_2 h83_2 h84_2 h1_2 h85_2 hq hd him hw
  have hseg5 := stage80_store calls bs env3 { s with mem := m1 } entw i q d im w prevS
    h16_3 h110_3
  have hseg6 := stage80_call2 calls bs env3
    { s with mem := (writeBytes m1 entw
        (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8)) }
    m3 i k k' bsw ctl im entw masks ar
    h16_3 h81_3 h82_3 h60_3 h77_3 h78_3 h75_3 hcallEntry hbsw hctl him3
  have hseg7 := stage80_esc calls env4 { s with mem := m3 } m4 bsw ctl im i
    ar.xp xcount xcarry h112_4 h113_4 h114_4 h81_4 h64_4 h9_4 h15_4 hcallEsc
  have hseg8 := stage80_lifetime_end calls env4 { s with mem := m4 } entw
    h16_4 hcallLifetimeEnd
  have hseg9 := stage80_tail2 calls bs ar env4 { s with mem := m4 } i h81_4 h79_4
  rw [JsonB8Steps.denoteCode_append_apply hseg2] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg3] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg4] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg5] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg6] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg7] <;> (first | rfl | decide | skip)
  rw [JsonB8Steps.denoteCode_append_apply hseg8] <;> (first | rfl | decide | skip)
  exact hseg9
/-! ### Frame transport -/

private theorem apart_symm {a n b m : Nat} (h : RegionsApart a n b m) :
    RegionsApart b m a n := by
  rcases h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- Shrink the second extent. -/
private theorem apart_mono_right {a n b m m' : Nat} (h : RegionsApart a n b m) (hm : m' ≤ m) :
    RegionsApart a n b m' := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- Shrink the first region to a sub-region. -/
private theorem apart_mono_left {a n b m a' n' : Nat} (h : RegionsApart a n b m)
    (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) : RegionsApart a' n' b m := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Shrink the second region to a sub-region. -/
private theorem apart_sub_right {a n b m b' m' : Nat} (h : RegionsApart a n b m)
    (h1 : b ≤ b') (h2 : b' + m' ≤ b + m) : RegionsApart a n b' m' := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A window-relative separation at the block's sixty-four bytes. -/
private theorem apart_window {a N b m off : Nat} (h : RegionsApart a N b m) (hoff : off + 64 ≤ N) :
    RegionsApart (a + off) 64 b m := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem unchanged_append {mem m1 m2 : Mem} {R1 R2 : List (Nat × Nat)}
    (h1 : UnchangedOutside mem m1 R1) (h2 : UnchangedOutside m1 m2 R2) :
    UnchangedOutside mem m2 (R1 ++ R2) := by
  intro a ha
  rw [h2 a (fun r hr => ha r (List.mem_append_right _ hr)),
    h1 a (fun r hr => ha r (List.mem_append_left _ hr))]

/-- A `readLanes32` over a region every byte of which a frame leaves alone. -/
private theorem readLanes32_of_apart {m M : Mem} {a k : Nat} {R : List (Nat × Nat)}
    (hframe : UnchangedOutside m M R)
    (hapart : ∀ r ∈ R, RegionsApart r.1 r.2 a (4 * k)) :
    readLanes32 M a k = readLanes32 m a k := by
  refine JsonEntrySteps.readLanes32_congr_bytes (fun j hj => ?_)
  exact hframe (a + j) (fun r hr => by
    rcases hapart r hr with h | h
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; omega)

/-- A `readBytes` over a region every byte of which a frame leaves alone. -/
private theorem readBytes_of_apart {m M : Mem} {a n : Nat} {R : List (Nat × Nat)}
    (hframe : UnchangedOutside m M R)
    (hapart : ∀ r ∈ R, RegionsApart r.1 r.2 a n) :
    readBytes M a n = readBytes m a n := by
  refine JsonEntrySteps.readBytes_congr_bytes (fun j hj => ?_)
  exact hframe (a + j) (fun r hr => by
    rcases hapart r hr with h | h
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; omega)

private theorem hasBytes_of_apart {m M : Mem} {a n : Nat} {R : List (Nat × Nat)}
    (hframe : UnchangedOutside m M R)
    (hapart : ∀ r ∈ R, RegionsApart r.1 r.2 a n)
    (hm : HasBytes m a n) : HasBytes M a n := by
  obtain ⟨vs, hvs⟩ := hm
  exact ⟨vs, by rw [readBytes_of_apart hframe hapart, hvs]⟩

private theorem carryPair_frame {m M : Mem} {a : Nat} {st : ClassState} {o p : Bool}
    {R : List (Nat × Nat)} (hpair : carryPair m a st o p)
    (hframe : UnchangedOutside m M R)
    (hapart : ∀ r ∈ R, RegionsApart r.1 r.2 a 16) :
    carryPair M a st o p := by
  obtain ⟨h16, hodd⟩ := hpair
  exact ⟨by rw [readBytes_of_apart hframe hapart, h16], hodd⟩

/-- A readable lane stream's byte range reads back. -/
private theorem readBytes_some_of_readLanes32 {m : Mem} {a k : Nat} {l : List Nat}
    (h : readLanes32 m a k = some l) :
    ∃ bs : List UInt8, readBytes m a (4 * k) = some bs := by
  induction k generalizing a l with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
      simp only [readLanes32] at h
      cases hb : readBytes m a 4 with
      | none => rw [hb] at h; cases h
      | some bs =>
          rw [hb] at h
          cases hr : readLanes32 m (a + 4) k with
          | none => rw [hr] at h; cases h
          | some rest =>
              obtain ⟨bs2, hbs2⟩ := ih hr
              refine ⟨bs ++ bs2, ?_⟩
              rw [show 4 * (k + 1) = 4 + 4 * k from by omega]
              exact JsonEntrySteps.readBytes_append m 4 a bs (4 * k) bs2 hb hbs2

/-- A lane stream survives a byte-identical read of its range. -/
private theorem readLanes32_congr_readBytes {m M : Mem} {a k : Nat} {l : List Nat}
    (hm : readLanes32 m a k = some l)
    (h : readBytes M a (4 * k) = readBytes m a (4 * k)) :
    readLanes32 M a k = some l := by
  obtain ⟨bs, hbs⟩ := readBytes_some_of_readLanes32 hm
  have hMbs : readBytes M a (4 * k) = some bs := by rw [h, hbs]
  rw [JsonEntrySteps.readLanes32_congr_bytes (fun j hj =>
    (readByte_of_readBytes hMbs hj).trans (readByte_of_readBytes hbs hj).symm)]
  exact hm

/-! ### The B8 emitter at the block's own arguments -/

private theorem entryB8_at_block (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (i k : Nat) (mem : Mem) (ent next : Nat) (w : BitVec 64)
    (hi64 : (BitVec.ofNat 64 i).toNat = i)
    (hblk32 : 64 * ((BitVec.ofNat 64 i).toNat + 1) + 63 < 2 ^ 32)
    (hword : readBytes mem ent (8 * [w].length) = some (wordsOf [w]))
    (hdisj : ent + 8 * [w].length ≤ ar.ep ∨
      ar.ep + 4 * (k + 64 * [w].length + 8) ≤ ent)
    (hk63 : k + 64 * [w].length + 9 < 2 ^ 63) :
    ∃ (k' : Nat) (mem' : Mem),
      stageCalls base ar.win "leanllvm_json_entry_b8"
        [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
         .int 64 (BitVec.ofNat 64 k)] mem next = some
        { ret := .int 64 (BitVec.ofNat 64 k'), mem := mem', next := next } ∧
      k' = k + BitLanes.ctpop w ∧
      readLanes32 mem' (ar.ep + 4 * k) (BitLanes.ctpop w) =
        some (positionsOf w (64 * i)) ∧
      (∀ a, a < ar.ep + 4 * k ∨ ar.ep + 4 * (k' + 7) ≤ a →
        readByte mem' a = readByte mem a) := by
  have hblk32i : 64 * (i + 1) + 63 < 2 ^ 32 := by
    rw [← hi64]
    exact hblk32
  obtain ⟨k', mem', hrun, hk', hread, hframe⟩ :=
    JsonB8Steps.entry_b8_refines [w] i 1 k mem ent ar.ep
      (by simp) hblk32i hword hdisj hk63
  have hent : readBytes mem ent (8 * [w].length) = some (wordsOf [w]) := by
    simpa [wordsOf, wordBytes] using hword
  have hwa : wordsAt mem ent 1 = [w] :=
    wordsAt_eq (by simp) hent
  have hrunN : runFuel entryCalls
      (Γ_entry_b8.budget
        [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
         .int 64 (BitVec.ofNat 64 k)] mem)
      entryB8Function
      (EntryState entryB8Function
        [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
         .int 64 (BitVec.ofNat 64 k)] mem next)
      = some (.ret (some (.int 64 (BitVec.ofNat 64 k'))) mem') := by
    have hbud : Γ_entry_b8.budget
        [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
         .int 64 (BitVec.ofNat 64 k)] mem = JsonB8Steps.b8RunSteps [w] + 1 + 2 := by
      rw [show Γ_entry_b8.budget
          [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
           .int 64 (BitVec.ofNat 64 k)] mem =
          JsonB8Steps.b8RunSteps (wordsAt mem ent 1) + 1 + 2 from rfl]
      rw [hwa]
    rw [hbud, entry_b8_next_independent _ mem _ next 1]
    simpa [EntryState, initState] using hrun
  have hcall : stageCalls base ar.win "leanllvm_json_entry_b8"
      [.ptr ent, .int 64 (BitVec.ofNat 64 i), .int 64 (litv 64 1), .ptr ar.ep,
       .int 64 (BitVec.ofNat 64 k)] mem next = some
      { ret := .int 64 (BitVec.ofNat 64 k'), mem := mem', next := next } := by
    rw [show "leanllvm_json_entry_b8" = entryB8Symbol from rfl, stageCalls_entry_b8]
    unfold envForUnit
    rw [if_pos rfl, hrunN]
    rfl
  have hk'w : k' = k + BitLanes.ctpop w := by simpa using hk'
  refine ⟨k', mem', hcall, hk'w, ?_, hframe⟩
  have h := hread
  rw [hk'w, Nat.add_sub_cancel_left, streamPrefix_one_eq] at h
  simpa using h

/-! ### Arithmetic and the two heads' cells -/

private theorem b_ofNat_add_one {i : Nat} (h : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + litv 64 1 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, litv_one_toNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem b_blocksOf_lt (bs : List UInt8) (hn : bs.length ≤ 2 ^ 30 - 1) :
    blocksOf bs.length < 2 ^ 64 := by
  have hb24 : blocksOf bs.length ≤ 2 ^ 24 := by
    unfold blocksOf
    have h1' : bs.length + 63 ≤ 2 ^ 30 + 62 := by omega
    calc (bs.length + 63) / 64 ≤ (2 ^ 30 + 62) / 64 := Nat.div_le_div_right h1'
      _ = 2 ^ 24 := by decide
  omega

private theorem b_icmp_eq_zero (bs : List UInt8) {i : Nat}
    (hi : i + 1 < blocksOf bs.length) (hn : bs.length ≤ 2 ^ 30 - 1) :
    evalICmp .eq (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (blocksOf bs.length)) = 0 := by
  have hb64 := b_blocksOf_lt bs hn
  have hi64 : i + 1 < 2 ^ 64 := by omega
  have hne : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 (blocksOf bs.length) := by
    intro hh
    have h2 := congrArg BitVec.toNat hh
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
      Nat.mod_eq_of_lt hb64] at h2
    omega
  unfold evalICmp
  rw [show decide (BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 (blocksOf bs.length)) = false
    from decide_eq_false hne]
  rfl

private theorem b_icmp_eq_one (bs : List UInt8) {i : Nat}
    (hi : i + 1 = blocksOf bs.length) :
    evalICmp .eq (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (blocksOf bs.length)) = 1 := by
  rw [hi]
  simp [evalICmp]

private theorem b_lshr63 (x : BitVec 64) :
    (x >>> (litv 64 63).toNat) =
      BitVec.ofNat 64 (if x.getLsbD 63 then 1 else 0) := by
  rw [show (litv 64 63).toNat = 63 from rfl]
  apply BitVec.toNat_inj.mp
  rw [ushr63_toNat, BitVec.toNat_ofNat]
  by_cases h : x.getLsbD 63
  · simp only [h, if_true, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  · simp only [h, if_false]
    decide

private theorem b_scalar_succ (bs : List UInt8) (i : Nat) :
    stage1PrevS bs (i + 1) = (kScalarWord bs i).getLsbD 63 := by
  simp [stage1PrevS, kScalarWord, kCarry]

private theorem b_104 (bs : List UInt8) (i : Nat) (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i)) :
    v104 q d im w =
      BitVec.ofNat 64 (if stage1PrevS bs (i + 1) then 1 else 0) := by
  have h95 : v95 q d im w = kScalarWord bs i := by
    subst hq; subst hd; subst him; subst hw
    simp only [v95, v94, v93, v92, kScalarWord, specScalar64]
    rw [xor_negOne]
    congr 1
    ac_rfl
  simp only [v104, h95, b_lshr63, b_scalar_succ]

private theorem b_kCarry_oddRun_succ (bs : List UInt8) {i : Nat}
    (hi : i < blocksOf bs.length) :
    (kCarry bs (i + 1)).oddRun =
      (lastBackslash bs (i + 1) && (kCarry bs (i + 1)).oddRun) := by
  rw [kCarry_succ_carry64 bs hi, lastBackslash_succ]
  exact carry64_oddRun_and_self _ _ _

private theorem stage80Out_116 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80Out env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%116" = some (.int 1 (evalICmp .eq
        (BitVec.ofNat 64 i + litv 64 1) (BitVec.ofNat 64 (blocksOf bs.length)))) := by
  simp only [stage80Out, cells]
  rw [lookupName_cons_self]

private theorem stage80Out_115 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80Out env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%115" = some (.int 64 (BitVec.ofNat 64 i + litv 64 1)) := by
  simp only [stage80Out, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem stage80Out_104 (env : Env) (win ep xp carry xcount entw xcarry masks : Nat)
    (bs : List UInt8) (i k : Nat) (quote : BitVec 64) (prevS : Bool)
    (q d im w bsw ctl : BitVec 64) (k' : Nat) :
    lookupName (stage80Out env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%104" = some (.int 64 (v104 q d im w)) := by
  simp only [stage80Out, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem b_phiCell84 (env : Env) (i k : Nat) (quote : BitVec 64) (prevS : Bool) :
    lookupName (cells (stage80PhiCells i k quote prevS) env) "%84" =
      some (.int 64 quote) := by
  simp only [stage80PhiCells, cells]
  rw [lookupName_cons_self]

private theorem b_phiCell83 (env : Env) (i k : Nat) (quote : BitVec 64) (prevS : Bool) :
    lookupName (cells (stage80PhiCells i k quote prevS) env) "%83" =
      some (.int 64 (prev01 prevS)) := by
  simp only [stage80PhiCells, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem b_phiCell82 (env : Env) (i k : Nat) (quote : BitVec 64) (prevS : Bool) :
    lookupName (cells (stage80PhiCells i k quote prevS) env) "%82" =
      some (.int 64 (BitVec.ofNat 64 k)) := by
  simp only [stage80PhiCells, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

private theorem b_phiCell81 (env : Env) (i k : Nat) (quote : BitVec 64) (prevS : Bool) :
    lookupName (cells (stage80PhiCells i k quote prevS) env) "%81" =
      some (.int 64 (BitVec.ofNat 64 i)) := by
  simp only [stage80PhiCells, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  rw [lookupName_cons_self]

/-- The head's lookup facts survive the four phi cells: none of the head's names
is one block 80's phis define. -/
private theorem b_head_phi (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64)
    (prevS : Bool) (mem : Mem) (env : Env)
    (h : StageLoopHead bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env) :
    StageLoopHead bs ar carry xcarry entw xcount masks i k nxp quote prevS mem
      (cells (stage80PhiCells i k quote prevS) env) := by
  obtain ⟨hle, hwin, hep, hxp, hcnt, hhas, hcarry, hpair, hquote, hprevS,
    h79, h70, h60, h64, h9, h13, h14, h15, h74, h75, h76, h77, h78, h16, h1⟩ := h
  refine ⟨hle, hwin, hep, hxp, hcnt, hhas, hcarry, hpair, hquote, hprevS,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [stage80PhiCells, cells])
  all_goals (repeat rw [lookupName_cons_ne _ _ (by decide)])
  all_goals assumption

private theorem b_readBytes_present {m : Mem} :
    ∀ {n : Nat} {bs : List UInt8} {a : Nat}, readBytes m a n = some bs →
      ∀ k, k < n → ∃ c, readByte m (a + k) = some c
  | 0, bs, a, h, k, hk => by omega
  | n + 1, bs, a, h, 0, hk => by
      simp only [readBytes] at h
      split at h
      · cases h
      · rename_i c hc
        exact ⟨c, by simpa using hc⟩
  | n + 1, bs, a, h, k + 1, hk => by
      simp only [readBytes] at h
      split at h
      · cases h
      · rename_i c hc
        split at h
        · cases h
        · rename_i rest hr
          obtain ⟨c', hc'⟩ := b_readBytes_present (n := n) hr k (by omega)
          exact ⟨c', by rw [show a + (k + 1) = (a + 1) + k from by omega]; exact hc'⟩

private theorem b_hasBytes_of_byte {m : Mem} {a n : Nat}
    (h : ∀ j, j < n → ∃ c, readByte m (a + j) = some c) :
    ∃ vs, readBytes m a n = some vs := by
  induction n generalizing a with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
      obtain ⟨c, hc⟩ := h 0 (by omega)
      have hc' : readByte m a = some c := by simpa using hc
      obtain ⟨vs, hvs⟩ := ih (a := a + 1) (fun j hj => by
        obtain ⟨c', hc''⟩ := h (j + 1) (by omega)
        exact ⟨c', by rw [show a + 1 + j = a + (j + 1) from by omega]; exact hc''⟩)
      refine ⟨c :: vs, ?_⟩
      simp only [readBytes]
      rw [hc', hvs]

private theorem b_hasBytes_present {m : Mem} {a k : Nat} (h : HasBytes m a k)
    (j : Nat) (hj : j < k) : ∃ c, readByte m (a + j) = some c := by
  obtain ⟨vs, hvs⟩ := h
  exact b_readBytes_present hvs j hj

/-- The block's clamp mask at any block, not only the last: `v109` is
`limMask (n - 64 i)` whenever block `i` starts before `n`. -/
private theorem b_v109_eq_limMask {n i : Nat} (hi : i < 2 ^ 58) (hlt : 64 * i < n)
    (hn64 : n < 2 ^ 64) :
    v109 n i = limMask (n - 64 * i) := by
  have h105 : v105 n i = BitVec.ofNat 64 (n - 64 * i) := by
    unfold v105
    rw [sh6_ofNat_eq hi]
    exact ofNat64_sub (by omega) hn64
  have htoNat : (v105 n i).toNat = n - 64 * i := by
    rw [h105, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h64 : (litv 64 64).toNat = 64 := by decide
  have h106 : v106 n i = (1 : BitVec 1) ↔ n - 64 * i < 64 := by
    unfold v106
    rw [evalICmp_ult_one_iff, htoNat, h64]
  have hlt64 : n - 64 * i < 2 ^ 64 := by omega
  by_cases h : n - 64 * i < 64
  · have hv : v106 n i = 1 := h106.2 h
    simp only [v109, if_pos hv]
    have hc : v108 n i = ~~~(negOne <<< (n - 64 * i)) := by
      simp only [v108, v107]
      rw [htoNat, xor_negOne]
    rw [hc]
    rw [show ~~~(negOne <<< (n - 64 * i)) = clampWord (n - 64 * i) from by
      rw [clampWord, if_pos h]]
    exact clampWord_eq_limMask _ hlt64
  · have hv : ¬ (v106 n i = 1) := fun hh => h (h106.1 hh)
    simp only [v109, if_neg hv]
    show negOne = limMask (n - 64 * i)
    rw [limMask, if_neg (by omega)]

/-- The block's stored word is the model's entry word at every block, not only
the last. -/
private theorem b_word_eq (bs : List UInt8) (i : Nat) (prevS : Bool)
    (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hprev : prevS = stage1PrevS bs i) (hlo : 64 * i < bs.length)
    (hi58 : i < 2 ^ 58) (hn64 : bs.length < 2 ^ 64) :
    stage80Raw bs.length i q d im w prevS = kEntryWord bs i prevS := by
  have hEntry := entryWord_at_block bs i prevS (bs.length) q d im w hq hd him hw hprev rfl
  rw [← hEntry.1]
  have hlim := b_v109_eq_limMask (n := bs.length) (i := i) hi58 hlo hn64
  simp only [stage80Raw, stage80_v103, hlim]
private theorem b_restOut_79 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%79" = some (Value.int 64 (BitVec.ofNat 64 (blocksOf bs.length)))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%79" = some (Value.int 64 (BitVec.ofNat 64 (blocksOf bs.length))) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_70 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%70" = some (Value.ptr win)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%70" = some (Value.ptr win) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_60 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%60" = some (Value.ptr ep)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%60" = some (Value.ptr ep) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_64 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%64" = some (Value.ptr xp)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%64" = some (Value.ptr xp) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_9 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%9" = some (Value.ptr xcount)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%9" = some (Value.ptr xcount) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_13 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%13" = some (Value.ptr carry)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%13" = some (Value.ptr carry) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_14 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%14" = some (Value.ptr masks)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%14" = some (Value.ptr masks) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_15 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%15" = some (Value.ptr xcarry)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%15" = some (Value.ptr xcarry) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_74 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%74" = some (Value.ptr (masks + 8))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%74" = some (Value.ptr (masks + 8)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_75 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%75" = some (Value.ptr (masks + 16))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%75" = some (Value.ptr (masks + 16)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_76 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%76" = some (Value.ptr (masks + 24))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%76" = some (Value.ptr (masks + 24)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_77 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%77" = some (Value.ptr (masks + 32))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%77" = some (Value.ptr (masks + 32)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_78 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%78" = some (Value.ptr (masks + 40))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%78" = some (Value.ptr (masks + 40)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_16 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%16" = some (Value.ptr entw)) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%16" = some (Value.ptr entw) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

private theorem b_restOut_1 {env : Env} {win ep xp carry xcount entw xcarry masks : Nat}
    {bs : List UInt8} {i k : Nat} {quote : BitVec 64} {prevS : Bool}
    {q d im w bsw ctl : BitVec 64} {k' : Nat}
    (h : lookupName env "%1" = some (Value.int 64 (BitVec.ofNat 64 bs.length))) :
    lookupName (stage80RestOut env win ep xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k') "%1" = some (Value.int 64 (BitVec.ofNat 64 bs.length)) := by
  simp only [stage80RestOut, cells]
  repeat rw [lookupName_cons_ne _ _ (by decide)]
  exact h

/-- The regions one block-80 body writes: the two staged streams at their full
extents, the entry word slot, the two carry slots, the escape count and the
48-byte mask record. -/
private def loopWriteRegions {bs : List UInt8} {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) : List (Nat × Nat) :=
  [(ar.ep, 4 * ar.epWords), (ar.xp, 4 * ar.xpWords), (entw, 8), (xcarry, 16),
   (xcount, 8), (carry, 24), (masks, 48)]

/-- The regions the block loop's iterations write: the two staged streams at
their full extents, the entry word slot, the two carry slots, the escape count
and the 48-byte mask record. -/
def stageLoopWrites {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (Nat × Nat) :=
  [(fr.arena.ep, 4 * fr.arena.epWords), (fr.arena.xp, 4 * fr.arena.xpWords),
   (fr.entw, 8), (fr.xcarry, 16), (fr.xcount, 8), (fr.carry, 24), (fr.masks, 48)]

/-- One block-80 body after its phis: the mask call, the word, the entry emitter,
the escape call and the two counters.  It runs `stage80Rest` at the caller's
state, so both heads share it; the terminator is the caller's. -/
private theorem stageLoop_step_post (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64)
    (prevS : Bool) (mem : Mem) (env : Env) (next : Nat) (pc : String) (spre : Option String)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks)
    (h81 : lookupName env "%81" = some (.int 64 (BitVec.ofNat 64 i)))
    (h82 : lookupName env "%82" = some (.int 64 (BitVec.ofNat 64 k)))
    (h83 : lookupName env "%83" = some (.int 64 (prev01 prevS)))
    (h84 : lookupName env "%84" = some (.int 64 quote))
    (mem0 : Mem)
    (hlframe : UnchangedOutside mem0 mem
      (loopWriteRegions ar carry xcarry entw xcount masks))
    (h69 : lookupName env "%69" = some (.ptr ar.window)) :
    ∃ (q d im w bsw ctl : BitVec 64) (k' nxp' : Nat) (m1 m3 m4 : Mem) (env' : Env),
      k' = k + (kEntryBlock bs i).length ∧
      nxp' = nxp + (kEscapeBlockAt bs i).length ∧
      denoteCode (stageCalls base ar.win) stage80Rest
        { env := env, mem := mem, next := next, pc := pc, pre := spre } =
        some { env := env', mem := m4, next := next, pc := pc, pre := spre } ∧
      StageLoopHead bs ar carry xcarry entw xcount masks (i + 1) k' nxp'
        (kQuotePrefix bs (i + 1)) (stage1PrevS bs (i + 1)) m4 env' ∧
      lookupName env' "%115" = some (.int 64 (BitVec.ofNat 64 (i + 1))) ∧
      lookupName env' "%111" = some (.int 64 (BitVec.ofNat 64 k')) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (i + 1))) ∧
      lookupName env' "%104" = some (.int 64 (BitVec.ofNat 64
        (if stage1PrevS bs (i + 1) then 1 else 0))) ∧
      lookupName env' "%116" = some (.int 1 (evalICmp .eq (BitVec.ofNat 64 (i + 1))
        (BitVec.ofNat 64 (blocksOf bs.length)))) ∧
      UnchangedOutside mem0 m4 (loopWriteRegions ar carry xcarry entw xcount masks) ∧
      lookupName env' "%69" = some (.ptr ar.window) := by
  obtain ⟨-, hwin, hep, hxp, hcnt, hhas, hcarry, hpair, hquote, hprevS, h79, h70,
    h60, h64, h9, h13, h14, h15, h74, h75, h76, h77, h78, h16, h1⟩ := hhead
  -- block arithmetic
  have hiLt : i < blocksOf bs.length := hi
  have hb24 : blocksOf bs.length ≤ 2 ^ 24 := by
    unfold blocksOf
    have h1' : bs.length + 63 ≤ 2 ^ 30 + 62 := by omega
    calc (bs.length + 63) / 64 ≤ (2 ^ 30 + 62) / 64 := Nat.div_le_div_right h1'
      _ = 2 ^ 24 := by decide
  have hi58 : i < 2 ^ 58 := by omega
  have hn64 : bs.length < 2 ^ 64 := by omega
  have hi64 : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h64i_lt : 64 * i < bs.length := by
    have h := blocksOf_lt bs.length
    omega
  have hblk32 : 64 * i + 64 < 2 ^ 32 := by
    have h : 64 * blocksOf bs.length ≤ 2 ^ 30 := by
      calc 64 * blocksOf bs.length ≤ 64 * 2 ^ 24 := Nat.mul_le_mul_left 64 hb24
        _ = 2 ^ 30 := by decide
    have hle : i + 1 ≤ blocksOf bs.length := by omega
    have h2 : 64 * (i + 1) ≤ 64 * blocksOf bs.length := Nat.mul_le_mul_left 64 hle
    omega
  have hblk32e : 64 * ((BitVec.ofNat 64 i).toNat + 1) + 63 < 2 ^ 32 := by
    rw [hi64]; omega
  have hk64 : k < 2 ^ 64 := by
    have hk : k = (kEntryPrefix bs i).length :=
      (readLanes32_length mem ar.ep k (kEntryPrefix bs i) hep).symm
    have := kEntryPrefix_length_le bs i
    have h : 64 * i ≤ 2 ^ 30 := by
      have hb : 64 * blocksOf bs.length ≤ 2 ^ 30 := by
        calc 64 * blocksOf bs.length ≤ 64 * 2 ^ 24 := Nat.mul_le_mul_left 64 hb24
          _ = 2 ^ 30 := by decide
      omega
    omega
  -- the loop's separations
  rcases hsep with ⟨hwin_ep, hwin_xp, hep_xp, hentw_ep, hentw_xc, hxc_xp, hcarry_xc,
    hmasks_win, hmasks_ep, hmasks_xp, hmasks_entw, hmasks_carry, hmasks_xc, hmasks_xcount,
    hwin_carry, hxp_carry, hep_carry, hep_xc, hwin_xcount, hwin_xc, hep_xcount,
    hcarry_xcount, hxcount_xc, hxp_xc, hentw_win, hentw_xp, hentw_carry,
    hentw_xcount⟩
  have hsepM : RegionsApart (ar.win + 64 * i) 64 carry 24 ∧
      RegionsApart (ar.win + 64 * i) 64 masks 48 ∧ RegionsApart carry 24 masks 48 := by
    refine ⟨apart_window hwin_carry (by omega),
      apart_window (apart_symm hmasks_win) (by omega), apart_symm hmasks_carry⟩
  obtain ⟨m1, q, d, im, w, bsw, ctl, hcallMasks64, hqE, hdE, himE, hwE, hbsE, hctlE,
    hrq, hrd, hrim, hrw, hrbs, hrctl, hcarry1, hframeMasks⟩ :=
    masks_at_block bs ar i mem carry masks next hiLt hwin hcarry hsepM
  -- the staged cursors
  have hk : k = (kEntryPrefix bs i).length :=
    (readLanes32_length mem ar.ep k (kEntryPrefix bs i) hep).symm
  have hnxp : nxp = (kEscapePrefix bs i).length :=
    (readLanes32_length mem ar.xp nxp (kEscapePrefix bs i) hxp).symm
  have hk_le : k ≤ 64 * i := by rw [hk]; exact kEntryPrefix_length_le bs i
  have hnxp_le : nxp ≤ 64 * i := by rw [hnxp]; exact kEscapePrefix_length_le bs i
  have hepWords : ar.epWords = 64 * blocksOf bs.length + 8 := rfl
  have hxpWords : ar.xpWords = 64 * blocksOf bs.length + 72 := rfl
  have hk_ep : k ≤ ar.epWords := by rw [hepWords]; omega
  have hnxp_blocks : nxp ≤ 64 * blocksOf bs.length := by omega
  have hbr : batchReserve = 8 := rfl
  have hpslen : (kEscapeBlockAt bs i).length ≤ 64 := kEscapeBlockAt_length_le bs i
  have hxnBound : nxp + (kEscapeBlockAt bs i).length + batchReserve ≤ ar.xpWords := by
    rw [hxpWords]; omega
  -- the word
  have hword : stage80Raw bs.length i q d im w prevS = kEntryWord bs i prevS :=
    b_word_eq bs i prevS q d im w hqE hdE himE hwE hprevS h64i_lt hi58 hn64
  have hposGep : (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat < 2 ^ 63 := by
    rw [signExt64_toNat, sh6_ofNat_toNat hi58]
    omega
  have hcallMasks : stageCalls base ar.win "leanllvm_json_s1_masks"
      [.ptr (ar.win + (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat),
       .ptr carry, .ptr masks] mem next
      = some { ret := voidRet, mem := m1, next := next } := by
    rw [signExt64_toNat, sh6_ofNat_toNat hi58]
    exact hcallMasks64
  -- the entry call
  have hword8 : readBytes (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      entw (8 * [stage80Raw bs.length i q d im w prevS].length) =
      some (wordsOf [stage80Raw bs.length i q d im w prevS]) := by
    rw [JsonS1BlocksRecordFrame.wordsOf_singleton, List.length_cons, List.length_nil,
      show 8 * 1 = (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8).length from by
        rw [natToBytes_length]]
    exact readBytes_writeBytes_same m1 _ (addr := entw)
  have hdisj : entw + 8 * [stage80Raw bs.length i q d im w prevS].length ≤ ar.ep ∨
      ar.ep + 4 * (k + 64 * [stage80Raw bs.length i q d im w prevS].length + 8) ≤ entw := by
    rw [List.length_cons, List.length_nil]
    rcases hentw_ep with h | h
    · exact Or.inl (by omega)
    · refine Or.inr ?_
      have h4 : 4 * (k + 64 * 1 + 8) ≤ 4 * ar.epWords :=
        Nat.mul_le_mul_left 4 (by omega)
      omega
  have hk63e : k + 64 * [stage80Raw bs.length i q d im w prevS].length + 9 < 2 ^ 63 := by
    rw [List.length_cons, List.length_nil]
    have h : 64 * i ≤ 2 ^ 30 := by
      have hb : 64 * blocksOf bs.length ≤ 2 ^ 30 := by
        calc 64 * blocksOf bs.length ≤ 64 * 2 ^ 24 := Nat.mul_le_mul_left 64 hb24
          _ = 2 ^ 30 := by decide
      omega
    omega
  obtain ⟨k', m3, hcallEntry, hk'eq, hreadEntry, hframeEntry⟩ :=
    entryB8_at_block bs ar i k
      (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      entw next (stage80Raw bs.length i q d im w prevS) hi64 hblk32e hword8 hdisj hk63e
  have hk'_le : k' ≤ 64 * blocksOf bs.length := by
    have hc : BitLanes.ctpop (stage80Raw bs.length i q d im w prevS) ≤ 64 := by
      rw [BitLanes.ctpop_eq_setLanes_length]; exact BitLanes.setLanes_length_le _
    rw [hk'eq]; omega
  have hk'ge : k ≤ k' := by rw [hk'eq]; omega
  have hk'ep : k' + 7 ≤ ar.epWords := by rw [hepWords]; omega
  -- the two frames
  have hB : UnchangedOutside m1 (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      [(entw, 8)] := by
    exact (UnchangedOutside.refl' m1 [(entw, 8)]).write_le (a := entw) (w := 8)
      ⟨(entw, 8), by simp, le_rfl, le_rfl⟩
      (by rw [natToBytes_length])
  have hC : UnchangedOutside (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      m3 [(ar.ep + 4 * k, 4 * (k' + 7) - 4 * k)] := by
    intro a ha
    apply hframeEntry
    by_contra hcon
    exact ha (ar.ep + 4 * k, 4 * (k' + 7) - 4 * k) (by simp) ⟨by omega, by omega⟩
  have hB8 : UnchangedOutside (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      m3 [(ar.ep, 4 * (k' + 7))] := by
    intro a ha
    apply hframeEntry
    by_contra hcon
    exact ha (ar.ep, 4 * (k' + 7)) (by simp) (by omega)
  -- mask words read back at the entry call's memory
  have hbsw3 : readBytes m3 (masks + 32) 8 = some (natToBytes bsw.toNat 8) := by
    rw [readBytes_of_apart (unchanged_append hB hC) (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact apart_sub_right (apart_symm hmasks_entw) (by omega) (by omega)
      · exact apart_sub_right
          (apart_mono_left (apart_symm hmasks_ep) (by omega) (by omega)) (by omega) (by omega))]
    exact hrbs
  have hctl3 : readBytes m3 (masks + 40) 8 = some (natToBytes ctl.toNat 8) := by
    rw [readBytes_of_apart (unchanged_append hB hC) (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact apart_sub_right (apart_symm hmasks_entw) (by omega) (by omega)
      · exact apart_sub_right
          (apart_mono_left (apart_symm hmasks_ep) (by omega) (by omega)) (by omega) (by omega))]
    exact hrctl
  have him3 : readBytes m3 (masks + 16) 8 = some (natToBytes im.toNat 8) := by
    rw [readBytes_of_apart (unchanged_append hB hC) (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact apart_sub_right (apart_symm hmasks_entw) (by omega) (by omega)
      · exact apart_sub_right
          (apart_mono_left (apart_symm hmasks_ep) (by omega) (by omega)) (by omega) (by omega))]
    exact hrim
  -- the composite frame to the entry call's memory
  have hMB : UnchangedOutside mem
      (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      [(masks, 48), (carry, 24), (entw, 8), (ar.ep + 4 * k, 4 * (k' + 7) - 4 * k)] :=
    (UnchangedOutside.of_subset hframeMasks (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(masks, 48), by simp, le_rfl, le_rfl⟩
        · exact ⟨(carry, 24), by simp, le_rfl, le_rfl⟩)).trans'
      (UnchangedOutside.of_subset hB (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        obtain rfl := hq
        exact ⟨(entw, 8), by simp, le_rfl, le_rfl⟩))
  have hR3 : UnchangedOutside mem m3
      [(masks, 48), (carry, 24), (entw, 8), (ar.ep + 4 * k, 4 * (k' + 7) - 4 * k)] :=
    hMB.trans' (UnchangedOutside.of_subset hC (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        obtain rfl := hq
        exact ⟨(ar.ep + 4 * k, 4 * (k' + 7) - 4 * k), by simp, le_rfl, le_rfl⟩))
  -- the escape call's inputs, read at the entry call's memory
  have hwin3 : readBytes m3 ar.win (64 * blocksOf bs.length) = some (padded bs) := by
    rw [readBytes_of_apart hR3 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hmasks_win
      · exact apart_symm hwin_carry
      · exact hentw_win
      · exact apart_mono_left (apart_symm hwin_ep) (by omega) (by omega))]
    exact hwin
  have hcount3 : readBytes m3 xcount 8 = some (wordBytes 8 nxp) := by
    rw [readBytes_of_apart hR3 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hmasks_xcount
      · exact hcarry_xcount
      · exact hentw_xcount
      · exact apart_mono_left hep_xcount (by omega) (by omega))]
    exact hcnt
  have hpair3 : carryPair m3 xcarry (kCarry bs i) (lastBackslash bs i) (kCarry bs i).oddRun := by
    refine carryPair_frame hpair hR3 (fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hmasks_xc
    · exact hcarry_xc
    · exact hentw_xc
    · exact apart_mono_left hep_xc (by omega) (by omega)
  have hcap3 : HasBytes m3 ar.xp (4 * ar.xpWords) := by
    refine hasBytes_of_apart hR3 (fun r hr => ?_) hhas
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hmasks_xp
    · exact apart_symm hxp_carry
    · exact hentw_xp
    · exact apart_mono_left hep_xp (by omega) (by omega)
  have hnxp63 : nxp < 2 ^ 63 := by omega
  have hsepEsc : RegionsApart ar.xp (4 * ar.xpWords) xcount 8 ∧
      RegionsApart ar.xp (4 * ar.xpWords) xcarry 16 ∧ RegionsApart xcount 8 xcarry 16 ∧
      RegionsApart entw 8 ar.xp (4 * ar.xpWords) ∧ RegionsApart entw 8 xcount 8 ∧
      RegionsApart entw 8 xcarry 16 :=
    ⟨apart_symm hxc_xp, hxp_xc, hxcount_xc, hentw_xp, hentw_xcount, hentw_xc⟩
  obtain ⟨ps, m4, hpsEq, hcallEsc, hcnt4, hposRead4, hprefix4, hcarry4, hframeEsc⟩ :=
    escape_at_block bs ar i nxp m3 entw xcount xcarry next hiLt hwin3 hpair3 hcount3
      hnxp63 hnxp_blocks hcap3 hblk32 hsepEsc hn
  have hcallEsc' : stageCalls base ar.win "leanllvm_json_escape_list"
      [.int 64 bsw, .int 64 ctl, .int 64 im, .int 64 (BitVec.ofNat 64 i),
       .ptr ar.xp, .ptr xcount, .ptr xcarry] m3 next
      = some { ret := voidRet, mem := m4, next := next } := by
    have h := hcallEsc
    rw [← hbsE, ← hctlE, ← himE] at h
    exact h
  have hps64 : ps.length ≤ 64 := by rw [hpsEq]; exact hpslen
  have hpslen' : nxp + ps.length + batchReserve ≤ ar.xpWords := by
    rw [hpsEq]; exact hxnBound
  -- the escape's whole-stream capacity
  have hblk2' := readBytes_block64 bs hiLt hwin3
  have hblk2 : readBytes m3 (ar.win + blockAddr (BitVec.ofNat 64 i)) 64 =
      some (JsonS1MasksIR.block64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i)) := by
    rw [blockAddr, hi64, Nat.mul_comm]
    exact hblk2'
  have hbmxp : blockMax nxp ≤ ar.xpWords := by
    unfold blockMax batchReserve
    rw [hxpWords]
    omega
  have hkeep' : xcount + 8 ≤ ar.xp ∨ ar.xp + 4 * blockMax nxp ≤ xcount := by
    rcases hxc_xp with h | h
    · exact Or.inl h
    · exact Or.inr (by have := hbmxp; omega)
  have hcarr' : xcarry + 16 ≤ xcount ∨ xcount + 8 ≤ xcarry := by
    rcases hxcount_xc with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hcx' : xcarry + 16 ≤ ar.xp ∨ ar.xp + 4 * blockMax nxp ≤ xcarry := by
    rcases hxp_xc with h | h
    · exact Or.inr (by have := hbmxp; omega)
    · exact Or.inl h
  have hentXp : entw + 8 * 1 ≤ ar.xp ∨ ar.xp + 4 * blockMax nxp ≤ entw := by
    rcases hentw_xp with h | h
    · exact Or.inl h
    · exact Or.inr (by have := hbmxp; omega)
  have hentXn : entw + 8 * 1 ≤ xcount ∨ xcount + 8 ≤ entw := hentw_xcount
  have hentCarry : entw + 8 * 1 ≤ xcarry ∨ xcarry + 16 ≤ entw := hentw_xc
  have hhas288 : HasBytes m3 ar.xp (4 * blockMax nxp) := by
    obtain ⟨vs, hvs⟩ := hcap3
    have hK : 4 * blockMax nxp + (4 * ar.xpWords - 4 * blockMax nxp) = 4 * ar.xpWords := by
      have := hbmxp; omega
    exact ⟨vs.take (4 * blockMax nxp),
      (readBytes_split m3 ar.xp (4 * blockMax nxp)
        (4 * ar.xpWords - 4 * blockMax nxp) (by rw [hK]; exact hvs)).1⟩
  obtain ⟨r, hcallu, -, -, -, hpres_r, -, -, -, -⟩ :=
    escape_call_at_unit (base := ar.win) (xp := ar.xp) (xn := xcount) (carry := xcarry)
      (ent := entw) (blocks := 1) (xn0 := nxp) (blk0 := BitVec.ofNat 64 i)
      (bs := bsw) (ctl := ctl) (im := im)
      (lo := JsonScanSpec.blockLo (padded bs) i)
      (hi := JsonScanSpec.blockHi (padded bs) i) (st := kCarry bs i)
      (prevb := lastBackslash bs i) (prevs := (kCarry bs i).oddRun)
      (position := BitLanes.setLanes (lxWord ctl im
        (specRunStarts bsw (lastBackslash bs i && (kCarry bs i).oddRun))))
      hblk2 hbsE hctlE himE hpair3 hcount3 hnxp63 hkeep' hcarr' hcx' hhas288
      (by rw [hi64]; omega) rfl hentXp hentXn hentCarry
  have hunit : ∀ (args : List Value) (mem : Mem) (next : Nat),
      escapeListUnitCalls ar.win JsonEscapeIR.escapeListFunction.name args mem next =
      stageCalls base ar.win "leanllvm_json_escape_list" args mem next := by
    intro args mem next
    rw [show "leanllvm_json_escape_list" = escapeListSymbol from rfl, stageCalls_escape]
    rfl
  have rm0 : r.mem = m4 := by
    have h1 := hcallu
    rw [hunit] at h1
    exact congrArg CallOutcome.mem (Option.some.inj (h1.symm.trans hcallEsc'))
  have hpres4 : HasBytes m4 ar.xp (4 * blockMax nxp) := by
    rw [← rm0]; exact hpres_r
  have hcap4 : HasBytes m4 ar.xp (4 * ar.xpWords) := by
    apply b_hasBytes_of_byte
    intro j hj
    by_cases hjb : j < 4 * blockMax nxp
    · exact b_hasBytes_present hpres4 j hjb
    · have hout : ∀ rr ∈ escapeCallWriteRegions entw 1 ar.xp xcount xcarry
            (nxp + ps.length), ¬ (rr.1 ≤ ar.xp + j ∧ ar.xp + j < rr.1 + rr.2) := by
        intro rr hr
        simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
          List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · dsimp only
          rcases hentw_xp with h | h <;> omega
        · dsimp only
          unfold blockMax batchReserve at hjb
          omega
        · dsimp only
          rcases hxc_xp with h | h <;> omega
        · dsimp only
          rcases hxp_xc with h | h <;> omega
      obtain ⟨c, hc⟩ := b_hasBytes_present hcap3 j (by omega)
      exact ⟨c, (hframeEsc (ar.xp + j) hout).trans hc⟩
  -- the window and the carry slot survive to the escape call's memory
  have hcarryStore : readBytes
      (writeBytes m1 entw (natToBytes (stage80Raw bs.length i q d im w prevS).toNat 8))
      carry 24 = some (kCarrySlot bs (i + 1)) := by
    rw [JsonEntrySteps.readBytes_writeBytes_frame m1 _ entw carry 24 (by
      rcases hentw_carry with h | h
      · exact Or.inr h
      · exact Or.inl h)]
    exact hcarry1
  have hcarrym3 : readBytes m3 carry 24 = some (kCarrySlot bs (i + 1)) := by
    rw [readBytes_of_apart hB8 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl
      dsimp only
      rcases hep_carry with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h)]
    exact hcarryStore
  have hcarryM4 : readBytes m4 carry 24 = some (kCarrySlot bs (i + 1)) := by
    rw [readBytes_of_apart hframeEsc (fun rr hr => by
      simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
        List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only
        exact hentw_carry
      · dsimp only
        rcases hxp_carry with h | h
        · exact Or.inl (by have := hpslen'; omega)
        · exact Or.inr h
      · dsimp only
        rcases hcarry_xcount with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        rcases hcarry_xc with h | h
        · exact Or.inr h
        · exact Or.inl h)]
    exact hcarrym3
  have hwin4 : readBytes m4 ar.win (64 * blocksOf bs.length) = some (padded bs) := by
    rw [readBytes_of_apart hframeEsc (fun rr hr => by
      simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
        List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only
        rcases hentw_win with h | h
        · exact Or.inl (by rw [Nat.mul_one]; exact h)
        · exact Or.inr h
      · dsimp only
        rcases hwin_xp with h | h
        · exact Or.inr h
        · exact Or.inl (by have := hpslen'; omega)
      · dsimp only
        rcases hwin_xcount with h | h
        · exact Or.inr h
        · exact Or.inl h
      · dsimp only
        rcases hwin_xc with h | h
        · exact Or.inr h
        · exact Or.inl h)]
    exact hwin3
  -- the rest's denotation
  have hden := stage80_rest bs ar (stageCalls base ar.win) carry xcarry entw xcount masks
    i k quote prevS
    { env := env, mem := mem, next := next, pc := pc, pre := spre } env
    q d im w bsw ctl k' m1 m3 m4
    h81 h82 h83 h84 h79 h70 h60 h64 h9 h13 h14 h15 h16 h74 h75 h76 h77 h78 h1
    hposGep hcallMasks hrq hrd hrim hrw hcallEntry hbsw3 hctl3 him3 hcallEsc'
    (by simp only [stageCalls]; rfl) (by simp only [stageCalls]; rfl)
  -- the readouts at `i + 1`
  have hcatE : kEntryPrefix bs i ++ kEntryBlock bs i = kEntryPrefix bs (i + 1) :=
    kEntryPrefix_succ bs i
  have hcatX : kEscapePrefix bs i ++ kEscapeBlockAt bs i = kEscapePrefix bs (i + 1) :=
    kEscapePrefix_succ bs i
  have hR4 : UnchangedOutside mem m4
      ([(masks, 48), (carry, 24), (entw, 8), (ar.ep + 4 * k, 4 * (k' + 7) - 4 * k)] ++
        escapeCallWriteRegions entw 1 ar.xp xcount xcarry (nxp + ps.length)) :=
    unchanged_append hR3 hframeEsc
  -- the loop's own write regions, from the head memory
  have hloopFrame : UnchangedOutside mem0 m4
      (loopWriteRegions ar carry xcarry entw xcount masks) :=
    hlframe.trans' (UnchangedOutside.of_subset hR4 (fun q hq => by
      simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨(masks, 48), by simp [loopWriteRegions], le_rfl, le_rfl⟩
        · exact ⟨(carry, 24), by simp [loopWriteRegions], le_rfl, le_rfl⟩
        · exact ⟨(entw, 8), by simp [loopWriteRegions], le_rfl, le_rfl⟩
        · refine ⟨(ar.ep, 4 * ar.epWords), by simp [loopWriteRegions], by omega, ?_⟩
          have h : ar.epWords = 64 * blocksOf bs.length + 8 := rfl
          omega
      · simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨(entw, 8), by simp [loopWriteRegions], le_rfl, le_rfl⟩
        · refine ⟨(ar.xp, 4 * ar.xpWords), by simp [loopWriteRegions], by omega, ?_⟩
          have h : ar.xpWords = 64 * blocksOf bs.length + 72 := rfl
          omega
        · exact ⟨(xcount, 8), by simp [loopWriteRegions], le_rfl, le_rfl⟩
        · exact ⟨(xcarry, 16), by simp [loopWriteRegions], le_rfl, le_rfl⟩))
  refine ⟨q, d, im, w, bsw, ctl, k', nxp + ps.length, m1, m3, m4,
    stage80RestOut env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k quote prevS
      q d im w bsw ctl k',
    ?_, ?_, hden, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the entry count
    have hc : BitLanes.ctpop (stage80Raw bs.length i q d im w prevS) =
        (kEntryBlock bs i).length := by
      rw [← positionsOf_length (stage80Raw bs.length i q d im w prevS) (64 * i), hword,
        hprevS, kEntryBlock]
    rw [hk'eq, hc]
  · -- the escape count
    rw [hpsEq]
  · -- the next head
    refine ⟨Nat.succ_le_of_lt hi, hwin4, ?_, ?_, ?_, hcap4, hcarryM4,
      ⟨hcarry4, b_kCarry_oddRun_succ bs hi⟩, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the entry stream
      have hpref4 : readLanes32 m4 ar.ep k = some (kEntryPrefix bs i) := by
        rw [readLanes32_of_apart hR4 (fun r hr => by
          rw [List.mem_append] at hr
          rcases hr with hr | hr
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · dsimp only
              exact apart_mono_right hmasks_ep (by omega)
            · dsimp only
              exact apart_mono_right (apart_symm hep_carry) (by omega)
            · dsimp only
              exact apart_mono_right hentw_ep (by omega)
            · dsimp only
              exact Or.inr (by omega)
          · simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
              List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · dsimp only
              exact apart_mono_right hentw_ep (by omega)
            · dsimp only
              exact apart_mono_left
                  (apart_mono_right (apart_symm hep_xp) (by omega)) le_rfl (by
                    have := hpslen'; omega)
            · dsimp only
              exact apart_mono_right (apart_symm hep_xcount) (by omega)
            · dsimp only
              exact apart_mono_right (apart_symm hep_xc) (by omega))]
        exact hep
      have hblk4 : readLanes32 m4 (ar.ep + 4 * k)
          (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS)) = some (kEntryBlock bs i) := by
        have hframe : readLanes32 m4 (ar.ep + 4 * k)
            (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS))
            = readLanes32 m3 (ar.ep + 4 * k)
              (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS)) := by
          refine readLanes32_of_apart hframeEsc (fun rr hr => ?_)
          simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
            List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · dsimp only
            exact apart_sub_right hentw_ep (by omega) (by omega)
          · dsimp only
            exact apart_sub_right
                (apart_mono_left (apart_symm hep_xp) le_rfl
                  (by have := hpslen'; omega)) (by omega) (by omega)
          · dsimp only
            exact apart_sub_right (apart_symm hep_xcount) (by omega) (by omega)
          · dsimp only
            exact apart_sub_right (apart_symm hep_xc) (by omega) (by omega)
        rw [hframe, hreadEntry]
        rw [show positionsOf (stage80Raw bs.length i q d im w prevS) (64 * i) =
          kEntryBlock bs i from by rw [hword, hprevS, kEntryBlock]]
      have hadd := JsonEntrySteps.readLanes32_add m4 k ar.ep (kEntryPrefix bs i)
        (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS)) (kEntryBlock bs i)
        hpref4 hblk4
      rw [hcatE] at hadd
      rw [← hk'eq] at hadd
      exact hadd
    · -- the escape stream
      have hprefX3 : readLanes32 m3 ar.xp nxp = some (kEscapePrefix bs i) := by
        rw [readLanes32_of_apart hR3 (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact apart_mono_right hmasks_xp (by omega)
          · exact apart_mono_right (apart_symm hxp_carry) (by omega)
          · exact apart_mono_right hentw_xp (by omega)
          · exact apart_mono_right
              (apart_mono_left hep_xp (by omega) (by omega)) (by omega))]
        exact hxp
      have hprefX4 : readLanes32 m4 ar.xp nxp = some (kEscapePrefix bs i) :=
        readLanes32_congr_readBytes hprefX3 (by rw [hprefix4])
      have hblkX : readLanes32 m4 (ar.xp + 4 * nxp) (kEscapeBlockAt bs i).length
          = some (kEscapeBlockAt bs i) := by
        rw [← hpsEq]
        exact hposRead4
      have hadd := JsonEntrySteps.readLanes32_add m4 nxp ar.xp (kEscapePrefix bs i)
        (kEscapeBlockAt bs i).length (kEscapeBlockAt bs i) hprefX4 hblkX
      rw [hcatX] at hadd
      rw [← hpsEq] at hadd
      exact hadd
    · -- the count slot
      exact hcnt4
    · exact b_restOut_79 h79
    · exact b_restOut_70 h70
    · exact b_restOut_60 h60
    · exact b_restOut_64 h64
    · exact b_restOut_9 h9
    · exact b_restOut_13 h13
    · exact b_restOut_14 h14
    · exact b_restOut_15 h15
    · exact b_restOut_74 h74
    · exact b_restOut_75 h75
    · exact b_restOut_76 h76
    · exact b_restOut_77 h77
    · exact b_restOut_78 h78
    · exact b_restOut_16 h16
    · exact b_restOut_1 h1
  · -- `%115`
    rw [stage80RestOut_115]
    rw [b_ofNat_add_one (by omega)]
  · -- `%111`
    rw [stage80RestOut_111]
  · -- `%88`
    have hq' : q = quoteWord bs i := by rw [hqE]; rfl
    rw [stage80RestOut_88]
    rw [hq', hquote, BitVec.or_comm, ← kQuotePrefix_succ]
  · -- `%104`
    rw [stage80RestOut_104, b_104 bs i q d im w hqE hdE himE hwE]
  · -- `%116`
    rw [stage80RestOut_116]
    rw [b_ofNat_add_one (by omega)]
  · exact hloopFrame
  · simp only [stage80RestOut, cells]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h69

/-! ### The four body cases -/

private theorem stageLoop_body (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64)
    (prevS : Bool) (mem : Mem) (env : Env) (next : Nat)
    (hinv : StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i + 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks)
    (mem0 : Mem)
    (hlframe : UnchangedOutside mem0 mem
      (loopWriteRegions ar carry xcarry entw xcount masks))
    (h69 : lookupName env "%69" = some (.ptr ar.window)) :
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun pc => pc = "80")
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
        { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
      StageLoopInv bs ar carry xcarry entw xcount masks (i + 1) k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      UnchangedOutside mem0 mem' (loopWriteRegions ar carry xcarry entw xcount masks) ∧
      lookupName env' "%69" = some (.ptr ar.window) := by
  obtain ⟨hhead, h115, h111, h104, h88⟩ := hinv
  have hphis := stage80_phis_80 (stageCalls base ar.win) env
    { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
    i k quote prevS rfl h115 h111 h104 h88
  have h81 := b_phiCell81 env i k quote prevS
  have h82 := b_phiCell82 env i k quote prevS
  have h83 := b_phiCell83 env i k quote prevS
  have h84 := b_phiCell84 env i k quote prevS
  have hheadP := b_head_phi bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env
    hhead
  obtain ⟨q, d, im, w, bsw, ctl, k', nxp', m1, m3, m4, env', hk', hnxp', hrest, hhead',
    h115', h111', h88', h104', h116', hframe', h69'⟩ :=
    stageLoop_step_post bs ar carry xcarry entw xcount masks i k nxp quote prevS mem
      (cells (stage80PhiCells i k quote prevS) env) next "80" (some "80")
      hheadP (by omega) hn hsep h81 h82 h83 h84 mem0 hlframe h69
  have hden : denoteCode (stageCalls base ar.win) stageBlock80.instrs
      { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
      some { env := env', mem := m4, next := next, pc := "80", pre := some "80" } := by
    have hphis' : denoteCode (stageCalls base ar.win) stage80Phis
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
        some (stateAt (cells (stage80PhiCells i k quote prevS) env)
          { env := env, mem := mem, next := next, pc := "80", pre := some "80" }) := hphis
    rw [stage80_split]
    rw [JsonB8Steps.denoteCode_append_apply hphis'] <;> (first | rfl | decide | skip)
    exact hrest
  have hbit : evalOperand (stateAt env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "80" })
      (.reg "%116") = some (.int 1 0) := by
    rw [BlockEval.evalOperand_reg_of env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "80" }
      "%116" (.int 1 (evalICmp .eq (BitVec.ofNat 64 (i + 1))
        (BitVec.ofNat 64 (blocksOf bs.length)))) h116']
    rw [b_icmp_eq_zero bs (by omega) hn]
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction
      { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
      .jump { env := env', mem := m4, next := next, pc := "80", pre := some "80" } := by
    refine step_of_blocks (b := stageBlock80) findBlock_stage80 hden ?_
    rw [show stageBlock80.term = .condbr (.reg "%116") "120" "80" from by decide]
    exact PipelineBodyFacts.execTerm_condbr_zero hbit
  exact ⟨k', nxp', kQuotePrefix bs (i + 1), stage1PrevS bs (i + 1), m4, env',
    Path.single (ok := fun pc => pc = "80") rfl hstep,
    ⟨hhead', h115', h111', h104', h88'⟩, rfl, hframe', h69'⟩

private theorem stageLoop_last (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64)
    (prevS : Bool) (mem : Mem) (env : Env) (next : Nat)
    (hinv : StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i = blocksOf bs.length - 1) (hpos : 0 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks)
    (mem0 : Mem)
    (hlframe : UnchangedOutside mem0 mem
      (loopWriteRegions ar carry xcarry entw xcount masks))
    (h69 : lookupName env "%69" = some (.ptr ar.window)) :
    ∃ (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun pc => pc = "80")
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
        { env := env', mem := mem', next := next, pc := "120", pre := some "80" }),
      p.length = 1 ∧
      readLanes32 mem' ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
      readLanes32 mem' ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName env' "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      UnchangedOutside mem0 mem' (loopWriteRegions ar carry xcarry entw xcount masks) ∧
      lookupName env' "%69" = some (.ptr ar.window) := by
  obtain ⟨hhead, h115, h111, h104, h88⟩ := hinv
  have hiLt : i < blocksOf bs.length := by omega
  have hsucc : i + 1 = blocksOf bs.length := by omega
  have hphis := stage80_phis_80 (stageCalls base ar.win) env
    { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
    i k quote prevS rfl h115 h111 h104 h88
  have h81 := b_phiCell81 env i k quote prevS
  have h82 := b_phiCell82 env i k quote prevS
  have h83 := b_phiCell83 env i k quote prevS
  have h84 := b_phiCell84 env i k quote prevS
  have hheadP := b_head_phi bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env
    hhead
  obtain ⟨q, d, im, w, bsw, ctl, k', nxp', m1, m3, m4, env', hk', hnxp', hrest, hhead',
    h115', h111', h88', h104', h116', hframe', h69'⟩ :=
    stageLoop_step_post bs ar carry xcarry entw xcount masks i k nxp quote prevS mem
      (cells (stage80PhiCells i k quote prevS) env) next "80" (some "80")
      hheadP hiLt hn hsep h81 h82 h83 h84 mem0 hlframe h69
  have hden : denoteCode (stageCalls base ar.win) stageBlock80.instrs
      { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
      some { env := env', mem := m4, next := next, pc := "80", pre := some "80" } := by
    have hphis' : denoteCode (stageCalls base ar.win) stage80Phis
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
        some (stateAt (cells (stage80PhiCells i k quote prevS) env)
          { env := env, mem := mem, next := next, pc := "80", pre := some "80" }) := hphis
    rw [stage80_split]
    rw [JsonB8Steps.denoteCode_append_apply hphis'] <;> (first | rfl | decide | skip)
    exact hrest
  have hbit : evalOperand (stateAt env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "80" })
      (.reg "%116") = some (.int 1 1) := by
    rw [BlockEval.evalOperand_reg_of env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "80" }
      "%116" (.int 1 (evalICmp .eq (BitVec.ofNat 64 (i + 1))
        (BitVec.ofNat 64 (blocksOf bs.length)))) h116']
    rw [b_icmp_eq_one bs hsucc]
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction
      { env := env, mem := mem, next := next, pc := "80", pre := some "80" } =
      .jump { env := env', mem := m4, next := next, pc := "120", pre := some "80" } := by
    refine step_of_blocks (b := stageBlock80) findBlock_stage80 hden ?_
    rw [show stageBlock80.term = .condbr (.reg "%116") "120" "80" from by decide]
    exact PipelineBodyFacts.execTerm_condbr_one hbit
  obtain ⟨hle', hwin', hep', hxp', hcnt', hhas', hcarry', hpair', hquote', hprev',
    h79', h70', h60', h64', h9', h13', h14', h15', h74', h75', h76', h77', h78', h16',
    h1'⟩ := hhead'
  have hkl : k' = (kEntryPrefix bs (i + 1)).length :=
    (readLanes32_length m4 ar.ep k' (kEntryPrefix bs (i + 1)) hep').symm
  have hxl : nxp' = (kEscapePrefix bs (i + 1)).length :=
    (readLanes32_length m4 ar.xp nxp' (kEscapePrefix bs (i + 1)) hxp').symm
  rw [hsucc, kEntryPrefix_blocks] at hep' hkl
  rw [hsucc, kEscapePrefix_blocks] at hxp' hxl
  have hepPos : readLanes32 m4 ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) := by
    rw [← hkl]
    exact hep'
  have hxpPos : readLanes32 m4 ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) := by
    rw [← hxl]
    exact hxp'
  have hcntPos : readBytes m4 xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) := by
    rw [← hxl]
    exact hcnt'
  have h88Pos : lookupName env' "%88" =
      some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) := by
    rw [← hsucc]
    exact h88'
  have h111Pos : lookupName env' "%111" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) := by
    rw [← hkl]
    exact h111'
  exact ⟨m4, env', Path.single (ok := fun pc => pc = "80") rfl hstep, rfl, hepPos, hxpPos,
    hcntPos, h88Pos, h111Pos, hframe', h69'⟩

private theorem stageLoop_first_inv (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (mem : Mem) (env : Env) (next : Nat)
    (hone : 1 < blocksOf bs.length)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks 0 0 0 0 false mem env)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks)
    (mem0 : Mem)
    (hlframe : UnchangedOutside mem0 mem
      (loopWriteRegions ar carry xcarry entw xcount masks))
    (h69 : lookupName env "%69" = some (.ptr ar.window)) :
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun pc => pc = "80")
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
        { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
      StageLoopInv bs ar carry xcarry entw xcount masks 1 k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      UnchangedOutside mem0 mem' (loopWriteRegions ar carry xcarry entw xcount masks) ∧
      lookupName env' "%69" = some (.ptr ar.window) := by
  have hphis := stage80_phis_73 (stageCalls base ar.win) env
    { env := env, mem := mem, next := next, pc := "80", pre := some "73" } rfl
  have h81 := b_phiCell81 env 0 0 (litv 64 0) false
  have h82 := b_phiCell82 env 0 0 (litv 64 0) false
  have h83 := b_phiCell83 env 0 0 (litv 64 0) false
  have h84 := b_phiCell84 env 0 0 (litv 64 0) false
  have hheadP := b_head_phi bs ar carry xcarry entw xcount masks 0 0 0 (litv 64 0) false
    mem env hhead
  obtain ⟨q, d, im, w, bsw, ctl, k', nxp', m1, m3, m4, env', hk', hnxp', hrest, hhead',
    h115', h111', h88', h104', h116', hframe', h69'⟩ :=
    stageLoop_step_post bs ar carry xcarry entw xcount masks 0 0 0 (litv 64 0) false mem
      (cells (stage80PhiCells 0 0 (litv 64 0) false) env) next "80" (some "73")
      hheadP (by omega) hn hsep h81 h82 h83 h84 mem0 hlframe h69
  have hden : denoteCode (stageCalls base ar.win) stageBlock80.instrs
      { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
      some { env := env', mem := m4, next := next, pc := "80", pre := some "73" } := by
    have hphis' : denoteCode (stageCalls base ar.win) stage80Phis
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
        some (stateAt (cells (stage80PhiCells 0 0 (litv 64 0) false) env)
          { env := env, mem := mem, next := next, pc := "80", pre := some "73" }) := hphis
    rw [stage80_split]
    rw [JsonB8Steps.denoteCode_append_apply hphis'] <;> (first | rfl | decide | skip)
    exact hrest
  have hbit : evalOperand (stateAt env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "73" })
      (.reg "%116") = some (.int 1 0) := by
    rw [BlockEval.evalOperand_reg_of env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "73" }
      "%116" (.int 1 (evalICmp .eq (BitVec.ofNat 64 (0 + 1))
        (BitVec.ofNat 64 (blocksOf bs.length)))) h116']
    rw [b_icmp_eq_zero bs (by omega) hn]
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction
      { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
      .jump { env := env', mem := m4, next := next, pc := "80", pre := some "80" } := by
    refine step_of_blocks (b := stageBlock80) findBlock_stage80 hden ?_
    rw [show stageBlock80.term = .condbr (.reg "%116") "120" "80" from by decide]
    exact PipelineBodyFacts.execTerm_condbr_zero hbit
  exact ⟨k', nxp', kQuotePrefix bs 1, stage1PrevS bs 1, m4, env',
    Path.single (ok := fun pc => pc = "80") rfl hstep,
    ⟨hhead', h115', h111', h104', h88'⟩, rfl, hframe', h69'⟩

private theorem stageLoop_first_exit (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (mem : Mem) (env : Env) (next : Nat)
    (hone : blocksOf bs.length = 1)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks 0 0 0 0 false mem env)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks)
    (mem0 : Mem)
    (hlframe : UnchangedOutside mem0 mem
      (loopWriteRegions ar carry xcarry entw xcount masks))
    (h69 : lookupName env "%69" = some (.ptr ar.window)) :
    ∃ (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun pc => pc = "80")
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
        { env := env', mem := mem', next := next, pc := "120", pre := some "80" }),
      p.length = 1 ∧
      readLanes32 mem' ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
      readLanes32 mem' ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName env' "%111" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      UnchangedOutside mem0 mem' (loopWriteRegions ar carry xcarry entw xcount masks) ∧
      lookupName env' "%69" = some (.ptr ar.window) := by
  have hphis := stage80_phis_73 (stageCalls base ar.win) env
    { env := env, mem := mem, next := next, pc := "80", pre := some "73" } rfl
  have h81 := b_phiCell81 env 0 0 (litv 64 0) false
  have h82 := b_phiCell82 env 0 0 (litv 64 0) false
  have h83 := b_phiCell83 env 0 0 (litv 64 0) false
  have h84 := b_phiCell84 env 0 0 (litv 64 0) false
  have hheadP := b_head_phi bs ar carry xcarry entw xcount masks 0 0 0 (litv 64 0) false
    mem env hhead
  obtain ⟨q, d, im, w, bsw, ctl, k', nxp', m1, m3, m4, env', hk', hnxp', hrest, hhead',
    h115', h111', h88', h104', h116', hframe', h69'⟩ :=
    stageLoop_step_post bs ar carry xcarry entw xcount masks 0 0 0 (litv 64 0) false mem
      (cells (stage80PhiCells 0 0 (litv 64 0) false) env) next "80" (some "73")
      hheadP (by omega) hn hsep h81 h82 h83 h84 mem0 hlframe h69
  have hden : denoteCode (stageCalls base ar.win) stageBlock80.instrs
      { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
      some { env := env', mem := m4, next := next, pc := "80", pre := some "73" } := by
    have hphis' : denoteCode (stageCalls base ar.win) stage80Phis
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
        some (stateAt (cells (stage80PhiCells 0 0 (litv 64 0) false) env)
          { env := env, mem := mem, next := next, pc := "80", pre := some "73" }) := hphis
    rw [stage80_split]
    rw [JsonB8Steps.denoteCode_append_apply hphis'] <;> (first | rfl | decide | skip)
    exact hrest
  have hsucc : 0 + 1 = blocksOf bs.length := by omega
  have hbit : evalOperand (stateAt env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "73" })
      (.reg "%116") = some (.int 1 1) := by
    rw [BlockEval.evalOperand_reg_of env'
      { env := env', mem := m4, next := next, pc := "80", pre := some "73" }
      "%116" (.int 1 (evalICmp .eq (BitVec.ofNat 64 (0 + 1))
        (BitVec.ofNat 64 (blocksOf bs.length)))) h116']
    rw [b_icmp_eq_one bs hsucc]
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction
      { env := env, mem := mem, next := next, pc := "80", pre := some "73" } =
      .jump { env := env', mem := m4, next := next, pc := "120", pre := some "80" } := by
    refine step_of_blocks (b := stageBlock80) findBlock_stage80 hden ?_
    rw [show stageBlock80.term = .condbr (.reg "%116") "120" "80" from by decide]
    exact PipelineBodyFacts.execTerm_condbr_one hbit
  obtain ⟨hle', hwin', hep', hxp', hcnt', hhas', hcarry', hpair', hquote', hprev',
    h79', h70', h60', h64', h9', h13', h14', h15', h74', h75', h76', h77', h78', h16',
    h1'⟩ := hhead'
  have hkl : k' = (kEntryPrefix bs (0 + 1)).length :=
    (readLanes32_length m4 ar.ep k' (kEntryPrefix bs (0 + 1)) hep').symm
  have hxl : nxp' = (kEscapePrefix bs (0 + 1)).length :=
    (readLanes32_length m4 ar.xp nxp' (kEscapePrefix bs (0 + 1)) hxp').symm
  rw [hsucc, kEntryPrefix_blocks] at hep' hkl
  rw [hsucc, kEscapePrefix_blocks] at hxp' hxl
  have hepPos : readLanes32 m4 ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) := by
    rw [← hkl]
    exact hep'
  have hxpPos : readLanes32 m4 ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) := by
    rw [← hxl]
    exact hxp'
  have hcntPos : readBytes m4 xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) := by
    rw [← hxl]
    exact hcnt'
  have h88Pos : lookupName env' "%88" =
      some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) := by
    rw [← hsucc]
    exact h88'
  have h111Pos : lookupName env' "%111" =
      some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) := by
    rw [← hkl]
    exact h111'
  exact ⟨m4, env', Path.single (ok := fun pc => pc = "80") rfl hstep, rfl, hepPos, hxpPos,
    hcntPos, h88Pos, h111Pos, hframe', h69'⟩
/-! ### The middle iteration and the conditional assembly -/

private theorem b_one_add_sub_two {b : Nat} (hb : 2 ≤ b) :
    1 + ((b - 2) + 1) = b := by omega

private theorem stageLoop_iterate (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) :
    ∀ (i r k nxp : Nat) (quote : BitVec 64) (prevS : Bool) (mem : Mem) (env : Env)
      (next : Nat) (mem0 : Mem),
      UnchangedOutside mem0 mem (loopWriteRegions ar carry xcarry entw xcount masks) →
      lookupName env "%69" = some (.ptr ar.window) →
      i + r + 1 ≤ blocksOf bs.length →
      StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env →
      bs.length ≤ 2 ^ 30 - 1 →
      StageLoopSeparated bs ar carry xcarry entw xcount masks →
      ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
        (p : Path (stageCalls base ar.win) tapeStagingFunction (fun pc => pc = "80")
          { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
          { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
        StageLoopInv bs ar carry xcarry entw xcount masks (i + r) k' nxp' quote' prevS'
          mem' env' ∧
        p.length = r ∧
        UnchangedOutside mem0 mem' (loopWriteRegions ar carry xcarry entw xcount masks) ∧
        lookupName env' "%69" = some (.ptr ar.window)
  | i, 0, k, nxp, quote, prevS, mem, env, next, mem0, hl, h69, hr, hinv, hn, hsep =>
      ⟨k, nxp, quote, prevS, mem, env,
        Path.nil { env := env, mem := mem, next := next, pc := "80", pre := some "80" },
        hinv, rfl, hl, h69⟩
  | i, r + 1, k, nxp, quote, prevS, mem, env, next, mem0, hl, h69, hr, hinv, hn, hsep => by
      obtain ⟨k1, nxp1, q1, p1, m1, e1, path1, hinv1, hlen1, hf1, h69_1⟩ :=
        stageLoop_body bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env next
          hinv (by omega) hn hsep mem0 hl h69
      obtain ⟨k2, nxp2, q2, p2, m2, e2, path2, hinv2, hlen2, hf2, h69_2⟩ :=
        stageLoop_iterate bs ar carry xcarry entw xcount masks (i + 1) r k1 nxp1 q1 p1 m1 e1
          next mem0 hf1 h69_1 (by omega) hinv1 hn hsep
      have heq : (i + 1) + r = i + (r + 1) := by omega
      rw [heq] at hinv2
      exact ⟨k2, nxp2, q2, p2, m2, e2, Path.append path1 path2, hinv2,
        by simp only [Path.length_append, hlen1, hlen2]; omega, hf2, h69_2⟩

/-- The gate-head and loop-head cells the loop's block-`80` steps leave alone. -/
private def exitHeadCells : List String :=
  ["%0", "%70", "%1", "%60", "%64", "%67", "%47", "%11", "%17", "%12",
   "%10", "%13", "%14", "%15", "%9"]

/-- Every cell of `exitHeadCells` survives a block-`80` step. -/
private theorem exitHeadCells_preserved :
    ∀ n ∈ exitHeadCells, PreservedAlong tapeStagingFunction n (fun pc => pc = "80") := by
  unfold PreservedAlong
  decide

/-- A path's filter weakens monotonically. -/
private def stagePath_mono {calls : Calls} {f : Function} {ok ok' : String → Prop}
    (h : ∀ pc, ok pc → ok' pc) {s e : State} (p : Path calls f ok s e) :
    Path calls f ok' s e :=
  match p with
  | .nil _ => .nil s
  | .step hk hs rest => .step (h _ hk) hs (stagePath_mono h rest)

/-- Weakening a path's filter keeps its count. -/
private theorem stagePath_mono_length {calls : Calls} {f : Function} {ok ok' : String → Prop}
    (h : ∀ pc, ok pc → ok' pc) {s e : State} (p : Path calls f ok s e) :
    (stagePath_mono h p).length = p.length := by
  induction p with
  | nil _ => rfl
  | step hk hs rest ih =>
      rw [show stagePath_mono h (Path.step hk hs rest) =
        Path.step (h _ hk) hs (stagePath_mono h rest) from rfl]
      simp only [Path.length, ih]

private theorem stageLoop_run_of_gate (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64)
    (hsep : StageLoopSeparated bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks)
    (memg : Mem) (envg : Env)
    (hgate : StageGateHead bs fr memg envg ∧
      lookupName envg "%69" = some (.ptr fr.arena.window) ∧
      ∃ (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
          (EntryState tapeStagingFunction fr.args mem fr.alloc)
          { env := envg, mem := memg, next := fr.alloc + 296, pc := "80",
            pre := some "73" }),
        p.length ≤ stageGateBudget) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧ st.pre = some "80" ∧
      StageStaged bs fr st.mem ∧
      lookupName st.env "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName st.env "%111" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st.env "%69" = some (.ptr fr.arena.window) ∧
      (∀ n ∈ exitHeadCells, lookupName st.env n = lookupName envg n) ∧
      UnchangedOutside memg st.mem (stageLoopWrites bs fr) := by
  obtain ⟨hhead, h69g, restG⟩ := hgate
  obtain ⟨pG, hlenG⟩ := restG
  have hbpos : 0 < blocksOf bs.length := by
    unfold blocksOf
    exact Nat.div_pos (by omega) (by decide)
  by_cases h1 : 1 < blocksOf bs.length
  · obtain ⟨k1, nxp1, q1, p1, m1, e1, path1, hinv1, hlen1, hf1, h69_1⟩ :=
      stageLoop_first_inv bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
        memg envg (fr.alloc + 296) h1 hhead.1 hn hsep memg
        (UnchangedOutside.refl' memg (loopWriteRegions fr.arena fr.carry fr.xcarry
          fr.entw fr.xcount fr.masks)) h69g
    obtain ⟨k2, nxp2, q2, p2, m2, e2, path2, hinv2, hlen2, hf2, h69_2⟩ :=
      stageLoop_iterate bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
        1 (blocksOf bs.length - 2) k1 nxp1 q1 p1 m1 e1 (fr.alloc + 296) memg hf1 h69_1
        (by omega) hinv1 hn hsep
    obtain ⟨m3, e3, path3, hlen3, hep, hxp, hcnt, hq, h111, hf3, h69_3⟩ :=
      stageLoop_last bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
        (1 + (blocksOf bs.length - 2)) k2 nxp2 q2 p2 m2 e2 (fr.alloc + 296)
        hinv2 (by omega) hbpos hn hsep memg hf2 h69_2
    have hloopPath : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction
        (fun pc => pc = "80")
        { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }
        { env := e3, mem := m3, next := fr.alloc + 296, pc := "120", pre := some "80" } :=
      Path.append path1 (Path.append path2 path3)
    refine ⟨{ env := e3, mem := m3, next := fr.alloc + 296, pc := "120", pre := some "80" },
      Path.append pG (stagePath_mono (fun _ _ => trivial)
        (Path.append path1 (Path.append path2 path3))),
      ?_, rfl, rfl, ?_, hq, h111, h69_3, ?_, hf3⟩
    · simp only [Path.length_append, stagePath_mono_length, hlen1, hlen2, hlen3]
      have h8 : stageGateBudget = 8 := rfl
      have hpg : pG.length ≤ 8 := by rw [h8] at hlenG; exact hlenG
      have hX : 1 + ((blocksOf bs.length - 2) + 1) = blocksOf bs.length :=
        b_one_add_sub_two (Nat.succ_le_of_lt h1)
      rw [h8, hX]
      exact Nat.le_trans (Nat.add_le_add_right hpg (blocksOf bs.length))
        (Nat.le_add_right (8 + blocksOf bs.length) 2)
    · exact ⟨hep, hxp, hcnt⟩
    · intro n hn
      exact Path.lookupName (exitHeadCells_preserved n hn) hloopPath
  · have hone : blocksOf bs.length = 1 := by omega
    obtain ⟨m1, e1, path1, hlen1, hep, hxp, hcnt, hq, h111, hf1, h69_1⟩ :=
      stageLoop_first_exit bs fr.arena fr.carry fr.xcarry fr.entw fr.xcount fr.masks
        memg envg (fr.alloc + 296) hone hhead.1 hn hsep memg
        (UnchangedOutside.refl' memg (loopWriteRegions fr.arena fr.carry fr.xcarry
          fr.entw fr.xcount fr.masks)) h69g
    have hloopPath : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction
        (fun pc => pc = "80")
        { env := envg, mem := memg, next := fr.alloc + 296, pc := "80", pre := some "73" }
        { env := e1, mem := m1, next := fr.alloc + 296, pc := "120", pre := some "80" } :=
      path1
    refine ⟨{ env := e1, mem := m1, next := fr.alloc + 296, pc := "120", pre := some "80" },
      Path.append pG (stagePath_mono (fun _ _ => trivial) path1),
      ?_, rfl, rfl, ?_, hq, h111, h69_1, ?_, hf1⟩
    · simp only [Path.length_append, stagePath_mono_length, hlen1]
      have h8 : stageGateBudget = 8 := rfl
      have hpg : pG.length ≤ 8 := by rw [h8] at hlenG; exact hlenG
      rw [h8, hone]
      exact Nat.le_trans (Nat.add_le_add_right hpg 1) (Nat.le_add_right (8 + 1) 2)
    · exact ⟨hep, hxp, hcnt⟩
    · intro n hn
      exact Path.lookupName (exitHeadCells_preserved n hn) hloopPath


end

section
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

/-! ### Alignment arithmetic -/

/-- Sixteen-byte alignment never exceeds its argument. -/
private theorem s_align16_le (a : Nat) : align16 a ≤ a := by
  unfold align16
  simpa [Nat.mul_comm] using Nat.div_mul_le_self a 16

/-- Sixteen-byte alignment is less than sixteen below its argument. -/
private theorem s_align16_gt (a : Nat) : a < align16 a + 16 := by
  unfold align16
  have hq := Nat.div_add_mod a 16
  have hr := Nat.mod_lt a (by decide : 0 < 16)
  omega

/-- Alignment absorbs a multiple of sixteen added to its argument. -/
private theorem s_align16_add (a m : Nat) : align16 (a + 16 * m) = align16 a + 16 * m := by
  unfold align16
  rw [show a + 16 * m = 16 * m + a by omega]
  rw [Nat.mul_add_div (by decide : 0 < 16) m a]
  omega

/-- The entry-slot count, fourfold, is a multiple of sixteen: the byte extent
between `ep` and `xp`. -/
private theorem s_four_epWords {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) :
    4 * epWordsOf bs = 16 * (16 * blocksOf bs.length + 2) := by
  have h : epWordsOf bs = 64 * blocksOf bs.length + 8 := rfl
  rw [h]
  omega

/-- The escape base is exactly the entry base plus the entry stream's bytes. -/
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

/-- The entry base lies in the first sixteen bytes at or above `base`. -/
private theorem s_ep_bounds {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.ep ∧ ar.ep ≤ base + 15 := by
  have h1 : align16 (base + 15) ≤ base + 15 := s_align16_le _
  have h2 : base + 15 < align16 (base + 15) + 16 := s_align16_gt _
  rw [ar.hEp]
  omega

/-- The window ends inside the arena the gate allocated: the emit's fixed `+ 32`
slack covers the alignment's `+ 15` and the padding's `+ 63`, since the block
grid satisfies `64 * blocksOf bs.length < bs.length + 64`. -/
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

/-- The entry stream ends before the window cursor. -/
private theorem s_ep_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.ep + 4 * ar.epWords ≤ base + arenaBytes bs := by
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := s_win_end ar
  omega

/-- The escape stream starts at or above the arena's base. -/
private theorem s_xp_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.xp := by
  have h0 := (s_ep_bounds ar).1
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  omega

/-- The escape stream ends before the window cursor. -/
private theorem s_xp_hi {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    ar.xp + 4 * ar.xpWords ≤ base + arenaBytes bs := by
  show ar.xp + 4 * xpWordsOf bs ≤ base + arenaBytes bs
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  have h5 := s_win_end ar
  omega

/-- The window cursor starts at or above the arena's base. -/
private theorem s_win_lo {bs : List UInt8} {base : Nat} (ar : StageArena bs base) :
    base ≤ ar.win := by
  have h0 := (s_ep_bounds ar).1
  have h1 := s_xp_eq ar
  have h2 := ar.hScratch
  have h3 := ar.hWindow
  have h4 := ar.hWin
  omega

/-! ### Slot separation -/

/-- A frame slot inside `[fr.alloc, fr.alloc + 296)` is apart from any arena
piece inside `[fr.base, fr.base + arenaBytes bs)`. -/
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

/-- The same separation in the arena-first orientation the invariant states. -/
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

/-- **The loop's write separation from `StagePre`.**  Every pair among the
window, the entry and escape streams, the mask record and the four frame slots
the loop writes is disjoint at the extents `StageLoopSeparated` names. -/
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


end

section
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.PipelineBodyFacts

/-- Every region the loop writes ends at or below the window, and the gate's
window lies inside the arena: the loop's frame leaves the `win - 3` window
readable. -/
private theorem loopWrites_apart_window {l : Limits} (bs : List UInt8)
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem) :
    ∀ r ∈ stageLoopWrites bs fr,
      RegionsApart r.1 r.2 (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAbase, -⟩ := hpre
  have hxpEq := s_xp_eq fr.arena
  have hsc := fr.arena.hScratch
  have hwi := fr.arena.hWindow
  have hwn := fr.arena.hWin
  have hwinEnd := s_win_end fr.arena
  have hep0 : fr.base ≤ fr.arena.ep := (s_ep_bounds fr.arena).1
  have hepW : fr.arena.epWords = epWordsOf bs := rfl
  have hxpW : fr.arena.xpWords = xpWordsOf bs := rfl
  have hcarry : fr.carry = fr.alloc + 120 := rfl
  have hxcarry : fr.xcarry = fr.alloc + 192 := rfl
  have hentw : fr.entw = fr.alloc + 208 := rfl
  have hxcount : fr.xcount = fr.alloc := rfl
  have hmasks : fr.masks = fr.alloc + 144 := rfl
  have ha0 : fr.base ≤ fr.arena.win - 3 := by omega
  have ha1 : fr.arena.win - 3 + (3 + 64 * blocksOf bs.length) ≤ fr.base + arenaBytes bs := by
    omega
  intro r hr
  simp only [stageLoopWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact s_frame_apart_arena fr (s := fr.entw) (m := 8) (by omega) (by omega) ha0 ha1 hAbase
  · exact s_frame_apart_arena fr (s := fr.xcarry) (m := 16) (by omega) (by omega) ha0 ha1 hAbase
  · exact s_frame_apart_arena fr (s := fr.xcount) (m := 8) (by omega) (by omega) ha0 ha1 hAbase
  · exact s_frame_apart_arena fr (s := fr.carry) (m := 24) (by omega) (by omega) ha0 ha1 hAbase
  · exact s_frame_apart_arena fr (s := fr.masks) (m := 48) (by omega) (by omega) ha0 ha1 hAbase

/-- **The loop's write regions, apart from the gate's window.**  The gate's
`win - 3` window is disjoint from every region the block loop writes. -/
theorem stageLoopWrites_apart_window {l : Limits} (bs : List UInt8)
    (fr : StageFrame l bs) (mem : Mem) (hpre : StagePre fr mem) :
    RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.arena.ep
        (4 * fr.arena.epWords) ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.arena.xp
        (4 * fr.arena.xpWords) ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.entw 8 ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.xcarry 16 ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.xcount 8 ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.carry 24 ∧
      RegionsApart (fr.arena.win - 3) (3 + 64 * blocksOf bs.length) fr.masks 48 := by
  have h := loopWrites_apart_window bs fr mem hpre
  exact ⟨apart_symm (h (fr.arena.ep, 4 * fr.arena.epWords) (by simp [stageLoopWrites])),
    apart_symm (h (fr.arena.xp, 4 * fr.arena.xpWords) (by simp [stageLoopWrites])),
    apart_symm (h (fr.entw, 8) (by simp [stageLoopWrites])),
    apart_symm (h (fr.xcarry, 16) (by simp [stageLoopWrites])),
    apart_symm (h (fr.xcount, 8) (by simp [stageLoopWrites])),
    apart_symm (h (fr.carry, 24) (by simp [stageLoopWrites])),
    apart_symm (h (fr.masks, 48) (by simp [stageLoopWrites]))⟩

/-- **The loop's window row.**  The accepted gate-and-loop run reaches
`pc = "120"` with the gate's three prefix bytes and padded document still
readable at `win - 3`, and the window base `%69` still bound. -/
theorem stageLoop_run_window (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      readBytes st.mem (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
        = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length
            (blocksOf bs.length)) ∧
      lookupName st.env "%69" = some (.ptr fr.arena.window) := by
  obtain ⟨memg, envg, hgh, h69g, hwin3g, -, pG, hlenG⟩ :=
    stageGate_run_head_frame (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  obtain ⟨st, p, hlen, hpc, -, -, -, -, h69, -, hfr⟩ :=
    stageLoop_run_of_gate l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
      (stageLoop_separated_of_pre (base := fr.base) bs fr mem hpre hbase0 hbase)
      memg envg ⟨hgh, h69g, pG, hlenG⟩
  refine ⟨st, p, hlen, hpc, ?_, h69⟩
  rw [readBytes_of_apart hfr (loopWrites_apart_window bs fr mem hpre)]
  exact hwin3g

/-- The five policy arguments `%2`-`%6`, read from the ABI entry state. -/
private def exitParamCells : List String := ["%2", "%3", "%4", "%5", "%6"]

/-- The entry state's five policy arguments. -/
private theorem exitEntryParams {l : Limits} {bs : List UInt8}
    (fr : StageFrame l bs) (mem : Mem) :
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%2"
        = some (.int 64 (BitVec.ofNat 64 l.maxInput)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%3"
        = some (.int 64 (BitVec.ofNat 64 l.maxDepth)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%4"
        = some (.int 64 (BitVec.ofNat 64 l.maxTokens)) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%5"
        = some (.ptr fr.recv) ∧
    lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env "%6"
        = some (.int 64 (BitVec.ofNat 64 fr.cap)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [EntryState, tapeStagingFunction, StageFrame.args, List.zip, List.map, lookupName]

/-- **The loop's exit as one state.**  The accepted gate-and-loop run reaches
`pc = "120"`, `pre = some "80"` with the staged streams, the quote accumulator
`%88`, the entry count `%111`, the window interface `StageLoopWindow`, the ten
argument cells the walk is called with, the writer `%10`, the three loop slots
`%13`-`%15`, the escape count `%9`, the five policy arguments `%2`-`%6`, and the
gate-and-loop memory frame.  The head cells are the gate head's own, carried
along the loop's block-`80` steps; the policy arguments are the ABI parameters,
carried from the entry state along the whole run; the frame is the gate's and
the loop's write sets appended. -/
theorem stageLoop_run_exit (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧ st.pre = some "80" ∧
      StageStaged bs fr st.mem ∧
      lookupName st.env "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName st.env "%111" =
        some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st.env "%69" = some (.ptr fr.arena.window) ∧
      StageLoopWindow l bs fr st ∧
      lookupName st.env "%0" = some (.ptr fr.data) ∧
      lookupName st.env "%70" = some (.ptr fr.arena.win) ∧
      lookupName st.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName st.env "%60" = some (.ptr fr.arena.ep) ∧
      lookupName st.env "%64" = some (.ptr fr.arena.xp) ∧
      lookupName st.env "%67" = some (.ptr fr.arena.scratch) ∧
      lookupName st.env "%47" = some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) ∧
      lookupName st.env "%11" = some (.ptr (fr.alloc + 80)) ∧
      lookupName st.env "%17" = some (.ptr (fr.alloc + 216)) ∧
      lookupName st.env "%12" = some (.ptr (fr.alloc + 104)) ∧
      lookupName st.env "%10" = some (.ptr fr.tw) ∧
      lookupName st.env "%13" = some (.ptr fr.carry) ∧
      lookupName st.env "%14" = some (.ptr fr.masks) ∧
      lookupName st.env "%15" = some (.ptr fr.xcarry) ∧
      lookupName st.env "%2" = some (.int 64 (BitVec.ofNat 64 l.maxInput)) ∧
      lookupName st.env "%3" = some (.int 64 (BitVec.ofNat 64 l.maxDepth)) ∧
      lookupName st.env "%4" = some (.int 64 (BitVec.ofNat 64 l.maxTokens)) ∧
      lookupName st.env "%5" = some (.ptr fr.recv) ∧
      lookupName st.env "%6" = some (.int 64 (BitVec.ofNat 64 fr.cap)) ∧
      lookupName st.env "%9" = some (.ptr fr.xcount) ∧
      UnchangedOutside mem st.mem (stageGateMemWrites bs fr ++ stageLoopWrites bs fr) := by
  obtain ⟨memg, envg, hhead, h69g, hwin3g, hframeG, pG, hlenG⟩ :=
    stageGate_run_head_frame (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  obtain ⟨st, p, hlen, hpc, hpre120, hstaged, h88, h111, h69, hcellsEq, hfr⟩ :=
    stageLoop_run_of_gate l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
      (stageLoop_separated_of_pre (base := fr.base) bs fr mem hpre hbase0 hbase)
      memg envg ⟨hhead, h69g, pG, hlenG⟩
  have hwin3 : readBytes st.mem (fr.arena.win - 3) (3 + 64 * blocksOf bs.length)
      = some (LeanLLVM.Refinement.JsonUtf8IR.utf8Window bs bs.length
          (blocksOf bs.length)) := by
    rw [readBytes_of_apart hfr (loopWrites_apart_window bs fr mem hpre)]
    exact hwin3g
  have hwindow : StageLoopWindow l bs fr st :=
    ⟨h69, hwin3, stageLoopWrites_apart_window bs fr mem hpre⟩
  unfold StageGateHead at hhead
  obtain ⟨hheadLoop, hg0, hg47, hg67, hg11, hg17, hg12, hg10⟩ := hhead
  unfold StageLoopHead at hheadLoop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h70, h60, h64, h9, h13, h14, h15,
    -, -, -, -, -, -, h1⟩ := hheadLoop
  obtain ⟨hp2, hp3, hp4, hp5, hp6⟩ := exitEntryParams (l := l) fr mem
  have hpPreserved : ∀ n ∈ exitParamCells,
      PreservedAlong tapeStagingFunction n (fun _ => True) := by
    unfold PreservedAlong
    decide
  have hpcell {n : String} (hn : n ∈ exitParamCells) {v : Value}
      (hv : lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env n
        = some v) : lookupName st.env n = some v :=
    Path.lookupName_eq (hpPreserved n hn) p hv
  exact ⟨st, p, hlen, hpc, hpre120, hstaged, h88, h111, h69, hwindow,
    (hcellsEq "%0" (by decide)).trans hg0,
    (hcellsEq "%70" (by decide)).trans h70,
    (hcellsEq "%1" (by decide)).trans h1,
    (hcellsEq "%60" (by decide)).trans h60,
    (hcellsEq "%64" (by decide)).trans h64,
    (hcellsEq "%67" (by decide)).trans hg67,
    (hcellsEq "%47" (by decide)).trans hg47,
    (hcellsEq "%11" (by decide)).trans hg11,
    (hcellsEq "%17" (by decide)).trans hg17,
    (hcellsEq "%12" (by decide)).trans hg12,
    (hcellsEq "%10" (by decide)).trans hg10,
    (hcellsEq "%13" (by decide)).trans h13,
    (hcellsEq "%14" (by decide)).trans h14,
    (hcellsEq "%15" (by decide)).trans h15,
    hpcell (by decide) hp2,
    hpcell (by decide) hp3,
    hpcell (by decide) hp4,
    hpcell (by decide) hp5,
    hpcell (by decide) hp6,
    (hcellsEq "%9" (by decide)).trans h9,
    unchanged_append hframeG hfr⟩

/-- **The accepted run's frame.**  The gate and the block loop write only the
arena, the loop's streams and slots, and the header. -/
theorem stageLoop_run_frame (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      UnchangedOutside mem st.mem (stageGateMemWrites bs fr ++ stageLoopWrites bs fr) := by
  obtain ⟨memg, envg, hgh, h69g, -, hframeG, pG, hlenG⟩ :=
    stageGate_run_head_frame (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  obtain ⟨st, p, hlen, hpc, -, -, -, -, -, -, hfr⟩ :=
    stageLoop_run_of_gate l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
      (stageLoop_separated_of_pre (base := fr.base) bs fr mem hpre hbase0 hbase)
      memg envg ⟨hgh, h69g, pG, hlenG⟩
  exact ⟨st, p, hlen, hpc, unchanged_append hframeG hfr⟩

/-- The loop's whole run: the gate and the block loop reach the staged state. -/
theorem stageLoop_run (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      StageStaged bs fr st.mem ∧
      lookupName st.env "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length)))
  := by
  obtain ⟨memg, envg, hgh, h69g, -, -, pG, hlenG⟩ :=
    stageGate_run_head_frame (base := fr.base) bs fr mem hpre hn hpos hmax hmaxlt hnotBom
      hbase0 halloc hbase
  obtain ⟨st, p, hlen, hpc, -, hstaged, h88, -, -, -, -⟩ :=
    stageLoop_run_of_gate l bs ar fr mem hpre hn hpos hmax hmaxlt hnotBom hbase0 halloc hbase
      (stageLoop_separated_of_pre (base := fr.base) bs fr mem hpre hbase0 hbase)
      memg envg ⟨hgh, h69g, pG, hlenG⟩
  exact ⟨st, p, hlen, hpc, hstaged, h88⟩

example : stageLoop_runStatement := stageLoop_run

#print axioms stageLoop_run_window -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageLoop_run_exit -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageLoop_run_frame -- expected: [propext, Classical.choice, Quot.sound]

end

section
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonEntrySteps
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The concrete inputs -/

/-- The document: 129 bytes, `blocksOf = 3`. -/
private def w_bs : List UInt8 := List.replicate 129 0x41

/-- A policy limit under which 129 bytes is accepted. -/
private def w_limits : Limits :=
  { maxInput := 2 ^ 30 - 1, maxDepth := 128, maxTokens := 1048576 }

/-- The staging arena at the frame base 1024 for the 129-byte document. -/
private def w_arena : StageArena w_bs 1024 :=
  { ep := 1024, xp := 1824, scratch := 2880, window := 3073, win := 3076,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

/-- The frame: data at 64, out at 4096, allocator at 8192, arena at base 1024. -/
private def w_frame : StageFrame w_limits w_bs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := w_arena }

/-- A zero-filled memory large enough for the arena. -/
private def w_mem0 : Mem := writeBytes [] 0 (List.replicate 20000 0)
private def w_mem1 : Mem := writeBytes w_mem0 64 w_bs
private def w_mem2 : Mem := writeBytes w_mem1 4096 (List.replicate 48 0)
private def w_mem3 : Mem := writeBytes w_mem2 8192 (wordBytes 8 0)
private def w_mem4 : Mem := writeBytes w_mem3 8384 (List.replicate 16 0)
/-- The staged memory: the document, the zeroed `out` header and the three
zeroed carry slots, over a present arena. -/
private def w_mem : Mem := writeBytes w_mem4 8312 (List.replicate 24 0)

private theorem w_len : w_bs.length = 129 := by decide

private theorem w_blocks : blocksOf w_bs.length = 3 := by decide

private theorem w_arenaBytes : arenaBytes w_bs = 2341 := by decide

/-! ### The hypothesis conjuncts -/

private theorem w_hpre : StagePre w_frame w_mem := by
  dsimp only [StagePre, StageFrame.xcount, StageFrame.xcarry, StageFrame.carry,
    w_frame, w_mem, w_mem4, w_mem3, w_mem2, w_mem1, w_mem0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readBytes_writeBytes_frame _ _ 8312 64 w_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 64 w_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 64 w_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 4096 64 w_bs.length (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 4096 48 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8192 8 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 8192 8 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8384 16 (Or.inr (by decide))]
    exact readBytes_writeBytes_same _ _
  · exact readBytes_writeBytes_same _ _
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · rw [w_arenaBytes]
    unfold RegionsApart; decide
  · rw [w_arenaBytes]
    refine hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes
      (hasBytes_writeBytes (hasBytes_writeBytes ?_))))
    exact ⟨_, readBytes_writeBytes_seg [] (List.replicate 20000 0) 0 1024 2341
      (by decide) (by rw [List.length_replicate]; decide)⟩

private theorem w_hn : w_bs.length ≤ 2 ^ 30 - 1 := by decide

private theorem w_hpos : 0 < w_bs.length := by decide

private theorem w_hmax : w_bs.length ≤ w_limits.maxInput := by decide

private theorem w_hmaxlt : w_limits.maxInput < 2 ^ 64 := by decide

private theorem w_hnotBom :
    ¬ (w_bs.length ≥ 3 ∧ w_bs[0]? = some 0xEF ∧ w_bs[1]? = some 0xBB ∧
      w_bs[2]? = some 0xBF) := by
  decide

private theorem w_hbase0 : 0 < w_frame.base := by decide

private theorem w_halloc : w_frame.alloc + 296 < 2 ^ 64 := by decide

private theorem w_hbase : w_frame.base + arenaBytes w_bs < 2 ^ 64 := by decide

/-- Every hypothesis of `stageLoop_run` at the concrete witness, in the
theorem's own argument order. -/
private theorem w_hypotheses :
    StagePre w_frame w_mem ∧
    w_bs.length ≤ 2 ^ 30 - 1 ∧
    0 < w_bs.length ∧
    w_bs.length ≤ w_limits.maxInput ∧
    w_limits.maxInput < 2 ^ 64 ∧
    (¬ (w_bs.length ≥ 3 ∧ w_bs[0]? = some 0xEF ∧ w_bs[1]? = some 0xBB ∧
      w_bs[2]? = some 0xBF)) ∧
    0 < w_frame.base ∧
    w_frame.alloc + 296 < 2 ^ 64 ∧
    w_frame.base + arenaBytes w_bs < 2 ^ 64 :=
  ⟨w_hpre, w_hn, w_hpos, w_hmax, w_hmaxlt, w_hnotBom, w_hbase0, w_halloc, w_hbase⟩


/-! ### The three-byte document (`blocksOf = 1`) -/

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
  · rw [readBytes_writeBytes_frame _ _ 8312 64 w1_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 64 w1_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 64 w1_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 4096 64 w1_bs.length (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 4096 48 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8192 8 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 8192 8 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8384 16 (Or.inr (by decide))]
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
    refine hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes
      (hasBytes_writeBytes (hasBytes_writeBytes ?_))))
    exact ⟨_, readBytes_writeBytes_seg [] (List.replicate 20000 0) 0 1024 1065
      (by decide) (by rw [List.length_replicate]; decide)⟩

private theorem w1_hn : w1_bs.length ≤ 2 ^ 30 - 1 := by decide

private theorem w1_hpos : 0 < w1_bs.length := by decide

private theorem w1_hmax : w1_bs.length ≤ w1_limits.maxInput := by decide

private theorem w1_hmaxlt : w1_limits.maxInput < 2 ^ 64 := by decide

private theorem w1_hnotBom :
    ¬ (w1_bs.length ≥ 3 ∧ w1_bs[0]? = some 0xEF ∧ w1_bs[1]? = some 0xBB ∧
      w1_bs[2]? = some 0xBF) := by
  decide

private theorem w1_hbase0 : 0 < w1_frame.base := by decide

private theorem w1_halloc : w1_frame.alloc + 296 < 2 ^ 64 := by decide

private theorem w1_hbase : w1_frame.base + arenaBytes w1_bs < 2 ^ 64 := by decide

/-- Every hypothesis of `stageLoop_run` at the one-block witness. -/
private theorem w1_hypotheses :
    StagePre w1_frame w1_mem ∧
    w1_bs.length ≤ 2 ^ 30 - 1 ∧
    0 < w1_bs.length ∧
    w1_bs.length ≤ w1_limits.maxInput ∧
    w1_limits.maxInput < 2 ^ 64 ∧
    (¬ (w1_bs.length ≥ 3 ∧ w1_bs[0]? = some 0xEF ∧ w1_bs[1]? = some 0xBB ∧
      w1_bs[2]? = some 0xBF)) ∧
    0 < w1_frame.base ∧
    w1_frame.alloc + 296 < 2 ^ 64 ∧
    w1_frame.base + arenaBytes w1_bs < 2 ^ 64 :=
  ⟨w1_hpre, w1_hn, w1_hpos, w1_hmax, w1_hmaxlt, w1_hnotBom, w1_hbase0, w1_halloc,
    w1_hbase⟩


/-! ### The sixty-five-byte document (`blocksOf = 2`) -/

private def w2_bs : List UInt8 := List.replicate 65 0x41

private def w2_limits : Limits :=
  { maxInput := 2 ^ 30 - 1, maxDepth := 128, maxTokens := 1048576 }

private def w2_arena : StageArena w2_bs 1024 :=
  { ep := 1024, xp := 1568, scratch := 2368, window := 2497, win := 2500,
    hEp := by decide, hXp := by decide, hScratch := by decide,
    hWindow := by decide, hWin := by decide }

private def w2_frame : StageFrame w2_limits w2_bs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := w2_arena }

private def w2_mem0 : Mem := writeBytes [] 0 (List.replicate 20000 0)
private def w2_mem1 : Mem := writeBytes w2_mem0 64 w2_bs
private def w2_mem2 : Mem := writeBytes w2_mem1 4096 (List.replicate 48 0)
private def w2_mem3 : Mem := writeBytes w2_mem2 8192 (wordBytes 8 0)
private def w2_mem4 : Mem := writeBytes w2_mem3 8384 (List.replicate 16 0)
private def w2_mem : Mem := writeBytes w2_mem4 8312 (List.replicate 24 0)

private theorem w2_len : w2_bs.length = 65 := by decide

private theorem w2_blocks : blocksOf w2_bs.length = 2 := by decide

private theorem w2_arenaBytes : arenaBytes w2_bs = 1701 := by decide

private theorem w2_hpre : StagePre w2_frame w2_mem := by
  dsimp only [StagePre, StageFrame.xcount, StageFrame.xcarry, StageFrame.carry,
    w2_frame, w2_mem, w2_mem4, w2_mem3, w2_mem2, w2_mem1, w2_mem0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readBytes_writeBytes_frame _ _ 8312 64 w2_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 64 w2_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 64 w2_bs.length (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 4096 64 w2_bs.length (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 4096 48 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8192 4096 48 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8192 8 (Or.inl (by decide))]
    rw [readBytes_writeBytes_frame _ _ 8384 8192 8 (Or.inl (by decide))]
    exact readBytes_writeBytes_same _ _
  · rw [readBytes_writeBytes_frame _ _ 8312 8384 16 (Or.inr (by decide))]
    exact readBytes_writeBytes_same _ _
  · exact readBytes_writeBytes_same _ _
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · unfold RegionsApart; decide
  · rw [w2_arenaBytes]
    unfold RegionsApart; decide
  · rw [w2_arenaBytes]
    refine hasBytes_writeBytes (hasBytes_writeBytes (hasBytes_writeBytes
      (hasBytes_writeBytes (hasBytes_writeBytes ?_))))
    exact ⟨_, readBytes_writeBytes_seg [] (List.replicate 20000 0) 0 1024 1701
      (by decide) (by rw [List.length_replicate]; decide)⟩

private theorem w2_hn : w2_bs.length ≤ 2 ^ 30 - 1 := by decide

private theorem w2_hpos : 0 < w2_bs.length := by decide

private theorem w2_hmax : w2_bs.length ≤ w2_limits.maxInput := by decide

private theorem w2_hmaxlt : w2_limits.maxInput < 2 ^ 64 := by decide

private theorem w2_hnotBom :
    ¬ (w2_bs.length ≥ 3 ∧ w2_bs[0]? = some 0xEF ∧ w2_bs[1]? = some 0xBB ∧
      w2_bs[2]? = some 0xBF) := by
  decide

private theorem w2_hbase0 : 0 < w2_frame.base := by decide

private theorem w2_halloc : w2_frame.alloc + 296 < 2 ^ 64 := by decide

private theorem w2_hbase : w2_frame.base + arenaBytes w2_bs < 2 ^ 64 := by decide

/-- Every hypothesis of `stageLoop_run` at the two-block witness. -/
private theorem w2_hypotheses :
    StagePre w2_frame w2_mem ∧
    w2_bs.length ≤ 2 ^ 30 - 1 ∧
    0 < w2_bs.length ∧
    w2_bs.length ≤ w2_limits.maxInput ∧
    w2_limits.maxInput < 2 ^ 64 ∧
    (¬ (w2_bs.length ≥ 3 ∧ w2_bs[0]? = some 0xEF ∧ w2_bs[1]? = some 0xBB ∧
      w2_bs[2]? = some 0xBF)) ∧
    0 < w2_frame.base ∧
    w2_frame.alloc + 296 < 2 ^ 64 ∧
    w2_frame.base + arenaBytes w2_bs < 2 ^ 64 :=
  ⟨w2_hpre, w2_hn, w2_hpos, w2_hmax, w2_hmaxlt, w2_hnotBom, w2_hbase0, w2_halloc,
    w2_hbase⟩




/-- The three-document witness (blocksOf = 3): the gate, one middle body, and the exit. -/
example : ∃ (st : State)
    (p : Path (stageCalls w_frame.base w_frame.arena.win) tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction w_frame.args w_mem w_frame.alloc) st),
    p.length ≤ stageGateBudget + blocksOf w_bs.length + 2 ∧
    st.pc = "120" ∧
    StageStaged w_bs w_frame st.mem ∧
    lookupName st.env "%88" = some (.int 64 (kQuotePrefix w_bs (blocksOf w_bs.length))) :=
  stageLoop_run w_limits w_bs w_arena w_frame w_mem
    w_hpre w_hn w_hpos w_hmax w_hmaxlt w_hnotBom w_hbase0 w_halloc w_hbase

/-- The one-block witness (blocksOf = 1): the gate head goes straight to the exit. -/
example : ∃ (st : State)
    (p : Path (stageCalls w1_frame.base w1_frame.arena.win) tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction w1_frame.args w1_mem w1_frame.alloc) st),
    p.length ≤ stageGateBudget + blocksOf w1_bs.length + 2 ∧
    st.pc = "120" ∧
    StageStaged w1_bs w1_frame st.mem ∧
    lookupName st.env "%88" = some (.int 64 (kQuotePrefix w1_bs (blocksOf w1_bs.length))) :=
  stageLoop_run w1_limits w1_bs w1_arena w1_frame w1_mem
    w1_hpre w1_hn w1_hpos w1_hmax w1_hmaxlt w1_hnotBom w1_hbase0 w1_halloc w1_hbase

/-- The two-block witness (blocksOf = 2): first body to the head, then the exit. -/
example : ∃ (st : State)
    (p : Path (stageCalls w2_frame.base w2_frame.arena.win) tapeStagingFunction (fun _ => True)
      (EntryState tapeStagingFunction w2_frame.args w2_mem w2_frame.alloc) st),
    p.length ≤ stageGateBudget + blocksOf w2_bs.length + 2 ∧
    st.pc = "120" ∧
    StageStaged w2_bs w2_frame st.mem ∧
    lookupName st.env "%88" = some (.int 64 (kQuotePrefix w2_bs (blocksOf w2_bs.length))) :=
  stageLoop_run w2_limits w2_bs w2_arena w2_frame w2_mem
    w2_hpre w2_hn w2_hpos w2_hmax w2_hmaxlt w2_hnotBom w2_hbase0 w2_halloc w2_hbase

#print axioms stageLoop_run


end

end LeanLLVM.Refinement.JsonTapeStaging
