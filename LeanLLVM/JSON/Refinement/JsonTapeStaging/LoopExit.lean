/-
The staging loop's exit row (`stageLoop_exit`) against the frozen statements of
`Base.lean`.  This module proves the frozen exit row; the proof is the only new
content, the statement is transcribed from `Base.lean` unchanged.
-/

import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

open LeanLLVM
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

private theorem stage80_split :
    stageBlock80.instrs =
      stage80Phis ++ stage80Geo ++ stage80Calls1 ++ stage80Arith ++
        stage80StoreSeg ++ stage80Call2 ++ stage80EscSeg ++
          stage80LifetimeEndSeg ++ stage80Tail2 := by
  rw [stageBlock80_instrs]
  rfl

/-- Close a segment chain: the register reads, the semantic facts, then the
statement's own equation. -/
macro "stage80_finish" : tactic => `(tactic|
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
macro "stage80_lk" : tactic => `(tactic|
  (simp only [cells, stage80PhiCells, stage80GeoCells,
      stage80ArithCells, stage80Call2Cells, stage80Tail2Cells]
   repeat rw [lookupName_cons_ne _ _ (by decide)]
   (first | rw [lookupName_cons_self] | assumption | rfl)))

private theorem stage80_phis (calls : Calls) (env : Env) (s : State) (i k : Nat)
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
  stage80_finish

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
  stage80_finish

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
  stage80_finish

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
  stage80_finish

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
  stage80_finish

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
  stage80_finish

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
  stage80_finish

/-! ### The block's denotation -/

private theorem stage80_denote (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (calls : Calls) (carry xcarry entw xcount masks i k : Nat) (quote : BitVec 64)
    (prevS : Bool)
    (s : State) (env : Env) (q d im w bsw ctl : BitVec 64) (k' : Nat) (m1 m3 m4 : Mem)
    (h115 : lookupName env "%115" = some (.int 64 (BitVec.ofNat 64 i)))
    (h111 : lookupName env "%111" = some (.int 64 (BitVec.ofNat 64 k)))
    (h104 : lookupName env "%104" =
      some (.int 64 (BitVec.ofNat 64 (if prevS then 1 else 0))))
    (h88 : lookupName env "%88" = some (.int 64 quote))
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
    (hpre : s.pre = some "80")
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
    denoteCode calls stageBlock80.instrs
        (stateAt env s) =
      some (stateAt (stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k
        quote prevS q d im w bsw ctl k') { s with mem := m4, next := s.next }) := by
  rw [stage80_split]
  simp only [List.append_assoc]
  let env1 : Env := cells (stage80PhiCells i k quote prevS) env
  let env2 : Env := cells (stage80GeoCells ar.win i) env1
  let env3 : Env := cells (stage80ArithCells bs i q d im w prevS quote) env2
  let env4 : Env := cells (stage80Call2Cells k' bsw ctl im) env3
  have henv1 : env1 = cells (stage80PhiCells i k quote prevS) env := rfl
  have henv2 : env2 = cells (stage80GeoCells ar.win i) env1 := rfl
  have henv3 : env3 = cells (stage80ArithCells bs i q d im w prevS quote) env2 := rfl
  have henv4 : env4 = cells (stage80Call2Cells k' bsw ctl im) env3 := rfl
  have h81_1 : lookupName env1 "%81" = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp only [henv1]
    stage80_lk
  have h70_1 : lookupName env1 "%70" = some (.ptr ar.win) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h86_2 : lookupName env2 "%86" = some (.ptr (ar.win +
      (BitVec.signExtend 64 (sh6 (BitVec.ofNat 64 i))).toNat)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h16_2 : lookupName env2 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h13_2 : lookupName env2 "%13" = some (.ptr carry) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h14_2 : lookupName env2 "%14" = some (.ptr masks) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h83_2 : lookupName env2 "%83" = some (.int 64 (prev01 prevS)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h84_2 : lookupName env2 "%84" = some (.int 64 quote) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h74_2 : lookupName env2 "%74" = some (.ptr (masks + 8)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h75_2 : lookupName env2 "%75" = some (.ptr (masks + 16)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h76_2 : lookupName env2 "%76" = some (.ptr (masks + 24)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h1_2 : lookupName env2 "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [henv4, henv3, henv2, henv1]
    stage80_lk
  have h85_2 : lookupName env2 "%85" = some (.int 64 (sh6 (BitVec.ofNat 64 i))) := by
    simp only [henv4, henv3, henv2, henv1]
    stage80_lk
  have h16_3 : lookupName env3 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h110_3 : lookupName env3 "%110" =
      some (.int 64 (stage80Raw bs.length i q d im w prevS)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h81_3 : lookupName env3 "%81" = some (.int 64 (BitVec.ofNat 64 i)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h82_3 : lookupName env3 "%82" = some (.int 64 (BitVec.ofNat 64 k)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h60_3 : lookupName env3 "%60" = some (.ptr ar.ep) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h77_3 : lookupName env3 "%77" = some (.ptr (masks + 32)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h78_3 : lookupName env3 "%78" = some (.ptr (masks + 40)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h75_3 : lookupName env3 "%75" = some (.ptr (masks + 16)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h112_4 : lookupName env4 "%112" = some (.int 64 bsw) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h113_4 : lookupName env4 "%113" = some (.int 64 ctl) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h114_4 : lookupName env4 "%114" = some (.int 64 im) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h81_4 : lookupName env4 "%81" = some (.int 64 (BitVec.ofNat 64 i)) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h64_4 : lookupName env4 "%64" = some (.ptr ar.xp) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h9_4 : lookupName env4 "%9" = some (.ptr xcount) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h15_4 : lookupName env4 "%15" = some (.ptr xcarry) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h16_4 : lookupName env4 "%16" = some (.ptr entw) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have h79_4 : lookupName env4 "%79" =
      some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))) := by simp only [henv4, henv3, henv2, henv1]; stage80_lk
  have hseg1 := stage80_phis calls env s i k quote prevS hpre h115 h111 h104 h88
  have hseg2 := stage80_geo calls bs ar env1 s i h81_1 h70_1 hposGep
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
  rw [JsonB8Steps.denoteCode_append_apply hseg1] <;> (first | rfl | decide | skip)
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

/-- The loop's exit: the complete staged arrays and the quote accumulator. -/
theorem stageLoop_exit (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
    (mem : Mem) (env : Env) (next : Nat)
    (hinv : StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i = blocksOf bs.length - 1)
    (hpos : 0 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) :
    ∃ (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
        { env := env', mem := mem', next := next, pc := "120", pre := some "80" }),
      p.length = 1 ∧
      readLanes32 mem' ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
      readLanes32 mem' ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName env' "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))
  := by
  obtain ⟨hhead, h115, h111, h104, h88⟩ := hinv
  obtain ⟨-, hwin, hep, hxp, hcnt, hhas, hcarry, hpair, hquote, hprevS, h79, h70,
    h60, h64, h9, h13, h14, h15, h74, h75, h76, h77, h78, h16, h1⟩ := hhead
  -- block arithmetic
  have hiLt : i < blocksOf bs.length := by omega
  have hsucc : i + 1 = blocksOf bs.length := by omega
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
  have hhi64 : bs.length ≤ 64 * (i + 1) := by
    have h := blocksOf_le bs.length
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
    stage80_word_eq bs i prevS q d im w hqE hdE himE hwE hprevS h64i_lt hhi64 hi58 hn64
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
  -- the block's one step
  have hden := stage80_denote bs ar (stageCalls base ar.win) carry xcarry entw xcount
    masks i k quote prevS
    { env := env, mem := mem, next := next, pc := "80", pre := some "80" } env
    q d im w bsw ctl k' m1 m3 m4
    h115 h111 h104 h88 h79 h70 h60 h64 h9 h13 h14 h15 h16 h74 h75 h76 h77 h78 h1
    rfl hposGep hcallMasks hrq hrd hrim hrw hcallEntry hbsw3 hctl3 him3 hcallEsc'
    (by simp only [stageCalls]; rfl) (by simp only [stageCalls]; rfl)
  have hterm : stageBlock80.term = .condbr (.reg "%116") "120" "80" := by decide
  have h116 : evalOperand
      (stateAt (stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k
        quote prevS q d im w bsw ctl k')
        { env := env, mem := m4, next := next, pc := "80", pre := some "80" }) (.reg "%116")
      = some (.int 1 1) := by
    have hlook : lookupName (stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry
        masks bs i k quote prevS q d im w bsw ctl k') "%116"
        = some (.int 1 (evalICmp .eq (BitVec.ofNat 64 i + litv 64 1)
          (BitVec.ofNat 64 (blocksOf bs.length)))) := by
      simp only [stage80Out, cells]
      rw [lookupName_cons_self]
    have hx : (BitVec.ofNat 64 i + litv 64 1) = BitVec.ofNat 64 (blocksOf bs.length) := by
      apply BitVec.eq_of_toNat_eq
      have h1' : i < 2 ^ 64 := by omega
      have h2' : i + 1 < 2 ^ 64 := by omega
      have h3' : blocksOf bs.length < 2 ^ 64 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, litv_one_toNat,
        Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2', Nat.mod_eq_of_lt h3', hsucc]
    have heq : evalICmp .eq (BitVec.ofNat 64 (blocksOf bs.length))
        (BitVec.ofNat 64 (blocksOf bs.length)) = (1 : BitVec 1) := by
      simp [evalICmp]
    rw [LeanLLVM.Refinement.BlockEval.evalOperand_reg_of
      (stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k quote prevS
        q d im w bsw ctl k')
      { env := env, mem := m4, next := next, pc := "80", pre := some "80" }
      "%116" (.int 1 (evalICmp .eq (BitVec.ofNat 64 i + litv 64 1)
        (BitVec.ofNat 64 (blocksOf bs.length)))) hlook, hx, heq]
  let e : State :=
    { env := stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k
        quote prevS q d im w bsw ctl k',
      mem := m4, next := next, pc := "120", pre := some "80" }
  have hstep : LeanLLVM.step (stageCalls base ar.win) tapeStagingFunction
      { env := env, mem := mem, next := next, pc := "80", pre := some "80" } = .jump e := by
    refine step_of_blocks (b := stageBlock80) findBlock_stage80 hden ?_
    rw [hterm]
    exact LeanLLVM.Refinement.PipelineBodyFacts.execTerm_condbr_one h116
  refine ⟨m4, stage80Out env ar.win ar.ep ar.xp carry xcount entw xcarry masks bs i k
    quote prevS q d im w bsw ctl k',
    Path.single (ok := fun _ => True) trivial hstep, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- the entry stream
    have hR4 : UnchangedOutside mem m4
        ([(masks, 48), (carry, 24), (entw, 8), (ar.ep + 4 * k, 4 * (k' + 7) - 4 * k)] ++
          escapeCallWriteRegions entw 1 ar.xp xcount xcarry (nxp + ps.length)) :=
      unchanged_append hR3 hframeEsc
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
                  rw [← hpsEq] at hxnBound; omega)
          · dsimp only
            exact apart_mono_right (apart_symm hep_xcount) (by omega)
          · dsimp only
            exact apart_mono_right (apart_symm hep_xc) (by omega))]
      exact hep
    have hblk4 : readLanes32 m4 (ar.ep + 4 * k) (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS))
        = some (kEntryBlock bs i) := by
      have hframe : readLanes32 m4 (ar.ep + 4 * k) (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS))
          = readLanes32 m3 (ar.ep + 4 * k) (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS)) := by
        refine readLanes32_of_apart hframeEsc (fun r hr => ?_)
        simp only [escapeCallWriteRegions, escapeCallRegions, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · dsimp only
          exact apart_sub_right hentw_ep (by omega) (by omega)
        · dsimp only
          exact apart_sub_right
              (apart_mono_left (apart_symm hep_xp) le_rfl
                (by rw [← hpsEq] at hxnBound; omega)) (by omega) (by omega)
        · dsimp only
          exact apart_sub_right (apart_symm hep_xcount) (by omega) (by omega)
        · dsimp only
          exact apart_sub_right (apart_symm hep_xc) (by omega) (by omega)
      rw [hframe, hreadEntry]
      rw [show positionsOf (stage80Raw bs.length i q d im w prevS) (64 * i) = kEntryBlock bs i from by
        rw [hword, hprevS, kEntryBlock]]
    have hcat : kEntryPrefix bs i ++ kEntryBlock bs i = kEntryPositions bs := by
      rw [kEntryPrefix_succ, hsucc, kEntryPrefix_blocks]
    have hlen : k + BitLanes.ctpop (stage80Raw bs.length i q d im w prevS) =
        (kEntryPositions bs).length := by
      have hc : BitLanes.ctpop (stage80Raw bs.length i q d im w prevS) = (kEntryBlock bs i).length := by
        rw [← positionsOf_length (stage80Raw bs.length i q d im w prevS) (64 * i), hword, hprevS, kEntryBlock]
      rw [hk, hc, ← hcat, List.length_append]
    have hadd := JsonEntrySteps.readLanes32_add m4 k ar.ep (kEntryPrefix bs i)
      (BitLanes.ctpop (stage80Raw bs.length i q d im w prevS)) (kEntryBlock bs i) hpref4 hblk4
    rw [hlen, hcat] at hadd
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
    have hcat : kEscapePrefix bs i ++ kEscapeBlockAt bs i = kEscapePositions bs := by
      rw [kEscapePrefix_succ, hsucc, kEscapePrefix_blocks]
    have hlen : nxp + (kEscapeBlockAt bs i).length = (kEscapePositions bs).length := by
      rw [hnxp, ← hcat, List.length_append]
    have hblkX : readLanes32 m4 (ar.xp + 4 * nxp) (kEscapeBlockAt bs i).length
        = some (kEscapeBlockAt bs i) := by
      rw [← hpsEq]
      exact hposRead4
    have hadd := JsonEntrySteps.readLanes32_add m4 nxp ar.xp (kEscapePrefix bs i)
      (kEscapeBlockAt bs i).length (kEscapeBlockAt bs i) hprefX4 hblkX
    rw [hlen, hcat] at hadd
    exact hadd
  · -- the count
    have hcat : kEscapePrefix bs i ++ kEscapeBlockAt bs i = kEscapePositions bs := by
      rw [kEscapePrefix_succ, hsucc, kEscapePrefix_blocks]
    have hlen : nxp + ps.length = (kEscapePositions bs).length := by
      rw [hpsEq, hnxp, ← hcat, List.length_append]
    rw [hlen] at hcnt4
    exact hcnt4
  · -- the quote
    have hq' : q = quoteWord bs i := by
      rw [hqE]; rfl
    rw [stage80Out_88]
    have hstep' : kQuotePrefix bs i ||| quoteWord bs i = kQuotePrefix bs (blocksOf bs.length) := by
      rw [← hsucc, kQuotePrefix_succ]
    rw [hquote]
    have hor : q ||| kQuotePrefix bs i = kQuotePrefix bs (blocksOf bs.length) := by
      rw [hq', BitVec.or_comm]
      exact hstep'
    rw [hor]
  · -- the entry count
    have hk' : k' = (kEntryPositions bs).length := by
      rw [hk'eq, hk]
      have hc : BitLanes.ctpop (stage80Raw bs.length i q d im w prevS) = (kEntryBlock bs i).length := by
        rw [← positionsOf_length (stage80Raw bs.length i q d im w prevS) (64 * i), hword, hprevS, kEntryBlock]
      have hcat : kEntryPrefix bs i ++ kEntryBlock bs i = kEntryPositions bs := by
        rw [kEntryPrefix_succ, hsucc, kEntryPrefix_blocks]
      rw [hc, ← hcat, List.length_append]
    rw [stage80Out_111, hk']


example : stageLoop_exitStatement := stageLoop_exit

#print axioms stageLoop_exit

end LeanLLVM.Refinement.JsonTapeStaging
