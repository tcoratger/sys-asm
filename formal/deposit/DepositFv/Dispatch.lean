module

public import DepositFv.Checks
public import DepositFv.Code
public import DepositFv.Layout

/-!
# The run of the code from its start to the handler of its tag

- An empty input goes to the reset of the counts.
- Otherwise the first byte of the input selects a handler, which finds it on the stack.
- Any other byte goes to the revert.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The top byte of a word of the input is its first byte. -/
theorem topByte_eq (input : ByteArray) (start : Nat) :
    bitwiseShr 248#256 (loadWord input start 32) =
      BitVec.ofNat 256 (byteAtOrZero input start).toNat := by
  have split : bufferRead input start 32 =
      bufferRead input start 1 ++ bufferRead input (start + 1) 31 := bufferRead_add _ _ 1 31
  have low := EthLib.Base.ByteOrder.ofBE_lt (bufferRead input (start + 1) 31)
  have first : EthLib.Base.ByteOrder.ofBE (bufferRead input start 1) =
      (byteAtOrZero input start).toNat := by
    simp [bufferRead_eq, EthLib.Base.ByteOrder.ofBE_eq_foldl]
  have high := (byteAtOrZero input start).toNat_lt
  rw [bufferRead_length] at low
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShr loadWord
  rw [show (248#256).toNat = 248 by decide, ite_eq_left (by decide)]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, split,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length, Nat.shiftRight_eq_div_pow, first]
  omega

/-- A tag compares equal to the word of another byte exactly when the bytes are equal. -/
theorem equal_tagWord (tag byte : UInt8) :
    equal (BitVec.ofNat 256 tag.toNat) (BitVec.ofNat 256 byte.toNat) = 0 ↔ byte ≠ tag := by
  have hbyte := byte.toNat_lt
  have htag := tag.toNat_lt
  rw [equal, ne_eq, ← UInt8.toNat_inj]
  have same : BitVec.ofNat 256 tag.toNat = BitVec.ofNat 256 byte.toNat ↔
      byte.toNat = tag.toNat := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp [same]

/-- The tags of the code, in the order that it compares them, each with its handler. -/
def handlers : List (UInt8 × Nat) :=
  [(0x80, setInhibited), (0x81, validatorCapacity), (0x82, builderCapacity),
    (0x07, validatorDeposit), (0x08, builderDeposit), (0x09, validatorTopUp),
    (0x0a, builderTopUp), (0x0b, preregister), (0x0c, finalize)]

/-- The size of the input is zero exactly when its word is. -/
theorem emptyError_eq_zero {size : Nat} (hsize : size < 2 ^ 256) :
    isZero (BitVec.ofNat 256 size) = 0 ↔ size ≠ 0 := by
  have word : BitVec.ofNat 256 size = 0 ↔ size = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]; rfl
  rw [ne_eq, ← word, isZero]
  split <;> simp_all

/-- An empty input goes to the reset of the counts. -/
theorem dispatch_empty_run (hempty : message.calldata.size = 0) (hgas : 400 ≤ gas) :
    HoareG fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 400 ∧
        Known CODE message resetCounts [] 0 [] g state substate returnData z) := by
  have taken : isZero (BitVec.ofNat 256 message.calldata.size) ≠ 0 := by rw [hempty]; decide
  iterate 4 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The code computes the tag of an input that is not empty. -/
theorem tag_run (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (hsome : message.calldata.size ≠ 0) (hgas : 400 ≤ gas) :
    HoareG fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 50 ∧
        Known CODE message 11 [BitVec.ofNat 256 (byteAtOrZero message.calldata 0).toNat] 0 [] g
          state substate returnData z) := by
  have more := (emptyError_eq_zero hdata).mpr hsome
  iterate 8 code_stepG
  rw [topByte_eq]
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The tags of the controls go to their handlers. -/
private theorem control_run {tag : UInt8} {label : Nat}
    (known : (tag, label) ∈
      [(0x80, setInhibited), (0x81, validatorCapacity), (0x82, builderCapacity)])
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 11 [BitVec.ofNat 256 tag.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message label [BitVec.ofNat 256 tag.toNat] 0 [] g state substate returnData
          z) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [UInt8.reduceToNat]
  · iterate 5 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 10 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 15 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A byte that is no tag of the controls goes to the next comparisons. -/
private theorem noControl_run {byte : UInt8} (first : byte ≠ 0x80)
    (second : byte ≠ 0x81) (third : byte ≠ 0x82)
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 11 [BitVec.ofNat 256 byte.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message 35 [BitVec.ofNat 256 byte.toNat] 0 [] g state substate returnData
          z) := by
  rw [← equal_tagWord] at first second third
  simp only [UInt8.reduceToNat] at first second third
  iterate 15 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The tags of the deposits and of the first top-up go to their handlers. -/
private theorem deposit_run {tag : UInt8} {label : Nat}
    (known : (tag, label) ∈
      [(0x07, validatorDeposit), (0x08, builderDeposit), (0x09, validatorTopUp)])
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 35 [BitVec.ofNat 256 tag.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message label [BitVec.ofNat 256 tag.toNat] 0 [] g state substate returnData
          z) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [UInt8.reduceToNat]
  · iterate 5 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 10 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 15 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A byte that is none of these three tags goes to the last comparisons. -/
private theorem noDeposit_run {byte : UInt8} (first : byte ≠ 0x07)
    (second : byte ≠ 0x08) (third : byte ≠ 0x09)
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 35 [BitVec.ofNat 256 byte.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message 58 [BitVec.ofNat 256 byte.toNat] 0 [] g state substate returnData
          z) := by
  rw [← equal_tagWord] at first second third
  simp only [UInt8.reduceToNat] at first second third
  iterate 15 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The last three tags go to their handlers. -/
private theorem last_run {tag : UInt8} {label : Nat}
    (known : (tag, label) ∈
      [(0x0a, builderTopUp), (0x0b, preregister), (0x0c, finalize)])
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 58 [BitVec.ofNat 256 tag.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message label [BitVec.ofNat 256 tag.toNat] 0 [] g state substate returnData
          z) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [UInt8.reduceToNat]
  · iterate 5 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 10 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · iterate 15 code_stepG
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A byte that is no tag goes to the revert. -/
private theorem noTag_run {byte : UInt8} (first : byte ≠ 0x0a)
    (second : byte ≠ 0x0b) (third : byte ≠ 0x0c)
    (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message 58 [BitVec.ofNat 256 byte.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message reject [] 0 [] g state substate returnData
          z) := by
  rw [← equal_tagWord] at first second third
  simp only [UInt8.reduceToNat] at first second third
  iterate 18 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A tag of the code goes to its handler. -/
theorem tagged_run {tag : UInt8} {label : Nat} (known : (tag, label) ∈ handlers)
    (hgas : 300 ≤ gas) :
    HoareG fork (Known CODE message 11 [BitVec.ofNat 256 tag.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 300 ∧
        Known CODE message label [BitVec.ofNat 256 tag.toNat] 0 [] g state substate returnData
          z) := by
  have parts : (tag, label) ∈ handlers.take 3 ∨ (tag, label) ∈ (handlers.drop 3).take 3 ∨
      (tag, label) ∈ handlers.drop 6 := by
    simpa [handlers, or_assoc] using known
  rcases parts with control | deposit | last
  · exact Triple.consequence (control_run control (by omega)) (fun _ h => h)
      fun _ ⟨g, left, h⟩ => ⟨g, by omega, h⟩
  · have ne : tag ≠ 0x80 ∧ tag ≠ 0x81 ∧ tag ≠ 0x82 := by
      simp only [handlers, List.drop, List.take, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at deposit
      rcases deposit with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    refine Triple.seq (noControl_run ne.1 ne.2.1 ne.2.2 (by omega)) (Triple.exists_pre fun g =>
      Triple.pure_pre fun left => ?_)
    exact Triple.consequence (deposit_run deposit (by omega)) (fun _ h => h)
      fun _ ⟨g, left, h⟩ => ⟨g, by omega, h⟩
  · have ne : (tag ≠ 0x80 ∧ tag ≠ 0x81 ∧ tag ≠ 0x82) ∧ tag ≠ 0x07 ∧ tag ≠ 0x08 ∧ tag ≠ 0x09 := by
      simp only [handlers, List.drop, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at last
      rcases last with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    obtain ⟨⟨a, b, c⟩, d, e, f⟩ := ne
    refine Triple.seq (noControl_run a b c (by omega)) (Triple.exists_pre fun g =>
      Triple.pure_pre fun left => ?_)
    refine Triple.seq (noDeposit_run d e f (by omega)) (Triple.exists_pre fun g =>
      Triple.pure_pre fun left => ?_)
    exact Triple.consequence (last_run last (by omega)) (fun _ h => h)
      fun _ ⟨g, left, h⟩ => ⟨g, by omega, h⟩

/-- A byte that is no tag of the code goes to the revert. -/
theorem untagged_run {byte : UInt8} (unknown : ∀ handler ∈ handlers, byte ≠ handler.1)
    (hgas : 300 ≤ gas) :
    HoareG fork (Known CODE message 11 [BitVec.ofNat 256 byte.toNat] 0 [] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 300 ∧
        Known CODE message reject [] 0 [] g state substate returnData z) := by
  simp only [handlers, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at unknown
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := unknown
  refine Triple.seq (noControl_run h0 h1 h2 (by omega)) (Triple.exists_pre fun g =>
    Triple.pure_pre fun left => ?_)
  refine Triple.seq (noDeposit_run h3 h4 h5 (by omega)) (Triple.exists_pre fun g =>
    Triple.pure_pre fun left => ?_)
  exact Triple.consequence (noTag_run h6 h7 h8 (by omega)) (fun _ h => h)
    fun _ ⟨g, left, h⟩ => ⟨g, by omega, h⟩

end DepositFv
