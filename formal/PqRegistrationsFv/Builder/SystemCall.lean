module

public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.CodeScan
public import PqRegistrationsFv.Code
public import PqRegistrationsFv.Layout
public import PqRegistrationsFv.Dequeue

/-!
# The builder contract on a system call

- With no input, it returns at most 1,024 records of 108 bytes and moves the head of the queue.
- With an input, it sets the inhibitor and returns nothing.
- Either way, it writes only its own storage and adds no log.

The rules are those of the forks of EthLib, up to Glamsterdam, its last fork.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue (setSlot taken numDequeued sload_then sstore_then
  size_taken taken_succ deqGas deqGas_le DequeueHeadCode afterHead)
open scoped EthLib.Execution.Blocks.RequestQueue

/-- The runtime code passes the opcode check, which the state gas meter needs from Glamsterdam. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  -- The check reads the opcodes on the number of the code.
  simp only [SupportedCode, CODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The runtime code is not a delegation indicator. -/
theorem delegatedAddress_CODE : delegatedAddress CODE = none := by
  simp [delegatedAddress, isValidDelegation, CODE, CODE_SIZE, NatCode.size_ofNat, DELEGATION_SIZE]

attribute [local irreducible] CODE

/-- The code that moves the head of the queue sits at its place in the runtime code. -/
theorem dequeueHeadCode_CODE : DequeueHeadCode CODE Layout.updateHead := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CODE, CODE_SIZE, NatCode.size_ofNat, Layout.updateHead]
  · simp [Layout.updateHead]
  · unfold CODE
    exact DequeueHeadCode.byte_ofNat (by decide +kernel)
  all_goals first
    | (with_reducible show isValidJumpDest _ _ = true
       evm_dest [CODE, CODE_NUMBER, CODE_SIZE, Layout.updateHead])
    | evm_code [CODE, CODE_NUMBER, CODE_SIZE, Layout.updateHead]

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}


/-- The four writes of one run leave the record after the bytes before it. -/
theorem holds_record
    {M M₁ M₂ M₃ M₄ pre : ByteArray} {off e₁ e₂ e₃ e₄ : Nat} {v₀ v₁ v₂ v₃ : U256}
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes v₂))
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 84) (wordBytes v₃))
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 52 ≤ M₁.size + e₂)
    (h₃ : off + 84 ≤ M₂.size + e₃) (h₄ : off + 116 ≤ M₃.size + e₄) :
    Holds M₄ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      (wordBytes v₃).extract 0 24)) := by
  have s := size_wordBytes
  have sA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  -- Each write lies inside memory after its growth.
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; omega
  have w₂ : off + 20 + (wordBytes v₁).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 52 + (wordBytes v₂).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 84 + (wordBytes v₃).size ≤ M₃.size + e₄ := by rw [s]; omega
  -- The bytes before the record lie before every write.
  have P := hM₄ ▸ holds_keep (hM₃ ▸ holds_keep (hM₂ ▸ holds_keep (hM₁ ▸ holds_keep hpre w₁
    (.inl (by omega))) w₂ (.inl (by omega))) w₃ (.inl (by omega))) w₄ (.inl (by omega))
  -- The address, then each word, is kept by the writes after it, which miss it.
  have A := hM₄ ▸ holds_keep (hM₃ ▸ holds_keep (hM₂ ▸ holds_keep (hM₁ ▸ holds_address (v := v₀) h₁)
    w₂ (.inl (by omega))) w₃ (.inl (by omega))) w₄ (.inl (by omega))
  have B₁ := hM₄ ▸ holds_keep (hM₃ ▸ holds_keep (hM₂ ▸ holds_extend_write w₂)
    w₃ (.inl (by rw [s]; omega))) w₄ (.inl (by rw [s]; omega))
  have B₂ := hM₄ ▸ holds_keep (hM₃ ▸ holds_extend_write w₃) w₄ (.inl (by rw [s]; omega))
  -- The last word is written whole; the record keeps its first 24 bytes.
  have B₃ : Holds M₄ (off + 84) ((wordBytes v₃).extract 0 24) := by
    have h : Holds M₄ (off + 84) (wordBytes v₃) := hM₄ ▸ holds_extend_write w₄
    have e : wordBytes v₃ = (wordBytes v₃).extract 0 24 ++ (wordBytes v₃).extract 24 32 := by
      rw [ByteArray.extract_append_extract, Nat.min_eq_left (by decide),
        Nat.max_eq_right (by decide)]
      rw [show 32 = (wordBytes v₃).size from (s _).symm]
      exact ByteArray.extract_zero_size.symm
    rw [e] at h
    exact h.left
  -- The pieces lie side by side, in the order of the record.
  refine P.append ?_
  rw [Nat.zero_add, hoff]
  have R₁ := A.append (by rw [sA]; exact B₁)
  have R₂ := R₁.append (by
    simp only [ByteArray.size_append, sA, s, Nat.reduceAdd]
    exact B₂)
  have R₃ := R₂.append (by
    simp only [ByteArray.size_append, sA, s, Nat.reduceAdd]
    exact B₃)
  exact R₃

/-- A builder record is the address, two whole words and 24 bytes of a third. -/
theorem builderRecord_eq (read : U256 → U256) (index : U256) :
    builderRecord read index =
      (wordBytes (read (4 + 4 * index))).extract 12 32 ++ wordBytes (read (4 + 4 * index + 1)) ++
        wordBytes (read (4 + 4 * index + 2)) ++
        (wordBytes (read (4 + 4 * index + 3))).extract 0 24 := by
  simp only [builderRecord]
  -- The third word is its first 16 bytes, then its last 16.
  have e : (wordBytes (read (4 + 4 * index + 2))).extract 0 16 ++
      (wordBytes (read (4 + 4 * index + 2))).extract 16 32 =
        wordBytes (read (4 + 4 * index + 2)) := by
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (by decide), Nat.max_eq_right (by decide)]
    rw [show 32 = (wordBytes (read (4 + 4 * index + 2))).size from (size_wordBytes _).symm]
    exact ByteArray.extract_zero_size
  conv => rhs; rw [← e]
  simp only [ByteArray.append_assoc]

/-- The gas of one run of the loop: the opcodes, four reads, and the growth of memory. -/
def RUN_GAS : Nat := 8620

/-- What memory holds after `k` records: the records, in whole words, at most 39 bytes more. -/
def Mem (read : U256 → U256) (k : Nat) (M : ByteArray) : Prop :=
  Holds M 0 (taken builderRecord read k) ∧ M.size % 32 = 0 ∧ M.size < 108 * k + 40

/-- A builder record has 108 bytes. -/
theorem size_builderRecord (read : U256 → U256) (index : U256) :
    (builderRecord read index).size = 108 := by
  rw [builderRecord_eq]
  simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  rfl

/-- One run of the loop, up to the end of its second write. -/
private theorem body_head
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ 1024)
    (hread : storageOf S message.currentTarget = read) (hM : Mem read k M)
    (hg : 4333 ≤ g)
    (next : ∀ (off sl : U256) (M₁ M₂ : ByteArray) (e₁ e₂ g' : Nat) (S' : TransactionState)
      (ss' : Substate), off.toNat = 108 * k → sl = 4 + 4 * (read 2 + BitVec.ofNat 256 k) →
      M₁ = memoryWrite (memoryExtend M e₁) (108 * k) (wordBytes (bitwiseShl 96#256 (read sl))) →
      M₂ = memoryWrite (memoryExtend M₁ e₂) (108 * k + 20) (wordBytes (read (add 1#256 sl))) →
      108 * k + 32 ≤ M.size + e₁ → 108 * k + 52 ≤ M₁.size + e₂ →
      108 * k + 52 ≤ M₂.size → M₂.size < 108 * k + 84 → M₂.size % 32 = 0 →
      storageOf S' message.currentTarget = read → WritesStorage message.currentTarget read S S' →
      ss'.logs = ss.logs → g ≤ g' + 4333 →
      Spec fork (At CODE message 374 [add 32#256 (add 20#256 off), sl, BitVec.ofNat 256 k,
        BitVec.ofNat 256 c, read 2, tail] M₂ g' S' ss' returnData) Q) :
    Spec fork (At CODE message Layout.accumLoop
      [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 108#256 (BitVec.ofNat 256 k)).toNat = 108 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 4#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 4 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    rw [BitVec.add_comm (BitVec.ofNat 256 k)]
    rfl
  have hMk := hM.1.1
  rw [Nat.zero_add, size_taken size_builderRecord] at hMk
  have hM2 := hM.2.2
  simp only [Layout.accumLoop]
  iterate 17 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  rw [hsl]
  generalize hgo : mul 108#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 4 * (read 2 + BitVec.ofNat 256 k) = sl
  -- The first slot: the address of the builder.
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine mstore_wide (d := 1) (W := 3457) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hM.2.1 hoff (by omega) (by omega) (by omega)
    fun M₁ e₁ g₁ hM₁ hf₁ hs₁ hm₁ hg₁ => ?_
  -- The second slot: the first 32 bytes of the key.
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g2 ss2 hg2 hl2 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h20 : (add 20#256 off).toNat = 108 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore_wide (d := 1) (W := 3457) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₁ h20 (by omega) (by omega) (by omega)
    fun M₂ e₂ g₃ hM₂ hf₂ hs₂ hm₂ hg₃ => ?_
  iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  simp only [storageOf_recordStorageRead, hread] at hM₁ hM₂
  exact next off sl M₁ M₂ e₁ e₂ _ _ ss2 hoff hsl'.symm hM₁ hM₂ hf₁ hf₂ (by omega) (by omega) hm₂
    (by simp only [storageOf_recordStorageRead, hread])
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩ (hl2.trans hl0) (by omega)

/-- One run of the loop, from its third write back to the head of the loop. -/
private theorem body_last
    {read : U256 → U256} {S : TransactionState} {ss : Substate} {o sl : U256}
    {M₂ : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ 1024)
    (hread : storageOf S message.currentTarget = read) (ho : o.toNat = 108 * k + 52)
    (hlo : 108 * k + 52 ≤ M₂.size) (hhi : M₂.size < 108 * k + 84) (hm : M₂.size % 32 = 0)
    (hg : 4287 ≤ g)
    (next : ∀ (M₃ M₄ : ByteArray) (e₃ e₄ g' : Nat) (S' : TransactionState) (ss' : Substate),
      M₃ = memoryWrite (memoryExtend M₂ e₃) (108 * k + 52) (wordBytes (read (add 2#256 sl))) →
      M₄ = memoryWrite (memoryExtend M₃ e₄) (108 * k + 84) (wordBytes (read (add 3#256 sl))) →
      108 * k + 84 ≤ M₂.size + e₃ → 108 * k + 116 ≤ M₃.size + e₄ →
      108 * (k + 1) ≤ M₄.size → M₄.size < 108 * (k + 1) + 40 → M₄.size % 32 = 0 →
      WritesStorage message.currentTarget read S S' → ss'.logs = ss.logs → g ≤ g' + 4287 →
      Spec fork (At CODE message Layout.accumLoop
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M₄ g' S' ss' returnData) Q) :
    Spec fork (At CODE message 374 [o, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M₂ g S ss returnData) Q := by
  -- The third slot: the end of the key and the start of the PQ data.
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g4 ss4 hg4 hl4 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine mstore_wide (d := 1) (W := 3457) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm ho (by omega) (by omega) (by omega)
    fun M₃ e₃ g₅ hM₃ hf₃ hs₃ hm₃ hg₅ => ?_
  -- The fourth slot: the end of the PQ data, then 8 bytes past the record.
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g6 ss6 hg6 hl6 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h84 : (add 32#256 o).toNat = 108 * k + 84 := toNat_add_ofNat_of_lt ho (by omega)
  refine mstore_wide (d := 1) (W := 3457) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₃ h84 (by omega) (by omega) (by omega)
    fun M₄ e₄ g₇ hM₄ hf₄ hs₄ hm₄ hg₇ => ?_
  -- The count grows by one, and the loop goes back to its head.
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  simp only [storageOf_recordStorageRead, hread] at hM₃ hM₄
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M₃ M₄ e₃ e₄ _ _ ss6 hM₃ hM₄ hf₃ hf₄ (by omega) (by omega) hm₄
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (hl6.trans hl4) (by omega))

/-- One run of the loop writes one more record to memory. -/
private theorem deq_body
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ MAX_REQUESTS_PER_BLOCK)
    (hread : storageOf S message.currentTarget = read) (hM : Mem read k M)
    (hg : RUN_GAS ≤ g)
    (next : ∀ M' S' g' ss', Mem read (k + 1) M' →
      WritesStorage message.currentTarget read S S' → ss'.logs = ss.logs → g ≤ g' + RUN_GAS →
      Spec fork (At CODE message Layout.accumLoop
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M' g' S' ss' returnData) Q) :
    Spec fork (At CODE message Layout.accumLoop
      [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S ss returnData) Q := by
  unfold MAX_REQUESTS_PER_BLOCK at hc
  unfold RUN_GAS at hg next
  refine body_head hfork hk hc hread hM (by omega)
    fun off sl M₁ M₂ e₁ e₂ g₂ S₂ ss₂ hoff hsl hM₁ hM₂ hf₁ hf₂ hlo hhi hm hr₂ hw₂ hl₂ hg₂ => ?_
  have h52 : (add 32#256 (add 20#256 off)).toNat = 108 * k + 52 :=
    toNat_add_ofNat_of_lt (toNat_add_ofNat_of_lt hoff (by omega)) (by omega)
  refine body_last hfork hk hc hr₂ h52 hlo hhi hm (by omega)
    fun M₃ M₄ e₃ e₄ g₄ S₄ ss₄ hM₃ hM₄ hf₃ hf₄ hlo' hhi' hm' hw₄ hl₄ hg₄ => ?_
  have hR := holds_record hM.1 (by rw [size_taken size_builderRecord]) hM₁ hM₂ hM₃ hM₄
    hf₁ hf₂ hf₃ hf₄
  refine next M₄ S₄ g₄ ss₄ ⟨?_, hm', hhi'⟩ (hw₂.trans hw₄) (hl₄.trans hl₂) (by omega)
  rw [taken_succ, builderRecord_eq, ← hsl]
  have e : ∀ j : U256, add j sl = sl + j := fun j => BitVec.add_comm _ _
  rw [e, e, e] at hR
  exact hR
/-- With the count reached, the loop jumps to the update of the head. -/
private theorem deq_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At CODE message Layout.updateHead
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At CODE message Layout.accumLoop [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail]
      M g S ss returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  simp only [Layout.accumLoop, Layout.updateHead] at next ⊢
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact next _ (by omega)

/-- The end clears the inhibitor and returns the records. -/
private theorem deq_end {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hM : 108 * c ≤ M.size) (hc : c ≤ 1024)
    (hg : 25014 * storageGasScale fork ≤ g) :
    Spec fork (At CODE message (Layout.updateHead + 29) [BitVec.ofNat 256 c] M g S ss returnData)
      fun evm => evm.error = none ∧ evm.output = memoryReadBytes M 0 (108 * c) ∧
        WritesStorage message.currentTarget (setSlot (storageOf S message.currentTarget) 0 0) S
          evm.state ∧ evm.substate.logs = ss.logs := by
  have hscale := one_le_storageGasScale fork
  simp only [Layout.updateHead, Nat.reduceAdd]
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc (by omega)
    fun S₁ hw₁ _ g₁ ss₁ hg₁ hl₁ => ?_
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hsz : (mul 108#256 (BitVec.ofNat 256 c)).toNat = 108 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256)]
    omega
  have hle : extendMemory M.size [((0 : U256), mul 108#256 (BitVec.ofNat 256 c))] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hsz]; simpa using hM)
  refine Spec.consequence («return» (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by rw [hle]; exact Nat.zero_le _))
    (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, hss⟩
  refine ⟨by simpa using herr, ?_, by rw [hst]; exact hw₁, by rw [hss, hl₁]⟩
  rw [hout, hle]
  dsimp only
  rw [memoryExtend_zero, hsz]
  rfl

/-- From the head of the loop, the code takes the requests and stops. -/
private theorem deq_rest {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hr : storageOf S message.currentTarget = r) (hb : QueueBounded r)
    (hg : 30 + RUN_GAS * MAX_REQUESTS_PER_BLOCK + 75014 * storageGasScale fork ≤ g) :
    Spec fork (At CODE message Layout.accumLoop [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued MAX_REQUESTS_PER_BLOCK r), r 2, r 3] .empty g S ss returnData)
      fun evm => evm.error = none ∧
        evm.output = taken builderRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
        WritesStorage message.currentTarget
          (setSlot (afterHead r (numDequeued MAX_REQUESTS_PER_BLOCK r)) 0 0) S evm.state ∧
        evm.substate.logs = ss.logs := by
  have hscale := one_le_storageGasScale fork
  have hc : numDequeued MAX_REQUESTS_PER_BLOCK r ≤ MAX_REQUESTS_PER_BLOCK := Nat.min_le_right _ _
  have hdg := deqGas_le RUN_GAS hc
  have hle : (r 2).toNat + numDequeued MAX_REQUESTS_PER_BLOCK r ≤ (r 3).toNat := by
    have : numDequeued MAX_REQUESTS_PER_BLOCK r ≤ (r 3).toNat - (r 2).toNat := Nat.min_le_left _ _
    unfold QueueBounded at hb
    omega
  generalize numDequeued MAX_REQUESTS_PER_BLOCK r = c at hc hdg hle ⊢
  unfold MAX_REQUESTS_PER_BLOCK at hc hdg hg
  -- The loop writes the records of the requests taken.
  refine deq_loop RUN_GAS (Mem r) deq_exit
    (fun hk hread hM hg next => deq_body hfork hk hc hread hM hg next) c (by omega) hr
    ⟨holds_empty (Nat.le_refl _), rfl, by simp⟩
    (Nat.le_trans hdg (Nat.le_trans (Nat.le_add_right _ _) hg))
    fun M' S' g' ss' hM' hw' hl' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc
  -- The head moves past the requests taken.
  refine dequeueHeadCode_CODE.move_then hfork hstatic hacc' (funext hw'.1) hle (by omega)
    fun S'' g'' ss'' hw'' hacc'' hg'' hl'' => ?_
  have hMs := hM'.1.1
  rw [Nat.zero_add, size_taken size_builderRecord] at hMs
  -- The inhibitor is cleared, and the records are returned.
  refine Spec.consequence (deq_end hfork hstatic hacc'' hMs hc (by omega)) (fun _ h => h)
    fun evm ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, ?_, by rw [h4, hl'', hl']⟩
  · rw [h2]
    have := hM'.1.2
    rwa [size_taken size_builderRecord] at this
  · rw [funext hw''.1] at h3
    exact hw'.trans (hw''.trans h3)

/-- From the read of the queue, the code takes the requests and stops. -/
private theorem deq_start {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hr : storageOf S message.currentTarget = r) (hb : QueueBounded r)
    (hg : 4300 + RUN_GAS * MAX_REQUESTS_PER_BLOCK + 75014 * storageGasScale fork ≤ g) :
    Spec fork (At CODE message 309 [] .empty g S ss returnData)
      fun evm => evm.error = none ∧
        evm.output = taken builderRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
        WritesStorage message.currentTarget
          (setSlot (afterHead r (numDequeued MAX_REQUESTS_PER_BLOCK r)) 0 0) S evm.state ∧
        evm.substate.logs = ss.logs := by
  have hht : (r 2).toNat ≤ (r 3).toNat := hb
  -- The start reads the tail and the head of the queue.
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g₁ ss₁ hg₁ hl₁ => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g₂ ss₂ hg₂ hl₂ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  -- The reads of the two slots keep the storage and the rest of the state.
  have hS : storageOf ((S.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)
      ).recordStorageRead message.currentTarget (U256.toBeBytes 2#256)) message.currentTarget =
      r := hr
  have hacc' : (((S.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)
      ).recordStorageRead message.currentTarget (U256.toBeBytes 2#256)).getAccountOptional
      message.currentTarget).isSome = true := hacc
  have hw : WritesStorage message.currentTarget r S
      ((S.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)
        ).recordStorageRead message.currentTarget (U256.toBeBytes 2#256)) :=
    hr ▸ WritesStorage.trans
      (WritesStorage.recordStorageRead message.currentTarget S message.currentTarget
        (U256.toBeBytes 3#256))
      (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
        (U256.toBeBytes 2#256))
  have post : ∀ evm : Evm fork Nat, (evm.error = none ∧
      evm.output = taken builderRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
      WritesStorage message.currentTarget
        (setSlot (afterHead r (numDequeued MAX_REQUESTS_PER_BLOCK r)) 0 0)
        ((S.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)
          ).recordStorageRead message.currentTarget (U256.toBeBytes 2#256)) evm.state ∧
      evm.substate.logs = ss₂.logs) → (evm.error = none ∧
      evm.output = taken builderRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
      WritesStorage message.currentTarget
        (setSlot (afterHead r (numDequeued MAX_REQUESTS_PER_BLOCK r)) 0 0) S evm.state ∧
      evm.substate.logs = ss.logs) :=
    fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, hw.trans h3, by rw [h4, hl₂, hl₁]⟩
  -- The count is the requests in the queue, or the maximum if it is smaller.
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  rw [hsubv]
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by have := (r 3).isLt; omega
  have hrest := fun g' (hg' : g₂ ≤ g' + 40) => deq_rest (ss := ss₂) (g := g')
    (returnData := returnData) hfork hstatic hacc' hS hb (by
      unfold RUN_GAS MAX_REQUESTS_PER_BLOCK at hg ⊢
      omega)
  unfold MAX_REQUESTS_PER_BLOCK at post hrest
  simp only [Layout.accumLoop] at hrest
  by_cases hd' : (r 3).toNat - (r 2).toNat < 1024
  · -- Fewer requests than the maximum: the JUMPI lands at the loop start with that count.
    have hz : greaterThan (1024#256) (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (1024#256 : U256).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256]
        exact hd'
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued 1024 r = (r 3).toNat - (r 2).toNat := Nat.min_eq_left (by omega)
    iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r), r 2,
      r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact Spec.consequence (hrest _ (by omega)) (fun _ h => h) post
  · -- At least the maximum: the code takes the maximum.
    have hz : greaterThan (1024#256) (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256] at h
      exact absurd h (by simp; omega)
    have hn : numDequeued 1024 r = 1024 := Nat.min_eq_right (by omega)
    iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r), r 2,
      r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact Spec.consequence (hrest _ (by omega)) (fun _ h => h) post

/-- From Shapella, a system call frame with or without input runs as the EIP says. -/
theorem spec_systemCall
    -- The code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The caller is the system address, which the code checks first.
    (hcaller : message.caller = SYSTEM_ADDRESS)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The account of the contract exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- With no input, the head of the queue is not past its tail.
    -- It holds from deployment, where the storage is zero.
    -- Every system call keeps it.
    -- Every added request keeps it while its slots stay below `2^256`.
    (hbounded : message.calldata.size = 0 → QueueBounded (storageOf state message.currentTarget))
    -- The input has fewer than `2^256` bytes, so the size word of the EVM is its size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The loop takes at most 8,620 gas per record, so 8,826,880 for 1,024 records.
    -- The start, the head, the end and the loop exit take at most 4,337 more.
    -- Storage access adds at most 75,014 times the storage factor of the fork.
    (hgas : 4337 + 8620 * 1024 + 75014 * storageGasScale fork ≤ gas) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- With no input, it returns the records of 108 bytes; with one, nothing.
      evm.output = systemCallOutput MAX_REQUESTS_PER_BLOCK builderRecord message.calldata
        (storageOf state message.currentTarget) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage message.currentTarget
        (afterSystemCall MAX_REQUESTS_PER_BLOCK message.calldata
          (storageOf state message.currentTarget))
        state evm.state ∧
      -- It adds no log.
      evm.substate.logs = substate.logs := by
  have hscale := one_le_storageGasScale fork
  have hscale5 := storageGasScale_le fork
  generalize hr : storageOf state message.currentTarget = r at hbounded ⊢
  -- The caller is the system address, so the code jumps to the system call.
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  by_cases hsz : message.calldata.size = 0
  · -- No input: the code takes the requests.
    have hz : BitVec.ofNat 256 message.calldata.size = 0 := by rw [hsz]; rfl
    iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine Spec.consequence (deq_start hfork hstatic hacc hr (hbounded hsz) (by
      unfold RUN_GAS MAX_REQUESTS_PER_BLOCK
      omega)) (fun _ h => h) fun evm ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, ?_, h4⟩
    · simp only [h2, systemCallOutput, hsz, ↓reduceIte]
    · simp only [afterSystemCall, hsz, ↓reduceIte]
      exact h3
  · -- An input: the code sets the inhibitor and stops.
    have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact hsz this
    iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc (by omega)
      fun S₁ hw₁ _ g₁ ss₁ hg₁ hl₁ => ?_
    refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])) (fun _ h => h) ?_
    rintro evm ⟨-, herr, hout, -, hst, hss⟩
    refine ⟨by simpa using herr, ?_, ?_, by rw [hss, hl₁]⟩
    · simp only [hout, systemCallOutput, hsz, ↓reduceIte]
    · simp only [hst, afterSystemCall, hsz, ↓reduceIte, ← hr]
      exact hw₁

/-- The builder contract address is not a precompile. -/
theorem addedAt_BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS :
    Precompiles.addedAt BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toU256.toNat =
      none := by
  rw [BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- From Shapella, the system call of a block to the contract takes its requests. -/
theorem systemCall_builder
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : EthLib.Execution.State.BlockState} {data : ByteArray}
    -- The code uses PUSH0, which Shapella brings; a system call needs Paris, which is earlier.
    (hfork : .shapella ≤ fork)
    -- The account at the contract address holds the runtime code.
    (hcode : (TransactionState.ofBlock block).getAccountCode
        BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok CODE)
    -- With no data, the head of the queue is not past its tail.
    -- It holds from deployment, where the storage is zero.
    -- Every system call keeps it.
    -- Every added request keeps it while its slots stay below `2^256`.
    (hbounded : data.size = 0 →
      QueueBounded (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds, with no error.
    ∃ out, EthLib.Execution.Blocks.systemCall env block
        BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      out.error = none ∧
      -- It returns the records with no data, and nothing with data.
      out.returnData = systemCallOutput MAX_REQUESTS_PER_BLOCK builderRecord data
        (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState :=
  systemCall_of_writesStorage (P := fun r => data.size = 0 → QueueBounded r) _ _
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_CODE) hcode
    (by simp [CODE, CODE_SIZE, NatCode.size_ofNat])
    addedAt_BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS delegatedAddress_CODE hbounded
    fun message state substate hcaller htarget hstatic _ hdata' hgas hacc hread => by
      rw [← htarget, ← hdata']
      have h := spec_systemCall (gas := message.gas) (substate := substate) (returnData := .empty)
        hfork hcaller hstatic
        (htarget ▸ hacc) (fun hz => htarget ▸ hread (hdata' ▸ hz)) (hdata' ▸ hdata)
        (by
          have := storageGasScale_le fork
          simp only [hgas, EthLib.Execution.Blocks.SYSTEM_TRANSACTION_GAS]
          omega)
      exact Spec.consequence h (fun _ h => h) fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

end PqRegistrationsFv.Builder
