module

public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.CodeScan
public import PqRegistrationsFv.Code
public import PqRegistrationsFv.Layout
public import PqRegistrationsFv.Dequeue

/-!
# The validator contract on a system call

- With no input, it returns at most 1,024 records of 150 bytes and moves the head of the queue.
- With an input, it sets the inhibitor and returns nothing.
- Either way, it writes only its own storage and adds no log.

The rules are those of the forks of EthLib, up to Glamsterdam, its last fork.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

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

/-- A byte of a word is the byte that the BYTE opcode takes. -/
theorem byteAtOrZero_wordBytes_getByte (v : U256) {i : Nat} (hi : i < 32) :
    EthLib.Base.byteAtOrZero (wordBytes v) i =
      UInt8.ofNat (getByte (BitVec.ofNat 256 i) v).toNat := by
  rw [byteAtOrZero_wordBytes v hi, toNat_getByte _ _ (by simp; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 256 by omega), Nat.mul_comm, Nat.pow_mul]
  exact (UInt8.ofNat_mod_size (x := BitVec.toNat v / 256 ^ (31 - i))).symm

/-- The first two bytes of a word, reversed, are the bytes that the two MSTORE8 write. -/
theorem sweep_bytes (v : U256) :
    (⟨((wordBytes v).extract 0 2).data.reverse⟩ : ByteArray) =
      ⟨#[UInt8.ofNat (getByte 1#256 v).toNat, UInt8.ofNat (getByte 0#256 v).toNat]⟩ := by
  refine EthLib.Base.eq_of_byteAtOrZero (by simp [size_wordBytes]) fun i => ?_
  rw [EthLib.Base.byteAtOrZero_eq_getD, EthLib.Base.byteAtOrZero_eq_getD]
  have h0 := byteAtOrZero_wordBytes_getByte v (i := 0) (by decide)
  have h1 := byteAtOrZero_wordBytes_getByte v (i := 1) (by decide)
  rw [EthLib.Base.byteAtOrZero_of_lt (by simp [size_wordBytes])] at h0 h1
  rcases i with _ | _ | i <;> simp [Array.getD_eq_getD_getElem?, size_wordBytes]
  · exact h1
  · exact h0

/-- The seven writes of one run leave the record after the bytes before it. -/
theorem holds_record
    {M M₁ M₂ M₃ M₄ M₅ M₆ M₇ pre : ByteArray} {off e₁ e₂ e₃ e₄ e₅ e₆ e₇ : Nat}
    {v₀ v₁ v₂ v₃ v₄ : U256} {b₀ b₁ : UInt8}
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 149) ⟨#[b₀]⟩)
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 148) ⟨#[b₁]⟩)
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 20) (wordBytes v₁))
    (hM₅ : M₅ = memoryWrite (memoryExtend M₄ e₅) (off + 52) (wordBytes v₂))
    (hM₆ : M₆ = memoryWrite (memoryExtend M₅ e₆) (off + 84) (wordBytes v₃))
    (hM₇ : M₇ = memoryWrite (memoryExtend M₆ e₇) (off + 116) (wordBytes v₄))
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 150 ≤ M₁.size + e₂)
    (h₃ : off + 149 ≤ M₂.size + e₃) (h₄ : off + 52 ≤ M₃.size + e₄)
    (h₅ : off + 84 ≤ M₄.size + e₅) (h₆ : off + 116 ≤ M₅.size + e₆)
    (h₇ : off + 148 ≤ M₆.size + e₇) :
    Holds M₇ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      wordBytes v₃ ++ wordBytes v₄ ++ ⟨#[b₁, b₀]⟩)) := by
  have s := size_wordBytes
  have s1 : ∀ b : UInt8, (⟨#[b]⟩ : ByteArray).size = 1 := fun _ => rfl
  have sA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  -- Each write lies inside memory after its growth.
  have w₂ : off + 149 + (⟨#[b₀]⟩ : ByteArray).size ≤ M₁.size + e₂ := by rw [s1]; omega
  have w₃ : off + 148 + (⟨#[b₁]⟩ : ByteArray).size ≤ M₂.size + e₃ := by rw [s1]; omega
  have w₄ : off + 20 + (wordBytes v₁).size ≤ M₃.size + e₄ := by rw [s]; omega
  have w₅ : off + 52 + (wordBytes v₂).size ≤ M₄.size + e₅ := by rw [s]; omega
  have w₆ : off + 84 + (wordBytes v₃).size ≤ M₅.size + e₆ := by rw [s]; omega
  have w₇ : off + 116 + (wordBytes v₄).size ≤ M₆.size + e₇ := by rw [s]; omega
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; omega
  -- The bytes before the record lie before every write.
  have P := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_keep (hM₄ ▸ holds_keep
    (hM₃ ▸ holds_keep (hM₂ ▸ holds_keep (hM₁ ▸ holds_keep hpre w₁ (.inl (by omega))) w₂
    (.inl (by omega))) w₃ (.inl (by omega))) w₄ (.inl (by omega))) w₅ (.inl (by omega))) w₆
    (.inl (by omega))) w₇ (.inl (by omega))
  -- The address, then each word, is kept by the writes after it, which miss it.
  have A := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_keep (hM₄ ▸ holds_keep
    (hM₃ ▸ holds_keep (hM₂ ▸ holds_keep (hM₁ ▸ holds_address (v := v₀) h₁) w₂
    (.inl (by omega))) w₃ (.inl (by omega))) w₄ (.inl (by omega))) w₅ (.inl (by omega))) w₆
    (.inl (by omega))) w₇ (.inl (by omega))
  have B₁ := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_keep (hM₄ ▸ holds_extend_write w₄)
    w₅ (.inl (by rw [s]; omega))) w₆ (.inl (by rw [s]; omega))) w₇ (.inl (by rw [s]; omega))
  have B₂ := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_extend_write w₅)
    w₆ (.inl (by rw [s]; omega))) w₇ (.inl (by rw [s]; omega))
  have B₃ := hM₇ ▸ holds_keep (hM₆ ▸ holds_extend_write w₆) w₇ (.inl (by rw [s]; omega))
  have B₄ := hM₇ ▸ holds_extend_write w₇
  have C₁ := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_keep (hM₄ ▸ holds_keep
    (hM₃ ▸ holds_extend_write w₃) w₄ (.inr (by rw [s]; omega))) w₅ (.inr (by rw [s]; omega)))
    w₆ (.inr (by rw [s]; omega))) w₇ (.inr (by rw [s]; omega))
  have C₀ := hM₇ ▸ holds_keep (hM₆ ▸ holds_keep (hM₅ ▸ holds_keep (hM₄ ▸ holds_keep
    (hM₃ ▸ holds_keep (hM₂ ▸ holds_extend_write w₂) w₃ (.inr (by rw [s1]; omega)))
    w₄ (.inr (by rw [s]; omega))) w₅ (.inr (by rw [s]; omega)))
    w₆ (.inr (by rw [s]; omega))) w₇ (.inr (by rw [s]; omega))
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
  have R₄ := R₃.append (by
    simp only [ByteArray.size_append, sA, s, Nat.reduceAdd]
    exact B₄)
  have R₅ := R₄.append (by
    simp only [ByteArray.size_append, sA, s, Nat.reduceAdd]
    exact C₁)
  have R₆ := R₅.append (by
    simp only [ByteArray.size_append, sA, s, s1, Nat.reduceAdd]
    exact C₀)
  rw [show (⟨#[b₁, b₀]⟩ : ByteArray) = ⟨#[b₁]⟩ ++ ⟨#[b₀]⟩ by apply ByteArray.ext; simp,
    ← ByteArray.append_assoc]
  exact R₆

/-- A validator record is the address, four whole words and two sweep bytes. -/
theorem validatorRecord_eq (read : U256 → U256) (index : U256) :
    validatorRecord read index =
      (wordBytes (read (4 + 5 * index))).extract 12 32 ++ wordBytes (read (4 + 5 * index + 1)) ++
        wordBytes (read (4 + 5 * index + 2)) ++ wordBytes (read (4 + 5 * index + 3)) ++
        wordBytes (read (4 + 5 * index + 4)) ++
        ⟨#[UInt8.ofNat (getByte 1#256 (read (4 + 5 * index))).toNat,
          UInt8.ofNat (getByte 0#256 (read (4 + 5 * index))).toNat]⟩ := by
  simp only [validatorRecord]
  rw [sweep_bytes]
  -- The third word is its first 16 bytes, then its last 16.
  have e : (wordBytes (read (4 + 5 * index + 2))).extract 0 16 ++
      (wordBytes (read (4 + 5 * index + 2))).extract 16 32 =
        wordBytes (read (4 + 5 * index + 2)) := by
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (by decide), Nat.max_eq_right (by decide)]
    rw [show 32 = (wordBytes (read (4 + 5 * index + 2))).size from (size_wordBytes _).symm]
    exact ByteArray.extract_zero_size
  conv => rhs; rw [← e]
  simp only [ByteArray.append_assoc]

/-- The gas of one run of the loop: the opcodes, five reads, and the growth of memory. -/
def RUN_GAS : Nat := 10829

/-- What memory holds after `k` records: the records, in whole words, at most one word more. -/
def Mem (read : U256 → U256) (k : Nat) (M : ByteArray) : Prop :=
  Holds M 0 (taken validatorRecord read k) ∧ M.size % 32 = 0 ∧ M.size < 150 * k + 32

/-- A validator record has 150 bytes. -/
theorem size_validatorRecord (read : U256 → U256) (index : U256) :
    (validatorRecord read index).size = 150 := by
  rw [validatorRecord_eq]
  simp only [ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  rfl

/-- One run of the loop, up to the end of its second write. -/
private theorem body_head
    {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ 1024)
    (hread : storageOf S message.currentTarget = read) (hM : Mem read k M)
    (hg : 2324 ≤ g)
    (next : ∀ (off sl : U256) (M₁ M₂ M₃ : ByteArray) (e₁ e₂ e₃ g' : Nat) (S' : TransactionState)
      (ss' : Substate), off.toNat = 150 * k → sl = 4 + 5 * (read 2 + BitVec.ofNat 256 k) →
      M₁ = memoryWrite (memoryExtend M e₁) (150 * k) (wordBytes (bitwiseShl 96#256 (read sl))) →
      M₂ = memoryWrite (memoryExtend M₁ e₂) (150 * k + 149)
        ⟨#[UInt8.ofNat (getByte 0 (read sl)).toNat]⟩ →
      M₃ = memoryWrite (memoryExtend M₂ e₃) (150 * k + 148)
        ⟨#[UInt8.ofNat (getByte 1 (read sl)).toNat]⟩ →
      150 * k + 32 ≤ M.size + e₁ → 150 * k + 150 ≤ M₁.size + e₂ →
      150 * k + 149 ≤ M₂.size + e₃ →
      150 * k + 150 ≤ M₃.size → M₃.size < 150 * k + 182 → M₃.size % 32 = 0 →
      storageOf S' message.currentTarget = read → WritesStorage message.currentTarget read S S' →
      ss'.logs = ss.logs → g ≤ g' + 2324 →
      Spec fork (At CODE message 421 [off, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
        M₃ g' S' ss' returnData) Q) :
    Spec fork (At CODE message Layout.accumLoop
      [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 150#256 (BitVec.ofNat 256 k)).toNat = 150 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 5#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 5 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    rw [BitVec.add_comm (BitVec.ofNat 256 k)]
    rfl
  have hMk := hM.1.1
  rw [Nat.zero_add, size_taken size_validatorRecord] at hMk
  have hM2 := hM.2.2
  simp only [Layout.accumLoop]
  iterate 17 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  rw [hsl]
  generalize hgo : mul 150#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 5 * (read 2 + BitVec.ofNat 256 k) = sl
  -- The first slot: the caller and the sweep threshold.
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine mstore_wide (d := 1) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hM.2.1 hoff (by omega) (by omega) (by omega)
    fun M₁ e₁ g₁ hM₁ hf₁ hs₁ hm₁ hg₁ => ?_
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h149 : (add 149#256 off).toNat = 150 * k + 149 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore8_wide (d := 4) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₁ h149 (by omega) (by omega) (by omega)
    fun M₂ e₂ g₂ hM₂ hf₂ hs₂ hm₂ hg₂ => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h148 : (add 148#256 off).toNat = 150 * k + 148 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore8_wide (d := 0) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₂ h148 (by omega) (by omega) (by omega)
    fun M₃ e₃ g₃ hM₃ hf₃ hs₃ hm₃ hg₃ => ?_
  rw [hread] at hM₁ hM₂ hM₃
  exact next off sl M₁ M₂ M₃ e₁ e₂ e₃ g₃ _ ss0 hoff hsl'.symm hM₁ hM₂ hM₃ hf₁ hf₂ hf₃
    (by omega) (by omega) hm₃ (by rw [storageOf_recordStorageRead, hread])
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩ hl0 (by omega)

/-- One run of the loop, from its fourth write to the end of its fifth. -/
private theorem body_words
    {read : U256 → U256} {S : TransactionState} {ss : Substate} {off sl : U256}
    {M₃ : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ 1024)
    (hread : storageOf S message.currentTarget = read) (hoff : off.toNat = 150 * k)
    (hlo : 150 * k + 150 ≤ M₃.size) (hm : M₃.size % 32 = 0)
    (hg : 4250 ≤ g)
    (next : ∀ (M₄ M₅ : ByteArray) (e₄ e₅ g' : Nat) (S' : TransactionState) (ss' : Substate),
      M₄ = memoryWrite (memoryExtend M₃ e₄) (150 * k + 20) (wordBytes (read (add 1#256 sl))) →
      M₅ = memoryWrite (memoryExtend M₄ e₅) (150 * k + 52) (wordBytes (read (add 2#256 sl))) →
      150 * k + 52 ≤ M₃.size + e₄ → 150 * k + 84 ≤ M₄.size + e₅ →
      M₅.size = M₃.size → storageOf S' message.currentTarget = read →
      WritesStorage message.currentTarget read S S' → ss'.logs = ss.logs → g ≤ g' + 4250 →
      Spec fork (At CODE message 444 [add 32#256 (add 32#256 (add 20#256 off)), sl,
        BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail] M₅ g' S' ss' returnData) Q) :
    Spec fork (At CODE message 421 [off, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M₃ g S ss returnData) Q := by
  -- The second slot: the first 32 bytes of the key.
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g4 ss4 hg4 hl4 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h20 : (add 20#256 off).toNat = 150 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  refine mstore_wide (d := 0) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm h20 (by omega) (by omega) (by omega)
    fun M₄ e₄ g₅ hM₄ hf₄ hs₄ hm₄ hg₅ => ?_
  -- The third slot: the end of the key and the start of the PQ data.
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g6 ss6 hg6 hl6 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h52 : (add 32#256 (add 20#256 off)).toNat = 150 * k + 52 :=
    toNat_add_ofNat_of_lt h20 (by omega)
  refine mstore_wide (d := 0) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₄ h52 (by omega) (by omega) (by omega)
    fun M₅ e₅ g₇ hM₅ hf₅ hs₅ hm₅ hg₇ => ?_
  iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  simp only [storageOf_recordStorageRead, hread] at hM₄ hM₅
  exact next M₄ M₅ e₄ e₅ _ _ ss6 hM₄ hM₅ hf₄ hf₅ (by omega)
    (by simp only [storageOf_recordStorageRead, hread])
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩ (hl6.trans hl4) (by omega)

/-- One run of the loop, from its third write back to the head of the loop. -/
private theorem body_last
    {read : U256 → U256} {S : TransactionState} {ss : Substate} {o sl : U256}
    {M₅ : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork) (hk : k < c) (hc : c ≤ 1024)
    (hread : storageOf S message.currentTarget = read) (ho : o.toNat = 150 * k + 84)
    (hlo : 150 * k + 150 ≤ M₅.size) (hm : M₅.size % 32 = 0)
    (hg : 4255 ≤ g)
    (next : ∀ (M₆ M₇ : ByteArray) (e₆ e₇ g' : Nat) (S' : TransactionState) (ss' : Substate),
      M₆ = memoryWrite (memoryExtend M₅ e₆) (150 * k + 84) (wordBytes (read (add 3#256 sl))) →
      M₇ = memoryWrite (memoryExtend M₆ e₇) (150 * k + 116) (wordBytes (read (add 4#256 sl))) →
      150 * k + 116 ≤ M₅.size + e₆ → 150 * k + 148 ≤ M₆.size + e₇ →
      M₇.size = M₅.size → WritesStorage message.currentTarget read S S' → ss'.logs = ss.logs →
      g ≤ g' + 4255 →
      Spec fork (At CODE message Layout.accumLoop
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M₇ g' S' ss' returnData) Q) :
    Spec fork (At CODE message 444 [o, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M₅ g S ss returnData) Q := by
  -- The fourth slot.
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g8 ss8 hg8 hl8 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine mstore_wide (d := 0) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm ho (by omega) (by omega) (by omega)
    fun M₆ e₆ g₉ hM₆ hf₆ hs₆ hm₆ hg₉ => ?_
  -- The fifth slot: the end of the PQ data.
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g10 ss10 hg10 hl10 => ?_
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have h116 : (add 32#256 o).toNat = 150 * k + 116 := toNat_add_ofNat_of_lt ho (by omega)
  refine mstore_wide (d := 0) (W := 4800) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hm₆ h116 (by omega) (by omega) (by omega)
    fun M₇ e₇ g₁₁ hM₇ hf₇ hs₇ hm₇ hg₁₁ => ?_
  -- The count grows by one, and the loop goes back to its head.
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  simp only [storageOf_recordStorageRead, hread] at hM₆ hM₇
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M₆ M₇ e₆ e₇ _ _ ss10 hM₆ hM₇ hf₆ hf₇ (by omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (hl10.trans hl8) (by omega))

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
    fun off sl M₁ M₂ M₃ e₁ e₂ e₃ g₃ S₃ ss₃ hoff hsl hM₁ hM₂ hM₃ hf₁ hf₂ hf₃ hlo hhi hm hr₃ hw₃
      hl₃ hg₃ => ?_
  refine body_words hfork hk hc hr₃ hoff hlo hm (by omega)
    fun M₄ M₅ e₄ e₅ g₅ S₅ ss₅ hM₄ hM₅ hf₄ hf₅ hs₅ hr₅ hw₅ hl₅ hg₅ => ?_
  have h84 : (add 32#256 (add 32#256 (add 20#256 off))).toNat = 150 * k + 84 :=
    toNat_add_ofNat_of_lt (toNat_add_ofNat_of_lt (toNat_add_ofNat_of_lt hoff (by omega))
      (by omega)) (by omega)
  refine body_last hfork hk hc hr₅ h84 (by omega) (by omega) (by omega)
    fun M₆ M₇ e₆ e₇ g₇ S₇ ss₇ hM₆ hM₇ hf₆ hf₇ hs₇ hw₇ hl₇ hg₇ => ?_
  have hpre := hM.1
  have hR := holds_record hpre (by rw [size_taken size_validatorRecord]) hM₁ hM₂ hM₃ hM₄ hM₅
    hM₆ hM₇ hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇
  refine next M₇ S₇ g₇ ss₇ ⟨?_, by omega, by omega⟩ (hw₃.trans (hw₅.trans hw₇))
    (hl₇.trans (hl₅.trans hl₃)) (by omega)
  rw [taken_succ, validatorRecord_eq, ← hsl]
  have e : ∀ j : U256, add j sl = sl + j := fun j => BitVec.add_comm _ _
  rw [e, e, e, e] at hR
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
    (hM : 150 * c ≤ M.size) (hc : c ≤ 1024)
    (hg : 25014 * storageGasScale fork ≤ g) :
    Spec fork (At CODE message (Layout.updateHead + 29) [BitVec.ofNat 256 c] M g S ss returnData)
      fun evm => evm.error = none ∧ evm.output = memoryReadBytes M 0 (150 * c) ∧
        WritesStorage message.currentTarget (setSlot (storageOf S message.currentTarget) 0 0) S
          evm.state ∧ evm.substate.logs = ss.logs := by
  have hscale := one_le_storageGasScale fork
  simp only [Layout.updateHead, Nat.reduceAdd]
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc (by omega)
    fun S₁ hw₁ _ g₁ ss₁ hg₁ hl₁ => ?_
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hsz : (mul 150#256 (BitVec.ofNat 256 c)).toNat = 150 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256)]
    omega
  have hle : extendMemory M.size [((0 : U256), mul 150#256 (BitVec.ofNat 256 c))] = ⟨0, 0⟩ :=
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
        evm.output = taken validatorRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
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
  rw [Nat.zero_add, size_taken size_validatorRecord] at hMs
  -- The inhibitor is cleared, and the records are returned.
  refine Spec.consequence (deq_end hfork hstatic hacc'' hMs hc (by omega)) (fun _ h => h)
    fun evm ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, ?_, by rw [h4, hl'', hl']⟩
  · rw [h2]
    have := hM'.1.2
    rwa [size_taken size_validatorRecord] at this
  · rw [funext hw''.1] at h3
    exact hw'.trans (hw''.trans h3)

/-- From the read of the queue, the code takes the requests and stops. -/
private theorem deq_start {S : TransactionState} {ss : Substate} {g : Nat} {r : U256 → U256}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hr : storageOf S message.currentTarget = r) (hb : QueueBounded r)
    (hg : 4300 + RUN_GAS * MAX_REQUESTS_PER_BLOCK + 75014 * storageGasScale fork ≤ g) :
    Spec fork (At CODE message 352 [] .empty g S ss returnData)
      fun evm => evm.error = none ∧
        evm.output = taken validatorRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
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
      evm.output = taken validatorRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
      WritesStorage message.currentTarget
        (setSlot (afterHead r (numDequeued MAX_REQUESTS_PER_BLOCK r)) 0 0)
        ((S.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)
          ).recordStorageRead message.currentTarget (U256.toBeBytes 2#256)) evm.state ∧
      evm.substate.logs = ss₂.logs) → (evm.error = none ∧
      evm.output = taken validatorRecord r (numDequeued MAX_REQUESTS_PER_BLOCK r) ∧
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
    -- The loop takes at most 10,829 gas per record, so 11,088,896 for 1,024 records.
    -- The start, the head, the end and the loop exit take at most 4,337 more.
    -- Storage access adds at most 75,014 times the storage factor of the fork.
    (hgas : 4337 + 10829 * 1024 + 75014 * storageGasScale fork ≤ gas) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- The frame stops with no error.
      evm.error = none ∧
      -- With no input, it returns the records of 150 bytes; with one, nothing.
      evm.output = systemCallOutput MAX_REQUESTS_PER_BLOCK validatorRecord message.calldata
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

/-- The validator contract address is not a precompile. -/
theorem addedAt_VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS :
    Precompiles.addedAt VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toU256.toNat =
      none := by
  rw [VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- From Shapella, the system call of a block to the contract takes its requests. -/
theorem systemCall_validator
    -- The environment and the state of the block, and the data of the call.
    {env : BlockEnvironment fork} {block : EthLib.Execution.State.BlockState} {data : ByteArray}
    -- The code uses PUSH0, which Shapella brings; a system call needs Paris, which is earlier.
    (hfork : .shapella ≤ fork)
    -- The account at the contract address holds the runtime code.
    (hcode : (TransactionState.ofBlock block).getAccountCode
        VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok CODE)
    -- With no data, the head of the queue is not past its tail.
    -- It holds from deployment, where the storage is zero.
    -- Every system call keeps it.
    -- Every added request keeps it while its slots stay below `2^256`.
    (hbounded : data.size = 0 →
      QueueBounded (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
    -- The data has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256) :
    -- The call succeeds, with no error.
    ∃ out, EthLib.Execution.Blocks.systemCall env block
        VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      out.error = none ∧
      -- It returns the records with no data, and nothing with data.
      out.returnData = systemCallOutput MAX_REQUESTS_PER_BLOCK validatorRecord data
        (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
      -- The contract holds the storage after the call; other storage, accounts and codes stay.
      WritesStorage VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (afterSystemCall MAX_REQUESTS_PER_BLOCK data
          (storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
        (.ofBlock block) out.postState :=
  systemCall_of_writesStorage (P := fun r => data.size = 0 → QueueBounded r) _ _
    (Nat.le_trans (by decide) hfork) (fun _ => supportedCode_CODE) hcode
    (by simp [CODE, CODE_SIZE, NatCode.size_ofNat])
    addedAt_VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS delegatedAddress_CODE hbounded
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

end PqRegistrationsFv.Validator
