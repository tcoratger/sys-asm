module

public import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueTail

/-!
# Shared steps of the dequeue loops

- MSTORE and MSTORE8 steps whose growth of memory is bounded by a fixed number of words.
- The loop over the requests, with the logs kept.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-- Growing memory by at most `d` words, below `W` words, costs at most this. -/
theorem memoryGasCost_grow {s s' W d : Nat} (hmod : s % 32 = 0) (hmod' : s' % 32 = 0)
    (hle : s ≤ s') (hd : s' ≤ s + 32 * d) (hW : s' ≤ 32 * W) :
    memoryGasCost s' ≤ memoryGasCost s + (3 * d + 2 * W * d / 512 + 1) := by
  rw [memoryGasCost_eq, memoryGasCost_eq, wordCount_eq, wordCount_eq]
  have ha : (s + 31) / 32 = s / 32 := by omega
  have hb : (s' + 31) / 32 = s' / 32 := by omega
  rw [ha, hb]
  obtain ⟨e, he⟩ : ∃ e, s' / 32 = s / 32 + e := ⟨s' / 32 - s / 32, by omega⟩
  have hed : e ≤ d := by omega
  have hab : 2 * (s / 32) + e ≤ 2 * W := by omega
  rw [he]
  generalize s / 32 = a at hab ⊢
  have hsq : (a + e) * (a + e) = a * a + e * (2 * a + e) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
    rw [Nat.mul_comm e a]
    omega
  have hle' : e * (2 * a + e) ≤ 2 * W * d := by
    rw [Nat.mul_comm (2 * W) d]
    exact Nat.mul_le_mul hed hab
  rw [hsq]
  have h2 := Nat.div_le_div_right (c := 512) hle'
  generalize a * a = A
  generalize e * (2 * a + e) = B at h2 ⊢
  generalize 2 * W * d = C at h2 ⊢
  omega

/-- The size rounded up to whole words. -/
theorem ceil32_eq (x : Nat) : ceil32 x = (x + 31) / 32 * 32 := by
  unfold ceil32 wordCount Nat.ceilDiv WORD_BYTES
  omega

/-- The price of a growth of at most `d` words, below `W` words. -/
theorem extendMemory_cost_wide {size d W : Nat} {start length : U256} (hmod : size % 32 = 0)
    (hd : start.toNat + length.toNat ≤ size + 32 * d)
    (hW : start.toNat + length.toNat ≤ 32 * W) :
    (extendMemory size [(start, length)]).cost ≤ 3 * d + 2 * W * d / 512 + 1 := by
  by_cases hz : length = 0
  · rw [hz, extendMemory_of_length_eq_zero]
    exact Nat.zero_le _
  by_cases h : size < start.toNat + length.toNat
  · rw [extendMemory_of_lt hmod hz h]
    have h1 := le_ceil32 (start.toNat + length.toNat)
    have h2 := ceil32_le (value := start.toNat + length.toNat) (bound := size + 32 * d)
      (by omega) hd
    have h3 := ceil32_le (value := start.toNat + length.toNat) (bound := 32 * W) (by omega) hW
    have := memoryGasCost_grow hmod (ceil32_mod _) (by omega) h2 h3
    simp only
    omega
  · rw [extendMemory_of_le (by omega)]
    exact Nat.zero_le _

section Writes

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

open EthLib.Execution.State (TransactionState)

/-- An MSTORE that grows memory by at most `d` words, below `W` words. -/
theorem mstore_wide {code : ByteArray} {pc t d W : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52) (hmod : M.size % 32 = 0)
    (ht : start.toNat = t) (hd : t + 32 ≤ M.size + 32 * d) (hW : t + 32 ≤ 32 * W)
    (hgas : 3 + (3 * d + 2 * W * d / 512 + 1) ≤ gas)
    (next : ∀ M' e g', M' = memoryWrite (memoryExtend M e) t (wordBytes value) →
      t + 32 ≤ M.size + e →
      M'.size = max M.size ((t + 63) / 32 * 32) →
      M'.size % 32 = 0 →
      gas ≤ g' + (3 + (3 * d + 2 * W * d / 512 + 1)) →
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have h32 : (32 : U256).toNat = 32 := rfl
  have hcost := extendMemory_cost_wide (size := M.size) (d := d) (W := W) (start := start)
    (length := 32) hmod
    (by omega) (by omega)
  refine Triple.seq (mstore hlt hbyte (by omega)) ?_
  have hsz := size_memoryExtend_extendMemory (memory := M) (start := start)
    (length := 32) hmod
    (by decide)
  rw [size_memoryExtend] at hsz
  have hl := le_ceil32 (start.toNat + (32 : U256).toNat)
  rw [ht]
  have hfit : t + 32 ≤ M.size + (extendMemory M.size [(start, 32)]).expandBy := by
    rw [hsz, ← ht]
    omega
  have hs := size_memoryWrite
    (memory := memoryExtend M (extendMemory M.size [(start, 32)]).expandBy) (start := t)
    (value := wordBytes value) (by rw [size_memoryExtend, size_wordBytes]; exact hfit)
  rw [size_memoryExtend] at hs
  refine next _ _ _ rfl hfit (by rw [hs, hsz, ht, h32, ceil32_eq]) ?_ (by omega)
  rw [hs, hsz]
  have := ceil32_mod (start.toNat + (32 : U256).toNat)
  omega

/-- An MSTORE8 that grows memory by at most `d` words, below `W` words. -/
theorem mstore8_wide {code : ByteArray} {pc t d W : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x53) (hmod : M.size % 32 = 0)
    (ht : start.toNat = t) (hd : t + 1 ≤ M.size + 32 * d) (hW : t + 1 ≤ 32 * W)
    (hgas : 3 + (3 * d + 2 * W * d / 512 + 1) ≤ gas)
    (next : ∀ M' e g', M' = memoryWrite (memoryExtend M e) t ⟨#[UInt8.ofNat value.toNat]⟩ →
      t + 1 ≤ M.size + e →
      M'.size = max M.size ((t + 32) / 32 * 32) →
      M'.size % 32 = 0 →
      gas ≤ g' + (3 + (3 * d + 2 * W * d / 512 + 1)) →
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have h1 : (1 : U256).toNat = 1 := rfl
  have hcost := extendMemory_cost_wide (size := M.size) (d := d) (W := W) (start := start)
    (length := 1) hmod
    (by omega) (by omega)
  refine Triple.seq (mstore8 hlt hbyte (by omega)) ?_
  have hsz := size_memoryExtend_extendMemory (memory := M) (start := start)
    (length := 1) hmod
    (by decide)
  rw [size_memoryExtend] at hsz
  have hl := le_ceil32 (start.toNat + (1 : U256).toNat)
  rw [ht]
  have hfit : t + 1 ≤ M.size + (extendMemory M.size [(start, 1)]).expandBy := by
    rw [hsz, ← ht]
    omega
  have hs := size_memoryWrite
    (memory := memoryExtend M (extendMemory M.size [(start, 1)]).expandBy) (start := t)
    (value := (⟨#[UInt8.ofNat value.toNat]⟩ : ByteArray)) (by rw [size_memoryExtend]; exact hfit)
  rw [size_memoryExtend] at hs
  refine next _ _ _ rfl hfit (by rw [hs, hsz, ht, h1, ceil32_eq]) ?_ (by omega)
  rw [hs, hsz]
  have := ceil32_mod (start.toNat + (1 : U256).toNat)
  omega

end Writes

/-- A write that misses a range keeps what memory holds there. -/
theorem holds_keep {M bytes value : ByteArray} {s t e : Nat} (h : Holds M s bytes)
    (hfit : t + value.size ≤ M.size + e) (hd : s + bytes.size ≤ t ∨ t + value.size ≤ s) :
    Holds (memoryWrite (memoryExtend M e) t value) s bytes :=
  (h.memoryExtend e).memoryWrite_of_disjoint (by rw [size_memoryExtend]; exact hfit) hd

/-- An MSTORE of a word shifted left by 96 bits holds its last 20 bytes. -/
theorem holds_address {M : ByteArray} {v : U256} {off e : Nat} (hfit : off + 32 ≤ M.size + e) :
    Holds (memoryWrite (memoryExtend M e) off (wordBytes (bitwiseShl 96#256 v))) off
      ((wordBytes v).extract 12 32) := by
  have s := size_wordBytes
  have w : off + (wordBytes (bitwiseShl 96#256 v)).size ≤ M.size + e := by rw [s]; exact hfit
  have hw := holds_extend_write w
  have hfit' : off + ((wordBytes v).extract 12 32).size ≤
      (memoryWrite (memoryExtend M e) off (wordBytes (bitwiseShl 96#256 v))).size := by
    have := hw.1
    simp only [s, ByteArray.size_extract] at this ⊢
    omega
  refine Holds.of_byteAtOrZero hfit' fun i hi => ?_
  simp only [ByteArray.size_extract, s] at hi
  rw [hw.byteAtOrZero_eq (by rw [s]; omega),
    EthLib.Execution.Blocks.RequestQueue.byteAtOrZero_wordBytes_shl v (by omega),
    EthLib.Base.byteAtOrZero_extract, s, ite_eq_left (by omega)]

section Loop

open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (deqGas)

/-- The loop of a dequeue writes one record per run, and adds no log. -/
theorem deq_loop
    {fork : Fork} {code : ByteArray} {message : Message fork} {returnData : ByteArray}
    {head exit c : Nat} {read : U256 → U256} {r2 tail : U256} {Q : Evm fork Nat → Prop}
    (cost : Nat) (Mem : Nat → ByteArray → Prop)
    (leave : ∀ {M : ByteArray} {g : Nat} {S : TransactionState} {ss : Substate}
      {Q' : Evm fork Nat → Prop}, 30 ≤ g →
      (∀ g', g ≤ g' + 30 → Spec fork (At code message exit
        [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q') →
      Spec fork (At code message head [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g S
        ss returnData) Q')
    (body : ∀ {k : Nat} {M : ByteArray} {g : Nat} {S : TransactionState} {ss : Substate}
      {Q' : Evm fork Nat → Prop}, k < c → storageOf S message.currentTarget = read →
      Mem k M → cost ≤ g →
      (∀ M' S' g' ss', Mem (k + 1) M' → WritesStorage message.currentTarget read S S' →
        ss'.logs = ss.logs → g ≤ g' + cost →
        Spec fork (At code message head
          [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, r2, tail] M' g' S' ss' returnData) Q') →
      Spec fork (At code message head [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S
        ss returnData) Q')
    (n : Nat) :
    ∀ {S : TransactionState} {ss : Substate} {M : ByteArray} {g k : Nat},
    k + n = c → storageOf S message.currentTarget = read → Mem k M → deqGas cost n ≤ g →
    (∀ M' S' g' ss', Mem c M' → WritesStorage message.currentTarget read S S' →
      ss'.logs = ss.logs → g ≤ g' + deqGas cost n →
      Spec fork (At code message exit [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M' g'
        S' ss' returnData) Q) →
    Spec fork (At code message head [BitVec.ofNat 256 k, BitVec.ofNat 256 c, r2, tail] M g S ss
      returnData) Q := by
  induction n with
  | zero =>
    intro S ss M g k hk hread hM hg next
    rw [Nat.add_zero] at hk
    subst hk
    simp only [deqGas] at hg next
    exact leave hg fun g' hg' => next M S g' ss hM (hread ▸ WritesStorage.refl _ _) rfl hg'
  | succ n ih =>
    intro S ss M g k hk hread hM hg next
    simp only [deqGas] at hg next
    refine body (by omega) hread hM (by omega) fun M₁ S₁ g₁ ss₁ hM₁ hw₁ hl₁ hg₁ =>
      ih (by omega) (funext hw₁.1) hM₁ (by omega) fun M' S' g' ss' hM' hw' hl' hg' =>
        next M' S' g' ss' hM' (WritesStorage.trans hw₁ hw') (hl'.trans hl₁)
          (Nat.le_trans hg₁ (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hg' _))

end Loop

end PqRegistrationsFv
