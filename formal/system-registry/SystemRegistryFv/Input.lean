module

public import SystemRegistryFv.Spec

/-!
# What the opcodes of the contract read from the input

- The code compares words, and the specification compares bytes, sizes and numbers.
- Each lemma here turns one comparison of the code into the one of the specification.
-/

@[expose] public section

namespace SystemRegistryFv.Input

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-- A read inside the data takes its bytes. -/
theorem read_eq_extract {data : ByteArray} {start size : Nat} (h : start + size ≤ data.size) :
    (⟨(bufferRead data start size).toArray⟩ : ByteArray) = data.extract start (start + size) := by
  rw [← bufferBytes_eq]
  refine EthLib.Base.eq_of_byteAtOrZero (by simp [size_bufferBytes]; omega) fun j => ?_
  rw [byteAtOrZero_bufferBytes, EthLib.Base.byteAtOrZero_extract]
  by_cases hj : j < size
  · simp [hj, show start + j < min (start + size) data.size by omega]
  · simp [hj, show ¬start + j < min (start + size) data.size by omega]

/-- The word that the code compares with the selectors: the first word, shifted right by 224. -/
abbrev selectorWord (input : ByteArray) : U256 := bitwiseShr 224#256 (loadWord input 0 32)

/-- The word of the selector holds the number of the first four bytes. -/
theorem toNat_selectorWord (input : ByteArray) :
    (selectorWord input).toNat = EthLib.Base.ByteOrder.ofBE (bufferRead input 0 4) := by
  have split : bufferRead input 0 32 = bufferRead input 0 4 ++ bufferRead input 4 28 :=
    bufferRead_add _ _ 4 28
  have low := EthLib.Base.ByteOrder.ofBE_lt (bufferRead input 4 28)
  have high := EthLib.Base.ByteOrder.ofBE_lt (bufferRead input 0 4)
  rw [bufferRead_length] at low high
  have shift : (224#256).toNat = 224 := by decide
  unfold selectorWord bitwiseShr loadWord
  rw [shift, ite_eq_left (by decide)]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, split,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length, Nat.shiftRight_eq_div_pow]
  omega

/-- On an input of four bytes or more, the word is a selector exactly when the bytes are. -/
theorem selectorWord_eq_iff {input selector : ByteArray} (hsize : 4 ≤ input.size)
    (hselector : selector.size = 4) :
    selectorWord input = BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE selector.data.toList) ↔
      input.extract 0 4 = selector := by
  have hread : (input.extract 0 4).data.toList = bufferRead input 0 4 := by
    rw [← read_eq_extract (start := 0) (size := 4) (by omega)]
  have hlt := EthLib.Base.ByteOrder.ofBE_lt selector.data.toList
  have hlen : selector.data.toList.length = 4 := by simpa using hselector
  rw [hlen] at hlt
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [toNat_selectorWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hread] at h'
    have hinj := EthLib.Base.ByteOrder.ofBE_inj (by
      rw [hread, bufferRead_length, hlen]) h'
    exact ByteArray.ext (Array.ext' hinj)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [toNat_selectorWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hread, h]

/-- The code compares the size of the input by XOR, which is 0 exactly at the size. -/
theorem xor_size {input : ByteArray} {size : Nat} (hsize : size < 2 ^ 256)
    (hinput : input.size < 2 ^ 256) :
    bitwiseXor (BitVec.ofNat 256 size) (BitVec.ofNat 256 input.size) = 0 ↔ input.size = size := by
  unfold bitwiseXor
  rw [show (0 : U256) = 0#256 from rfl, BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hsize, Nat.mod_eq_of_lt hinput, eq_comm] using this
  · rintro rfl
    rfl

/-- The code compares two words by XOR, which is 0 exactly when they are equal. -/
theorem xor_eq_zero {x y : U256} : bitwiseXor x y = 0 ↔ x = y := by
  unfold bitwiseXor
  exact BitVec.xor_eq_zero_iff

/-- A shift right by fewer than 256 bits is 0 exactly on the numbers below that power of two. -/
theorem shr_eq_zero {bits : Nat} (hbits : bits < 256) (x : U256) :
    bitwiseShr (BitVec.ofNat 256 bits) x = 0 ↔ x.toNat < 2 ^ bits := by
  have hb : (BitVec.ofNat 256 bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hbits (by decide))]
  unfold bitwiseShr
  rw [hb, ite_eq_left hbits]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl

/-- The word of the address of a number below `2^160` is that number. -/
theorem toU256_ofNat {word : U256} (h : word.toNat < 2 ^ 160) :
    (Address.ofNat word.toNat).toU256 = word := by
  apply BitVec.eq_of_toNat_eq
  rw [EthLib.Base.Address.toNat_toU256_ofNat, Nat.mod_eq_of_lt h]

/-- The word of the system caller is `0xff…fe`. -/
theorem toU256_SYSTEM_ADDRESS :
    SYSTEM_ADDRESS.toU256 = 0xfffffffffffffffffffffffffffffffffffffffe#256 := by
  apply BitVec.eq_of_toNat_eq
  rw [SYSTEM_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- A word is that of the system caller exactly when the address is. -/
theorem xor_caller (caller : Address) :
    bitwiseXor 0xfffffffffffffffffffffffffffffffffffffffe#256 caller.toU256 = 0 ↔
      caller = SYSTEM_ADDRESS := by
  rw [xor_eq_zero]
  constructor
  · intro h
    exact (EthLib.Base.Address.toU256_injective (toU256_SYSTEM_ADDRESS.trans h)).symm
  · rintro rfl
    exact toU256_SYSTEM_ADDRESS.symm

/-- The three selectors, as the numbers that the code pushes. -/
theorem ofBE_selectors :
    EthLib.Base.ByteOrder.ofBE GET_VALUE_SELECTOR.data.toList = 0x69843940 ∧
      EthLib.Base.ByteOrder.ofBE SET_VALUE_SELECTOR.data.toList = 0x15459db9 ∧
      EthLib.Base.ByteOrder.ofBE SET_AUTHORITY_SELECTOR.data.toList = 0xb5f0d35c := by
  decide

/-- The request of an input, by the comparisons that the code makes. -/
theorem decode_eq (input : ByteArray) :
    decode input =
      if selectorWord input = 0x69843940#256 then
        if input.size = 36 then some (.getValue (loadWord input 4 32)) else none
      else if selectorWord input = 0x15459db9#256 then
        if input.size = 68 then some (.setValue (loadWord input 4 32) (loadWord input 36 32))
        else none
      else if selectorWord input = 0xb5f0d35c#256 then
        if input.size = 68 ∧ (loadWord input 4 32).toNat < 2 ^ 160 ∧
            (loadWord input 36 32).toNat < 2 then
          some (.setAuthority (Address.ofNat (loadWord input 4 32).toNat)
            ((loadWord input 36 32).toNat = 1))
        else none
      else none := by
  obtain ⟨hget, hset, hauthority⟩ := ofBE_selectors
  by_cases hsize : 4 ≤ input.size
  · have iffGet := selectorWord_eq_iff (selector := GET_VALUE_SELECTOR) hsize rfl
    have iffSet := selectorWord_eq_iff (selector := SET_VALUE_SELECTOR) hsize rfl
    have iffAuthority := selectorWord_eq_iff (selector := SET_AUTHORITY_SELECTOR) hsize rfl
    rw [hget] at iffGet
    rw [hset] at iffSet
    rw [hauthority] at iffAuthority
    unfold decode
    simp only [← iffGet, ← iffSet, ← iffAuthority]
    -- The three selectors differ, so one comparison decides each branch.
    by_cases h1 : selectorWord input = 0x69843940#256
    · simp [h1]
    by_cases h2 : selectorWord input = 0x15459db9#256
    · simp [h2]
    by_cases h3 : selectorWord input = 0xb5f0d35c#256
    · simp [h3]
    simp [h1, h2, h3]
  · -- A shorter input has none of the sizes.
    have h36 : input.size ≠ 36 := by omega
    have h68 : input.size ≠ 68 := by omega
    simp [decode, h36, h68]

end SystemRegistryFv.Input
