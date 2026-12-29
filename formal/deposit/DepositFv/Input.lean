module

public import DepositFv.Checks
public import SystemRegistryFv.Input

/-!
# What the code reads is the request that the input encodes

- The code reads the input at fixed offsets, once it has checked its first byte and its size.
- Each read is a field of the request that the specification decodes.
- The words of its checks are zero exactly when the specification accepts the fields.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open SystemRegistryFv (Input.read_eq_extract)

variable {input : ByteArray} {role : Role}

/-- A read is the read of its first bytes, then that of the others. -/
theorem readBytes_add (input : ByteArray) (start first second : Nat) :
    readBytes input start (first + second) =
      readBytes input start first ++ readBytes input (start + first) second := by
  rw [readBytes, bufferRead_add]
  apply ByteArray.ext
  simp

/-- The read of one byte is that byte. -/
theorem readBytes_one {start : Nat} {byte : UInt8} (h : byteAtOrZero input start = byte) :
    readBytes input start 1 = ⟨#[byte]⟩ := by
  simp [readBytes, bufferRead_eq, h]

/-- The tag, then the read of what follows it, is one read from the start of the input. -/
theorem tag_append_readBytes {tag : UInt8} (h : byteAtOrZero input 0 = tag) (length : Nat) :
    ⟨#[tag]⟩ ++ readBytes input 1 length = readBytes input 0 (1 + length) := by
  rw [readBytes_add, readBytes_one h]

/-! ## The request of a tag -/

/-- The tag of a deposit of a role. -/
def depositTag : Role → UInt8
  | .validator => 0x07
  | .builder => 0x08

/-- The tag of a top-up of a role. -/
def topUpTag : Role → UInt8
  | .validator => 0x09
  | .builder => 0x0a

/-- The tag of the capacity of a role. -/
def capacityTag : Role → UInt8
  | .validator => 0x81
  | .builder => 0x82

/-- An input with the tag and the size of a deposit encodes the deposit that the code reads. -/
theorem decode_deposit (tag : byteAtOrZero input 0 = depositTag role)
    (hsize : input.size = 1 + role.configSize + 8 + PROOF_SIZE) :
    decode input = some (.deposit role (readBytes input 1 role.configSize)
      (readBytes input (1 + role.configSize) 8)
      (readBytes input (1 + role.configSize + 8) PROOF_SIZE)) := by
  simp only [readBytes]
  rw [Input.read_eq_extract (by omega), Input.read_eq_extract (by omega),
    Input.read_eq_extract (by omega)]
  have some : input.size ≠ 0 := by omega
  cases role <;> simp only [depositTag] at tag <;> simp [decode, tag, hsize]

/-- An input with the tag and the size of a top-up encodes the top-up that the code reads. -/
theorem decode_topUp (tag : byteAtOrZero input 0 = topUpTag role) (hsize : input.size = 49) :
    decode input = some (.topUp role (readBytes input 1 40) (readBytes input 41 8)) := by
  simp only [readBytes]
  rw [Input.read_eq_extract (by omega), Input.read_eq_extract (by omega)]
  cases role <;> simp only [topUpTag] at tag <;> simp [decode, tag, hsize]

/-- An input with the tag and the size of a reservation encodes what the code reads. -/
theorem decode_preregister (tag : byteAtOrZero input 0 = 0x0b)
    (hsize : input.size = 109 + PROOF_SIZE) :
    decode input =
      some (.preregister (readBytes input 1 108) (readBytes input 109 PROOF_SIZE)) := by
  simp only [readBytes]
  rw [Input.read_eq_extract (by omega), Input.read_eq_extract (by omega)]
  simp [decode, tag, hsize]

/-- An input with the tag and the size of a finalization encodes what the code reads. -/
theorem decode_finalize (tag : byteAtOrZero input 0 = 0x0c) (hsize : input.size = 117) :
    decode input = some (.finalize (readBytes input 1 108) (readBytes input 109 8)) := by
  simp only [readBytes]
  rw [Input.read_eq_extract (by omega), Input.read_eq_extract (by omega)]
  simp [decode, tag, hsize]

/-- A byte of at most 1 is 0 or 1. -/
theorem eq_zero_or_one {byte : UInt8} (h : byte.toNat ≤ 1) : byte = 0 ∨ byte = 1 := by
  rw [← UInt8.toNat_inj, ← UInt8.toNat_inj, UInt8.toNat_zero, UInt8.toNat_one]
  omega

/-- An input of two bytes with the tag of the inhibitor encodes its flag, 0 or 1. -/
theorem decode_setInhibited (tag : byteAtOrZero input 0 = 0x80) (hsize : input.size = 2)
    (flag : (byteAtOrZero input 1).toNat ≤ 1) :
    decode input = some (.setInhibited (byteAtOrZero input 1 = 1)) := by
  rcases eq_zero_or_one flag with bit | bit <;> simp [decode, tag, hsize, bit]

/-- An input of the one byte of a capacity encodes its read. -/
theorem decode_capacity (role : Role)
    (tag : byteAtOrZero input 0 = capacityTag role)
    (hsize : input.size = 1) : decode input = some (.capacity role) := by
  cases role <;> simp only [capacityTag] at tag <;> simp [decode, tag, hsize]

/-- An empty input encodes the reset of the counts. -/
theorem decode_resetCounts (hsize : input.size = 0) : decode input = some .resetCounts := by
  simp [decode, hsize]

/-- An input that encodes a request has a tag, a size and a flag of the code, or is empty. -/
theorem decode_cases {request : Request} (decoded : decode input = some request) :
    (∃ role, byteAtOrZero input 0 = depositTag role ∧
        input.size = 1 + role.configSize + 8 + PROOF_SIZE) ∨
      (∃ role, byteAtOrZero input 0 = topUpTag role ∧ input.size = 49) ∨
      (byteAtOrZero input 0 = 0x0b ∧ input.size = 109 + PROOF_SIZE) ∨
      (byteAtOrZero input 0 = 0x0c ∧ input.size = 117) ∨
      (byteAtOrZero input 0 = 0x80 ∧ input.size = 2 ∧ (byteAtOrZero input 1).toNat ≤ 1) ∨
      (∃ role, byteAtOrZero input 0 = capacityTag role ∧ input.size = 1) ∨ input.size = 0 := by
  unfold decode at decoded
  dsimp only at decoded
  by_cases h0 : input.size = 0
  · simp only [h0, or_true]
  rw [ite_eq_right h0] at decoded
  by_cases h1 : byteAtOrZero input 0 = 0x07
  · rw [ite_eq_left h1, Option.ite_none_right_eq_some] at decoded
    exact .inl ⟨.validator, h1, decoded.1⟩
  rw [ite_eq_right h1] at decoded
  by_cases h2 : byteAtOrZero input 0 = 0x08
  · rw [ite_eq_left h2, Option.ite_none_right_eq_some] at decoded
    exact .inl ⟨.builder, h2, decoded.1⟩
  rw [ite_eq_right h2] at decoded
  by_cases h3 : byteAtOrZero input 0 = 0x09
  · rw [ite_eq_left h3, Option.ite_none_right_eq_some] at decoded
    exact .inr (.inl ⟨.validator, h3, decoded.1⟩)
  rw [ite_eq_right h3] at decoded
  by_cases h4 : byteAtOrZero input 0 = 0x0a
  · rw [ite_eq_left h4, Option.ite_none_right_eq_some] at decoded
    exact .inr (.inl ⟨.builder, h4, decoded.1⟩)
  rw [ite_eq_right h4] at decoded
  split at decoded
  · rename_i h; exact .inr (.inr (.inl h))
  split at decoded
  · rename_i h; exact .inr (.inr (.inr (.inl h)))
  split at decoded
  · rename_i h; exact .inr (.inr (.inr (.inr (.inl ⟨h.1, h.2.1, by rw [h.2.2]; decide⟩))))
  split at decoded
  · rename_i h; exact .inr (.inr (.inr (.inr (.inl ⟨h.1, h.2.1, by rw [h.2.2]; decide⟩))))
  split at decoded
  · rename_i h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.validator, h⟩)))))
  split at decoded
  · rename_i h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.builder, h⟩)))))
  cases decoded

/-- Only the empty input encodes the reset of the counts. -/
theorem size_of_decode_resetCounts {data : ByteArray}
    (decoded : decode data = some .resetCounts) : data.size = 0 := by
  unfold decode at decoded
  grind

/-- An input that encodes a move of the inhibitor has its tag, two bytes and the flag. -/
theorem of_decode_setInhibited {data : ByteArray} {inhibited : Bool}
    (decoded : decode data = some (.setInhibited inhibited)) :
    byteAtOrZero data 0 = 0x80 ∧ data.size = 2 ∧
      byteAtOrZero data 1 = if inhibited then 1 else 0 := by
  unfold decode at decoded
  grind

/-! ## The fields that the checks read -/

/-- The word of the check of a payment is zero exactly when the payment is right. -/
theorem paymentError_readBytes (input : ByteArray) (amountAt : Nat) (value : U256) :
    paymentError value (amountWord input amountAt) = 0 ↔
      Paid (readBytes input amountAt 8) value := by
  have amount : amountWord input amountAt =
      BitVec.ofNat 256 (gweiOf (readBytes input amountAt 8)) := by
    rw [amountWord_eq]
    simp only [gweiOf, byteAtOrZero_bufferRead, Fin.is_lt, ite_true]
  rw [amount]
  exact paymentError_eq_zero (EthLib.Base.ByteOrder.ofLE_lt _)

/-- The word of the check of a digest is zero exactly when the digest is above 1. -/
theorem digestError_eq_zero {digest : U256} :
    isZero (greaterThan digest 1#256) = 0 ↔ OCCUPIED.toNat < digest.toNat := by
  unfold isZero greaterThan
  simp [OCCUPIED]

/-- The key of a configuration is the 40 bytes after the tag. -/
theorem keyOf_readBytes (input : ByteArray) {length : Nat} (h : 40 ≤ length) :
    keyOf (readBytes input 1 length) = readBytes input 1 40 := by
  have fits : 0 + 40 ≤ length := by omega
  exact memoryReadBytes_bufferRead input (start := 1) fits

/-- The calldata that the code writes is that of the specification. -/
theorem verifierBytes_readBytes (input : ByteArray) (role : Role) (chainId : U256)
    (proofAt : Nat) {length : Nat} (h : 40 ≤ length) :
    verifierBytes input proofAt (configDigest role chainId (readBytes input 1 length)) =
      verifierInput role chainId (readBytes input 1 length)
        (readBytes input proofAt PROOF_SIZE) := by
  rw [verifierInput, keyOf_readBytes input h]
  rfl

end DepositFv
