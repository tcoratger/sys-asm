module

public import PqRegistrationsFv.ProofOfPossession
public import PqRegistrationsFv.Spec
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Words and bytes read from the input of a call
-/

@[expose] public section

namespace PqRegistrationsFv.Input

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

variable {fork : Fork} {message : Message fork}

/-- Two words of numbers below `2^256` are equal exactly when the numbers are. -/
theorem ofNat_eq_ofNat {k n : Nat} (hk : k < 2 ^ 256) (hn : n < 2 ^ 256) :
    BitVec.ofNat 256 k = BitVec.ofNat 256 n ↔ k = n := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simpa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] using this
  · rintro rfl
    rfl

/-- The XOR of the size of the input with a number below `2^256` is zero exactly at it. -/
theorem xor_size {k : Nat} (hk : k < 2 ^ 256) (hdata : message.calldata.size < 2 ^ 256) :
    bitwiseXor (BitVec.ofNat 256 k) (BitVec.ofNat 256 message.calldata.size) = 0 ↔
      message.calldata.size = k := by
  unfold bitwiseXor
  rw [show (0 : U256) = 0#256 from rfl, BitVec.xor_eq_zero_iff, ofNat_eq_ofNat hk hdata, eq_comm]

/-- Two words read from 32 bytes are equal when the bytes are. -/
theorem loadWord_eq_of_extract {X Y : ByteArray} {i j : Nat} (hX : i + 32 ≤ X.size)
    (hY : j + 32 ≤ Y.size) (h : X.extract i (i + 32) = Y.extract j (j + 32)) :
    loadWord X i 32 = loadWord Y j 32 := by
  have e : bufferRead X i 32 = bufferRead Y j 32 := by
    have := congrArg (fun b : ByteArray => b.data.toList)
      ((read_eq_extract hX).trans (h.trans (read_eq_extract hY).symm))
    simpa using this
  unfold loadWord
  rw [e]

/-- The first 20 bytes of the word of the caller shifted up by 96 bits are its address. -/
theorem callerBytes (c : Address) :
    memoryReadBytes (wordBytes (bitwiseShl 96#256 c.toU256)) 0 20 = addressBytes c := by
  rw [memoryReadBytes_eq_bufferBytes (by rw [size_wordBytes]; decide), addressBytes]
  refine EthLib.Base.eq_of_byteAtOrZero (by simp [size_bufferBytes, size_wordBytes]) fun i => ?_
  rw [byteAtOrZero_bufferBytes, EthLib.Base.byteAtOrZero_extract, size_wordBytes]
  by_cases hi : i < 20
  · rw [ite_eq_left hi, ite_eq_left (by omega), Nat.zero_add,
      EthLib.Execution.Blocks.RequestQueue.byteAtOrZero_wordBytes_shl _ hi]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-! ## States with more reads -/

/-- A state with more reads holds the storage of the state it reads more than. -/
theorem storageOf_readsMore {state S : EthLib.Execution.State.TransactionState}
    (h : state.ReadsMore S) (target : Address) :
    EthLib.Execution.Blocks.SystemContract.storageOf S target =
      EthLib.Execution.Blocks.SystemContract.storageOf state target := by
  rw [h.rest]
  rfl

/-- A state with more reads keeps the storage and the rest of the state it reads more than. -/
theorem writesStorage_readsMore {state S : EthLib.Execution.State.TransactionState}
    (h : state.ReadsMore S) (target : Address) :
    EthLib.Execution.Blocks.SystemContract.WritesStorage target
      (EthLib.Execution.Blocks.SystemContract.storageOf state target) state S := by
  rw [h.rest]
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end PqRegistrationsFv.Input
