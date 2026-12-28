module

public import PqRegistrationsFv.Code
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Steps

/-!
# The constructors return the runtime code

- Run from its first byte, each initcode returns its runtime code, byte for byte.
- It reads no value, so it does so with or without one.
- It keeps the state and the substate.
- The deposit of the code is in the deployment modules.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

namespace Validator

/-- The initcode ends with the runtime code, from the end of the constructor. -/
theorem bufferRead_initcode :
    -- The constructor in front of the runtime code is `0x0a` bytes long, so 10 bytes.
    (⟨(bufferRead INITCODE 0x0a CODE_SIZE).toArray⟩ : ByteArray) = CODE := by
  -- The number of the initcode ends with the number of the runtime code.
  have hlow : INITCODE_NUMBER % 2 ^ (8 * 547) = CODE_NUMBER % 2 ^ (8 * 547) := by
    decide +kernel
  apply ByteArray.ext
  apply Array.ext'
  rw [List.toList_toArray, ← bufferRead_zero_size CODE, CODE, NatCode.size_ofNat, bufferRead_eq,
    bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [INITCODE, CODE_SIZE, NatCode.byteAtOrZero_ofNat, NatCode.natByte,
    INITCODE_SIZE] at hi ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 557 - 1 - (0x0a + i) = 547 - 1 - (0 + i) by omega]
  have key : INITCODE_NUMBER >>> (8 * (547 - 1 - (0 + i))) % 2 ^ 8 =
      CODE_NUMBER >>> (8 * (547 - 1 - (0 + i))) % 2 ^ 8 := by
    rw [NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 547) (by omega), hlow,
      ← NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 547) (by omega)]
  rw [← UInt8.ofNat_mod_size, key, UInt8.ofNat_mod_size]

/-- The gas of the initcode: the copy of 547 bytes and the return. -/
def INITCODE_GAS : Nat := 124

/-- **The initcode returns the runtime code.**

From Shapella, a call of the initcode returns exactly the runtime code, whatever its value.

It keeps the state and the substate, and uses 124 gas. -/
theorem initcode_returns_code (hfork : .shapella ≤ fork) (hgas : INITCODE_GAS ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Halted false CODE (gas - INITCODE_GAS) state substate) := by
  unfold INITCODE_GAS at hgas ⊢
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  iterate 4 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The copy of the runtime code to memory.
  refine Triple.seq (codecopy_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by decide) (by
      evm_mem
      omega)) ?_
  evm_tidyK
  evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The return of the 547 bytes of memory, which are the runtime code.
  have hcode := bufferRead_initcode
  simp only [CODE_SIZE] at hcode
  exact (return_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) List.mem_cons_self
    (by simp [ByteArray.size, bufferRead_length])).consequence (fun _ h => h)
    fun _ h => by rw [hcode] at h; exact h

end Validator

namespace Builder

/-- The initcode ends with the runtime code, from the end of the constructor. -/
theorem bufferRead_initcode :
    -- The constructor in front of the runtime code is `0x0a` bytes long, so 10 bytes.
    (⟨(bufferRead INITCODE 0x0a CODE_SIZE).toArray⟩ : ByteArray) = CODE := by
  -- The number of the initcode ends with the number of the runtime code.
  have hlow : INITCODE_NUMBER % 2 ^ (8 * 477) = CODE_NUMBER % 2 ^ (8 * 477) := by
    decide +kernel
  apply ByteArray.ext
  apply Array.ext'
  rw [List.toList_toArray, ← bufferRead_zero_size CODE, CODE, NatCode.size_ofNat, bufferRead_eq,
    bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [INITCODE, CODE_SIZE, NatCode.byteAtOrZero_ofNat, NatCode.natByte,
    INITCODE_SIZE] at hi ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 487 - 1 - (0x0a + i) = 477 - 1 - (0 + i) by omega]
  have key : INITCODE_NUMBER >>> (8 * (477 - 1 - (0 + i))) % 2 ^ 8 =
      CODE_NUMBER >>> (8 * (477 - 1 - (0 + i))) % 2 ^ 8 := by
    rw [NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 477) (by omega), hlow,
      ← NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 477) (by omega)]
  rw [← UInt8.ofNat_mod_size, key, UInt8.ofNat_mod_size]

/-- The gas of the initcode: the copy of 477 bytes and the return. -/
def INITCODE_GAS : Nat := 106

/-- **The initcode returns the runtime code.**

From Shapella, a call of the initcode returns exactly the runtime code, whatever its value.

It keeps the state and the substate, and uses 106 gas. -/
theorem initcode_returns_code (hfork : .shapella ≤ fork) (hgas : INITCODE_GAS ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Halted false CODE (gas - INITCODE_GAS) state substate) := by
  unfold INITCODE_GAS at hgas ⊢
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  iterate 4 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The copy of the runtime code to memory.
  refine Triple.seq (codecopy_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by decide) (by
      evm_mem
      omega)) ?_
  evm_tidyK
  evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The return of the 477 bytes of memory, which are the runtime code.
  have hcode := bufferRead_initcode
  simp only [CODE_SIZE] at hcode
  exact (return_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) List.mem_cons_self
    (by simp [ByteArray.size, bufferRead_length])).consequence (fun _ h => h)
    fun _ h => by rw [hcode] at h; exact h

end Builder

end PqRegistrationsFv
