module

public import DepositFv.Spec
public import EthLib.Execution.Proofs.Evm.Logic.Rules
import Mathlib.Tactic.IntervalCases

/-!
# The payment check on words

- The code reverses the 8 bytes of the amount with three rounds of masks and shifts.
- It then compares the amount with 1 ETH, and the value with the amount in wei.
- One word is zero exactly when both checks pass.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (U256 byteAtOrZero)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Execution.Evm

/-- One round of the reversal: each group of bits swaps with its neighbour. -/
abbrev swapGroups (bits mask word : U256) : U256 :=
  bitwiseOr (bitwiseShl bits (bitwiseAnd word mask)) (bitwiseAnd mask (bitwiseShr bits word))

/-- The amount as the code computes it, from the offset of its 8 bytes in the input. -/
abbrev amountWord (input : ByteArray) (offset : Nat) : U256 :=
  swapGroups 32#256 0xffffffff#256 (swapGroups 16#256 0xffff0000ffff#256
    (swapGroups 8#256 0xff00ff00ff00ff#256 (bitwiseShr 192#256 (loadWord input offset 32))))

/-- Appending a byte below a bit vector shifts its number by 8 bits and adds the byte. -/
private theorem toNat_append_byte {width : Nat} (high : BitVec width) (low : BitVec 8) :
    (high ++ low).toNat = 256 * high.toNat + low.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt low.isLt]

/-- The three rounds move bit `i xor 56` of a 64-bit word to bit `i`. -/
private theorem getLsbD_swapRounds (word : BitVec 64) (i : Nat) (hi : i < 256) :
    (swapGroups 32#256 0xffffffff#256 (swapGroups 16#256 0xffff0000ffff#256
      (swapGroups 8#256 0xff00ff00ff00ff#256 (word.setWidth 256)))).getLsbD i =
      (decide (i < 64) && word.getLsbD (i ^^^ 56)) := by
  have shift8 : (8#256).toNat = 8 := by decide
  have shift16 : (16#256).toNat = 16 := by decide
  have shift32 : (32#256).toNat = 32 := by decide
  simp only [swapGroups, bitwiseOr, bitwiseAnd, bitwiseShl, bitwiseShr, shift8, shift16,
    shift32, Nat.reduceLT, ite_true]
  by_cases low : i < 64
  · interval_cases i <;> simp
  · -- From bit 64 up, both halves of the last round are masked away.
    have mask : ∀ j, 32 ≤ j → (0xffffffff#256).getLsbD j = false := fun j hj => by
      rw [BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xffffffff < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) hj))]
      simp
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      mask i (by omega), mask (i - 32) (by omega), Bool.and_false, Bool.false_and,
      Bool.or_false, low, decide_false]

/-- Reversing the order of 8 bytes moves bit `i xor 56` to bit `i`. -/
private theorem getLsbD_reverseBytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (i : Nat)
    (hi : i < 64) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).getLsbD (i ^^^ 56) := by
  interval_cases i <;> simp only [BitVec.getLsbD_append] <;> rfl

/-- The amount of the code is the little-endian number of the 8 bytes. -/
theorem amountWord_eq (input : ByteArray) (offset : Nat) :
    amountWord input offset = BitVec.ofNat 256
      (ofLE (Vector.ofFn fun i : Fin 8 => byteAtOrZero input (offset + i))) := by
  -- Name the 8 bytes of the input, in order.
  have bytes : bufferRead input offset 8 =
      (List.range 8).map fun i => byteAtOrZero input (offset + i) := bufferRead_eq ..
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.add_zero] at bytes
  simp only [EthLib.Base.ByteOrder.ofLE_ofFn_succ, Fin.val_succ, Fin.val_zero, Nat.zero_add,
    Nat.add_zero, Nat.reduceAdd]
  have empty (f : Fin 0 → UInt8) : ofLE (Vector.ofFn f) = 0 := rfl
  rw [empty]
  generalize byteAtOrZero input offset = b0, byteAtOrZero input (offset + 1) = b1,
    byteAtOrZero input (offset + 2) = b2, byteAtOrZero input (offset + 3) = b3,
    byteAtOrZero input (offset + 4) = b4, byteAtOrZero input (offset + 5) = b5,
    byteAtOrZero input (offset + 6) = b6, byteAtOrZero input (offset + 7) = b7 at bytes ⊢
  -- The shift keeps the 8 bytes, the first one the most significant.
  have shifted : bitwiseShr 192#256 (loadWord input offset 32) =
      (b0.toBitVec ++ b1.toBitVec ++ b2.toBitVec ++ b3.toBitVec ++ b4.toBitVec ++
        b5.toBitVec ++ b6.toBitVec ++ b7.toBitVec).setWidth 256 := by
    have split : bufferRead input offset 32 =
        bufferRead input offset 8 ++ bufferRead input (offset + 8) 24 :=
      bufferRead_add _ _ 8 24
    have low := EthLib.Base.ByteOrder.ofBE_lt (bufferRead input (offset + 8) 24)
    have high := EthLib.Base.ByteOrder.ofBE_lt (bufferRead input offset 8)
    rw [bufferRead_length] at low high
    have shift : (192#256).toNat = 192 := by decide
    apply BitVec.eq_of_toNat_eq
    unfold bitwiseShr loadWord
    rw [shift, ite_eq_left (by decide)]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_setWidth, split,
      EthLib.Base.ByteOrder.ofBE_append, bufferRead_length, Nat.shiftRight_eq_div_pow,
      toNat_append_byte, UInt8.toNat_toBitVec]
    have number : EthLib.Base.ByteOrder.ofBE (bufferRead input offset 8) =
        256 * (256 * (256 * (256 * (256 * (256 * (256 * b0.toNat + b1.toNat) + b2.toNat) +
          b3.toNat) + b4.toNat) + b5.toNat) + b6.toNat) + b7.toNat := by
      rw [bytes]
      simp only [EthLib.Base.ByteOrder.ofBE_cons, EthLib.Base.ByteOrder.ofBE_nil,
        List.length_cons, List.length_nil]
      omega
    omega
  -- The three rounds then reverse the bytes.
  have reversed : amountWord input offset =
      (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++ b3.toBitVec ++
        b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec).setWidth 256 := by
    unfold amountWord
    rw [shifted]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_swapRounds _ i hi, BitVec.getLsbD_setWidth]
    by_cases low : i < 64
    · rw [getLsbD_reverseBytes _ _ _ _ _ _ _ _ i low]
      simp [low, hi]
    · rw [BitVec.getLsbD_of_ge _ i (by omega)]
      simp [low]
  rw [reversed]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, toNat_append_byte,
    UInt8.toNat_toBitVec]
  omega

/-- The word that the code jumps on after the payment check. -/
abbrev paymentError (value amount : U256) : U256 :=
  bitwiseOr (bitwiseXor value (mul 1000000000#256 amount)) (greaterThan 1000000000#256 amount)

/-- The word is zero exactly when the amount is 1 ETH or more, and the value pays it. -/
theorem paymentError_eq_zero {value : U256} {amount : Nat} (hamount : amount < 2 ^ 64) :
    paymentError value (BitVec.ofNat 256 amount) = 0 ↔
      MIN_AMOUNT_GWEI ≤ amount ∧ value.toNat = amount * WEI_PER_GWEI := by
  -- An OR is zero exactly when both sides are.
  have or_zero (a b : U256) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  have gwei : (1000000000#256).toNat = 1000000000 := by decide
  have word : (BitVec.ofNat 256 amount).toNat = amount := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- The product in wei does not wrap.
  have wei : (1000000000#256 * BitVec.ofNat 256 amount).toNat = amount * WEI_PER_GWEI := by
    rw [BitVec.toNat_mul, gwei, word, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, WEI_PER_GWEI]
  have enough : greaterThan 1000000000#256 (BitVec.ofNat 256 amount) = 0 ↔
      MIN_AMOUNT_GWEI ≤ amount := by
    unfold greaterThan MIN_AMOUNT_GWEI
    rw [gwei, word]
    split
    · exact iff_of_false (by decide) (by omega)
    · exact iff_of_true rfl (by omega)
  have xor_zero (a b : U256) : a ^^^ b = 0 ↔ a = b := BitVec.xor_eq_zero_iff
  unfold paymentError bitwiseOr bitwiseXor mul
  rw [or_zero, xor_zero, enough, ← BitVec.toNat_inj, wei, and_comm]

end DepositFv
