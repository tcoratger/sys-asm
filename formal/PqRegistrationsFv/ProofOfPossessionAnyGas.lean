module

public import PqRegistrationsFv.KnownG
public import PqRegistrationsFv.VerifierAnyGas
public import PqRegistrationsFv.AnyGas

/-!
# The check of the proof of possession, with any gas

- Up to GAS, the block of the check steps monotone in gas, so a run with less gas follows it.
- After the call, the block steps monotone in gas again, to its error word.
- The memory after the call knows the word at 0, and the error word is zero when its parts are.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address byteAtOrZero toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}
  {o : Nat} {domain : U256} {sigAt : Nat}

/-! ## Up to GAS -/

/-- The check hashes its message and stores the hash, for 134 gas. -/
theorem pop_hashG (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    (hdom : pushData code o 32 = domain) (hfork : .shapella ≤ fork) (hgas : 134 ≤ gas) :
    HoareG fork (Known code message o [] 0 [] gas state substate returnData)
      (Known code message (o + 52) [] 288
        [(228, wordBytes (popHash domain message)), (160, zeros 68), (260, zeros 28)]
        (gas - 134) state substate returnData) := by
  iterate 14 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED, hdom]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk.mono (by simp)

/-- The check writes the selector, the offsets, the key and the lengths, for 92 gas. -/
theorem pop_headG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hfork : .shapella ≤ fork) (hgas : 92 ≤ gas) :
    HoareG fork (Known code message (o + 52) [] 288
        [(228, wordBytes m), (160, zeros 68), (260, zeros 28)] gas state substate returnData)
      (Known code message (o + 102) [] 352 (headFacts message m) (gas - 92) state substate
        returnData) := by
  iterate 26 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-- The stack of the call to the verifier before GAS: the address, then the ranges. -/
abbrev preCallStack : List U256 :=
  [1408972281111343184203052841954552627050088006787#256, 0, 2596#256, 0, 32#256]

/-- The check copies the signature and pushes the operands of the call up to GAS, for 460 gas. -/
theorem pop_sigG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork) (hgas : 460 ≤ gas) :
    HoareG fork (Known code message (o + 102) [] 352 (headFacts message m) gas state substate
        returnData)
      (Known code message (o + 139) preCallStack 2592
        [(0, callBytes (popKey message) m (popSig message sigAt))] (gas - 460) state substate
        returnData) := by
  iterate 3 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED, hsig]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  iterate 5 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Triple.of_imp fun evm hk => ?_
  exact (hk.readFacts (start := 0) (length := 2592) (by pop_read)).mono fun f hf => by
    rw [List.mem_singleton.mp hf]
    exact List.mem_cons_self

/-! ## After the call -/

/-- The error word of the check, from the flag of the call, the return data and the word read. -/
abbrev errWord (f : U256) (returned : ByteArray) (w : U256) : U256 :=
  bitwiseOr (bitwiseXor 1#256 w)
    (bitwiseOr (bitwiseXor 32#256 (BitVec.ofNat 256 returned.size)) (isZero f))

/-- The check turns the flag, the return data and the word at 0 into its error word, for 28 gas. -/
theorem pop_answerG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {f w : U256}
    (hfork : .shapella ≤ fork) (hgas : 28 ≤ gas) :
    HoareG fork (Known code message (o + 141) [f] 2624 [(0, wordBytes w)] gas state substate
        returnData)
      (Known code message (o + 153) [errWord f returnData w] 2624
        [(0, wordBytes w)] (gas - 28) state substate returnData) := by
  pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  refine Triple.seq (Known.of_atG fun _ => returndatasizeG (Nat.le_trans (by decide) hfork)
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) (by omega)
    (by simp [STACK_LIMIT])) ?_
  simp only [Nat.add_assoc, Nat.reduceAdd]
  iterate 8 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-! ## The memory and the error word of the call -/

/-- A frame of 2,624 bytes of memory knows the word at 0. -/
theorem known_word {evm : Evm fork Nat} {pc : Nat} {stack : List U256} {M : ByteArray}
    {g : Nat} {S : TransactionState} {ss : Substate} {rd : ByteArray}
    (hat : At code message pc stack M g S ss rd evm) (hsize : M.size = 2624) :
    ∃ w, Known code message pc stack 2624 [(0, wordBytes w)] g S ss rd evm := by
  have hm : evm.memory = M := hat.2.2.2.2.2.1
  refine ⟨loadWord M 0 32, by rw [hm]; exact hat, by rw [hm, hsize], by decide, ?_⟩
  intro fact hf
  rw [List.mem_singleton.mp hf, hm]
  exact ⟨by rw [size_wordBytes, hsize]; simp, by
    rw [size_wordBytes, wordBytes_loadWord (by rw [hsize]; decide)]⟩

/-- The memory of the call grows from 2,592 bytes by one word. -/
theorem extendMemory_call {memory : ByteArray} (hsize : memory.size = 2592) :
    extendMemory memory.size [((0 : U256), 2596#256), (0, 32#256)] = ⟨4, 32⟩ := by
  rw [hsize]
  decide

/-- The memory after the call: grown by a word, then the start of an output written at 0. -/
theorem size_callMemory {memory : ByteArray} (hsize : memory.size = 2592) (out : ByteArray) :
    (memoryWrite (memoryExtend memory 32) 0 (out.extract 0 (min 32 out.size))).size = 2624 := by
  rw [size_memoryWrite] <;> rw [size_memoryExtend, hsize]
  simp only [ByteArray.size_extract]
  omega

/-- The error word is zero exactly when its three parts are. -/
theorem errWord_eq_zero {f w : U256} {returned : ByteArray} :
    errWord f returned w = 0 ↔ bitwiseXor 1#256 w = 0 ∧
      bitwiseXor 32#256 (BitVec.ofNat 256 returned.size) = 0 ∧ isZero f = 0 := by
  show _ ||| (_ ||| _) = 0#256 ↔ _ = 0#256 ∧ _ = 0#256 ∧ _ = 0#256
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]

/-- A failed call pushes 0, and the error word is not zero. -/
theorem errWord_zero_ne {w : U256} {returned : ByteArray} : errWord 0 returned w ≠ 0 :=
  fun h => absurd (errWord_eq_zero.mp h).2.2 (by decide)

/-- A call that returns no data gives an error word that is not zero. -/
theorem errWord_empty_ne {f w : U256} : errWord f .empty w ≠ 0 :=
  fun h => absurd (errWord_eq_zero.mp h).2.1 (by decide)

end PqRegistrationsFv
