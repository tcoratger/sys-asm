module

public import DepositFv.Spec
public import EthLib.Execution.Proofs.Evm.Logic.Relocated
public import EthLib.Execution.Proofs.Evm.Logic.LessGas
import EthLib.Execution.Proofs.Evm.Logic.RunMono

/-!
# Steps over frames that know a few ranges of memory

- EthLib runs such frames over all steps; the rules here run over steps monotone in gas.
- Such a step with less gas fails, or does the same, so a run under any gas meter follows it.
- One tactic runs an opcode of a block of code at any offset.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts

/-! ## Zero bytes -/

/-- `n` zero bytes have size `n`. -/
@[simp] theorem size_zeros (n : Nat) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

/-- Each byte of zero bytes is zero. -/
private theorem byteAtOrZero_zeros (n i : Nat) : byteAtOrZero (zeros n) i = 0 := by
  unfold byteAtOrZero
  split
  · simp [zeros, ByteArray.getElem_eq_getElem_data]
  · rfl

/-- A read inside zero bytes gives zero bytes. -/
theorem memoryReadBytes_zeros {n a k : Nat} (h : a + k ≤ n) :
    memoryReadBytes (zeros n) a k = zeros k := by
  refine EthLib.Base.eq_of_byteAtOrZero (by rw [size_memoryReadBytes (by simpa using h)]; simp)
    fun i => ?_
  rw [byteAtOrZero_memoryReadBytes (by simpa using h), byteAtOrZero_zeros, byteAtOrZero_zeros]
  split <;> rfl

/-- A word of zero is 32 zero bytes. -/
theorem wordBytes_zero : wordBytes 0 = zeros 32 := by decide +kernel

/-- Zero bytes then zero bytes are zero bytes. -/
theorem zeros_append (a b : Nat) : zeros a ++ zeros b = zeros (a + b) := by
  apply ByteArray.ext
  simp [zeros, Array.replicate_append_replicate]

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc pc' : Nat}
  {memory : ByteArray} {stack stack' : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
  {gas gas' : Nat} {state state' : TransactionState} {substate substate' : Substate}
  {returnData returnData' : ByteArray}

/-- The bytes that the code reads from an input, with zeros past its end. -/
abbrev readBytes (input : ByteArray) (start length : Nat) : ByteArray :=
  ⟨(bufferRead input start length).toArray⟩

/-! ## CALLDATACOPY -/

/-- CALLDATACOPY is monotone in gas. -/
private theorem runMono_calldatacopy :
    RunMono (fork := fork) fun evm => copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.calldata evm
    := by
  exact fun evm => runMono_copyToMemory _ evm.message.calldata evm

/-- CALLDATACOPY copies a range of the call data to memory, over steps monotone in gas. -/
private theorem calldatacopyG {start offset size : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37)
    (hgas : 3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost ≤
      gas) :
    HoareG fork (At code message pc (start :: offset :: size :: rest) memory gas state substate
        returnData)
      (At code message (pc + 1) rest
        (memoryWrite (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          start.toNat ⟨(bufferRead message.calldata offset.toNat size.toNat).toArray⟩)
        (gas - (3 + 3 * wordCount size.toNat + (extendMemory memory.size [(start, size)]).cost))
        state substate returnData) := by
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .calldatacopy) rfl (Fork.frontier_le _))
    instruction_calldatacopy runMono_calldatacopy
  rintro evm ⟨hcode, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, hrd⟩
  have hword : OPCODE_COPY_PER_WORD = 3 := rfl
  have hbase : OPCODE_CALLDATACOPY_BASE = 3 := rfl
  rw [copyToMemory_cons hst, hm]
  dsimp only
  rw [hword, hbase, hmem, hg, charge_nat hgas]
  exact ⟨_, rfl, hcode, hj, rfl, by simp [hpc], rfl, rfl, rfl, hrun', herr, hout, hs, hss, hrd⟩

/-! ## Facts that a block spares -/

/-- A range of `length` bytes from `start` overlaps none of the facts. -/
def Spares (start length : Nat) (facts : List (Nat × ByteArray)) : Prop :=
  ∀ fact ∈ facts, Apart start length fact = true

/-- A write within the range keeps the facts whole. -/
theorem Spares.flatMap_outside {start length inner count : Nat}
    (spares : Spares start length facts) (low : start ≤ inner)
    (high : inner + count ≤ start + length) : facts.flatMap (outside inner count) = facts := by
  induction facts with
  | nil => rfl
  | cons fact rest ih =>
    have apart : Apart inner count fact = true := by
      have := spares fact List.mem_cons_self
      simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
      omega
    rw [List.flatMap_cons, ih fun other h => spares other (List.mem_cons_of_mem _ h), outside,
      ite_eq_left apart]
    rfl

/-- No fact is no overlap. -/
theorem spares_nil (start length : Nat) : Spares start length [] := fun _ h => by cases h

/-! ## Frames that know memory -/

/-- A rule that keeps memory, for every memory, keeps the size and every fact. -/
theorem Known.of_atG
    (h : ∀ memory, HoareG fork (At code message pc stack memory gas state substate returnData)
      (At code message pc' stack' memory gas' state' substate' returnData')) :
    HoareG fork (Known code message pc stack size facts gas state substate returnData)
      (Known code message pc' stack' size facts gas' state' substate' returnData') := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  obtain ⟨after, hreach, hat'⟩ := h evm.memory evm hat
  have hm : after.memory = evm.memory := hat'.2.2.2.2.2.1
  exact ⟨after, hreach, by rw [hm]; exact hat', by rw [hm]; exact hsize, hmod,
    by rw [hm]; exact hall⟩

/-- MLOAD of the word of a fact pushes that word, for 3 gas. -/
theorem mload_knownG {start word : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x51) (hfact : (start.toNat, wordBytes word) ∈ facts)
    (hgas : 3 ≤ gas) :
    HoareG fork (Known code message pc (start :: rest) size facts gas state substate returnData)
      (Known code message (pc + 1) (word :: rest) size facts (gas - 3) state substate
        returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  have hold := hall _ hfact
  have hext : extendMemory evm.memory.size [(start, (32 : U256))] = ⟨0, 0⟩ :=
    extendMemory_of_le (by have := hold.1; rw [size_wordBytes] at this; exact this)
  obtain ⟨after, hreach, hat'⟩ := mloadG (fork := fork) hlt hbyte
    (by rw [hext]; dsimp only; omega) evm hat
  rw [hext] at hat'
  dsimp only at hat'
  rw [memoryExtend_zero, hold.loadWord, Nat.add_zero] at hat'
  have hm := hat'.2.2.2.2.2.1
  exact ⟨after, hreach, by rw [hm]; exact hat', by rw [hm]; exact hsize, hmod,
    by rw [hm]; exact hall⟩

/-- MSTORE writes the fact of a word, and keeps the parts of the facts outside it. -/
theorem mstore_knownG {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hgas : 3 + (extendMemory size [(start, 32)]).cost ≤ gas) :
    HoareG fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, 32)]).expandBy)
        ((start.toNat, wordBytes value) :: keep start.toNat 32 facts)
        (gas - (3 + (extendMemory size [(start, 32)]).cost)) state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := mstoreG hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach,
    known_of_write (by decide) (size_wordBytes value) (List.mem_singleton_self _)
      hsize hmod hall hat'⟩

/-- MSTORE within memory writes the fact of a word, and keeps the facts outside it, for 3 gas. -/
theorem mstore_known_of_fitG {start value : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52) (hfit : start.toNat + 32 ≤ size)
    (hgas : 3 ≤ gas) :
    HoareG fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, wordBytes value) :: keep start.toNat 32 facts)
        (gas - 3) state substate returnData) := by
  have hnoGrowth : extendMemory size [(start, 32)] = ⟨0, 0⟩ := extendMemory_of_le hfit
  have hrule := mstore_knownG (fork := fork) (code := code) (message := message) (facts := facts)
    (state := state) (substate := substate) (returnData := returnData) (value := value)
    (rest := rest) hlt hbyte (by rw [hnoGrowth]; exact hgas)
  simp only [hnoGrowth, Nat.add_zero] at hrule
  exact hrule

/-- KECCAK256 of the bytes of a fact pushes their hash, and memory does not grow. -/
private theorem keccak256_knownG {start length : U256} {bytes : ByteArray} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x20) (hfact : (start.toNat, bytes) ∈ facts)
    (hlen : bytes.size = length.toNat) (hgas : keccak256Cost length ≤ gas) :
    HoareG fork (Known code message pc (start :: length :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) (keccak bytes :: rest) size facts
        (gas - keccak256Cost length) state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  have hold := hall _ hfact
  have hext : extendMemory evm.memory.size [(start, length)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [← hlen]; exact hold.1)
  obtain ⟨after, hreach, hat'⟩ := keccak256G (fork := fork) hlt hbyte
    (by rw [hext]; dsimp only; omega) evm hat
  rw [hext] at hat'
  dsimp only at hat'
  rw [memoryExtend_zero, ← hlen, hold.2, Nat.add_zero] at hat'
  have hm := hat'.2.2.2.2.2.1
  exact ⟨after, hreach, by rw [hm]; exact hat', by rw [hm]; exact hsize, hmod,
    by rw [hm]; exact hall⟩

/-- KECCAK256 of a range that the facts cover pushes the hash of the bytes read along them. -/
theorem keccak256_known_readG {start length : U256} {bytes : ByteArray} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x20)
    (hread : readFacts facts start.toNat length.toNat = some bytes)
    (hgas : keccak256Cost length ≤ gas) :
    HoareG fork (Known code message pc (start :: length :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) (keccak bytes :: rest) size facts
        (gas - keccak256Cost length) state substate returnData) := by
  rintro evm hk
  have hk' := hk.readFacts hread
  have hlen := (holds_readFacts hk.2.2.2 hread).2
  obtain ⟨after, hreach, hat', hsize, hmod, hall⟩ :=
    keccak256_knownG hlt hbyte List.mem_cons_self hlen hgas evm hk'
  exact ⟨after, hreach, hat', hsize, hmod, fun fact hf => hall fact (List.mem_cons_of_mem _ hf)⟩

/-- CALLDATACOPY of some bytes writes the fact of the call data, zero-padded. -/
theorem calldatacopy_knownG {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hgas : 3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost ≤ gas) :
    HoareG fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, length)]).expandBy)
        ((start.toNat, ⟨(bufferRead message.calldata offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat facts)
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost))
        state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := calldatacopyG hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach, known_of_write hz (size_bufferRead _ _ _) (List.mem_singleton_self _)
    hsize hmod hall hat'⟩

/-- CALLDATACOPY of some bytes within memory writes the fact of the call data, zero-padded. -/
theorem calldatacopy_known_of_fitG {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hfit : start.toNat + length.toNat ≤ size) (hgas : 3 + 3 * wordCount length.toNat ≤ gas) :
    HoareG fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, ⟨(bufferRead message.calldata offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat facts)
        (gas - (3 + 3 * wordCount length.toNat)) state substate returnData) := by
  have hnoGrowth : extendMemory size [(start, length)] = ⟨0, 0⟩ := extendMemory_of_le hfit
  have hrule := calldatacopy_knownG (fork := fork) (code := code) (message := message)
    (facts := facts) (state := state) (substate := substate) (returnData := returnData)
    (offset := offset) (rest := rest) hlt hbyte hz (by rw [hnoGrowth]; exact hgas)
  simp only [hnoGrowth, Nat.add_zero] at hrule
  exact hrule

/-! ## Tactics -/

open Lean.Parser.Tactic

/-- Evaluates the growth of memory and the prices of words, for numbers. -/
syntax "deposit_mem" : tactic

macro_rules
  | `(tactic| deposit_mem) => `(tactic| simp only [extendMemory, ceil32, wordCount, Nat.ceilDiv,
      memoryGasCost, keccak256Cost, WORD_BYTES, GasCosts.MEMORY_PER_WORD,
      GasCosts.OPCODE_KECCAK256_BASE, GasCosts.OPCODE_KECCAK256_PER_WORD, BitVec.reduceToNat,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow,
      BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, Nat.add_zero,
      Nat.zero_add, ByteArray.size_empty])

/-- One step monotone in gas from a frame that knows ranges of memory, with facts of the code. -/
syntax "deposit_codeG" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| deposit_codeG [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mload_knownG ?lt ?op ?fact ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case fact =>
           repeat first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_known_of_fitG ?lt ?op ?fit ?gas) ?next
         case op => evm_code [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_code [$ls,*]
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_knownG ?lt ?op ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case gas => (deposit_mem <;> evm_gas))
      | (refine' Triple.seq (keccak256_known_readG ?lt ?op ?read ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case read => evm_read
         case gas => (deposit_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known_of_fitG ?lt ?op ?nz ?fit ?gas) ?next
         case op => evm_code [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_code [$ls,*]
         case nz => evm_decide
         case gas => (deposit_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_knownG ?lt ?op ?nz ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case nz => evm_decide
         case gas => (deposit_mem <;> evm_gas))
      | ((refine' Triple.seq (Known.of_atG fun _ => ?step) ?next
          case step => (evm_stepG [$ls,*]) <;>
            exact Triple.of_imp fun _ h => h) <;> evm_tidyK)) <;>
      (try deposit_mem) <;> evm_tidyK))

/-- One step monotone in gas of a block of the code, at any offset. -/
syntax "deposit_stepG " term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| deposit_stepG $h [$ls,*]) => `(tactic| deposit_codeG [$ls,*, Relocated.lt $h,
      Relocated.lt_zero $h, Relocated.getElem_ite $h, Relocated.pushData_ite $h,
      Relocated.getElem_ite_zero $h, Relocated.pushData_ite_zero $h, NatCode.byteAtOrZero_ofNat,
      and_self, and_true, true_and, and_false, false_and, eq_self_iff_true, Nat.reduceEqDiff])

/-- One such step of a block that writes only within a range, from facts outside the range.

The first term is the copy of the block, and the second says that the range spares the facts. -/
syntax "deposit_stepS " term:max term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| deposit_stepS $h $spares [$ls,*]) => `(tactic| (deposit_stepG $h [$ls,*] <;>
      (try simp only [Spares.flatMap_outside $spares, Nat.zero_le, Nat.reduceAdd,
        Nat.reduceLeDiff])))

end DepositFv
