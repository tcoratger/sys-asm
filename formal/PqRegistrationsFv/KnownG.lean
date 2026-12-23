module

public import PqRegistrationsFv.ProofOfPossession
public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# Steps monotone in gas over frames that know a few ranges of memory

- The rules of EthLib on such frames run over all steps; these run over steps monotone in gas.
- Each rule has the proof of its twin, with the rule of the opcode over those steps.
- CALLDATACOPY gets its rule over those steps here, with its proof that it is monotone in gas.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## CALLDATACOPY -/

/-- CALLDATACOPY is monotone in gas. -/
theorem runMono_calldatacopy :
    RunMono (fork := fork) fun evm => copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.calldata evm
    := by
  intro evm k
  rcases hs : evm.stack with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩, hp⟩
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [copyToMemory, EthLib.Execution.Evm.popWord, Stack.pop, hs, bind, Except.bind]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [copyToMemory, EthLib.Execution.Evm.popWord, Stack.pop, hs, bind, Except.bind, pure,
      Except.pure]
  · refine .inl (.inl ⟨.stackUnderflow, ?_⟩)
    simp [copyToMemory, EthLib.Execution.Evm.popWord, Stack.pop, hs, bind, Except.bind, pure,
      Except.pure]
  · have h : evm.stack.val = x :: y :: z :: rest := by rw [hs]
    show Follows k (copyToMemory _ evm.message.calldata evm)
      (copyToMemory _ evm.message.calldata (addGas k evm))
    rw [copyToMemory_cons h, copyToMemory_cons (evm := addGas k evm) h]
    exact follows_map_charge fun _ => rfl

variable {code : ByteArray} {message : Message fork} {pc pc' : Nat} {stack stack' : List U256}
  {memory : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)} {gas gas' : Nat}
  {state state' : TransactionState} {substate substate' : Substate}
  {returnData returnData' : ByteArray}

/-- CALLDATACOPY copies a range of the call data to memory, over steps monotone in gas. -/
theorem calldatacopyG {start offset size : U256} {rest : List U256}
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
theorem keccak256_knownG {start length : U256} {bytes : ByteArray} {rest : List U256}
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

/-- MSTORE that grows memory knows the zeros of the growth outside the word. -/
theorem mstore_known_zerosG {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hgas : 3 + (extendMemory size [(start, 32)]).cost ≤ gas) :
    HoareG fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, 32)]).expandBy)
        ((start.toNat, wordBytes value) :: keep start.toNat 32
          ((size, zeros (extendMemory size [(start, 32)]).expandBy) :: facts))
        (gas - (3 + (extendMemory size [(start, 32)]).cost)) state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := mstoreG hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach,
    known_of_write_zeros (by decide) (size_wordBytes value) (List.mem_singleton_self _)
      hsize hmod hall hat'⟩

/-- CALLDATACOPY that grows memory knows the zeros of the growth outside the copy. -/
theorem calldatacopy_known_zerosG {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hgas : 3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost ≤ gas) :
    HoareG fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, length)]).expandBy)
        ((start.toNat, ⟨(bufferRead message.calldata offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat
            ((size, zeros (extendMemory size [(start, length)]).expandBy) :: facts))
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost))
        state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := calldatacopyG hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach, known_of_write_zeros hz (size_bufferRead _ _ _)
    (List.mem_singleton_self _) hsize hmod hall hat'⟩

/-! ## Tactics -/

open Lean.Parser.Tactic

/-- One step monotone in gas of a frame that knows memory, with the code facts from `ls`. -/
syntax "evm_stepKG" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| evm_stepKG [$ls,*]) => `(tactic| ((try unfold SpecG) <;> (first
      | (refine' Triple.seq (mstore_known_of_fitG ?lt ?op ?fit ?gas) ?next
         case op => evm_code [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_code [$ls,*]
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_knownG ?lt ?op ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case gas => evm_memGas)
      | (refine' Triple.seq (keccak256_known_readG ?lt ?op ?read ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case read => evm_read
         case gas => evm_memGas)
      | (refine' Triple.seq (calldatacopy_known_of_fitG ?lt ?op ?nz ?fit ?gas) ?next
         case op => evm_code [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_code [$ls,*]
         case nz => evm_decide
         case gas => evm_memGas)
      | (refine' Triple.seq (calldatacopy_knownG ?lt ?op ?nz ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case nz => evm_decide
         case gas => evm_memGas)
      | (refine' Triple.seq (Known.of_atG fun _ => ?step) ?next
         case step => (evm_stepG [$ls,*]) <;> exact Triple.of_imp fun _ h => h)
      | fail "no rule of a step applies to the opcode at the program counter")
      <;> evm_tidyK))

/-- One step monotone in gas of the block of the check, at `o + k`, with the code facts from `h`.
-/
syntax "pop_stepG " term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| pop_stepG $h [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mload_knownG ?lt ?op ?fact ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case fact => first | exact List.mem_cons_self | simp
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_known_of_fitG ?lt ?op ?fit ?gas) ?next
         case op => evm_codeR $h [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_codeR $h [$ls,*]
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_knownG ?lt ?op ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (keccak256_known_readG ?lt ?op ?read ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case read => evm_read
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known_of_fitG ?lt ?op ?nz ?fit ?gas) ?next
         case op => evm_codeR $h [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_knownG ?lt ?op ?nz ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))
      | ((refine' Triple.seq (Known.of_atG fun _ => ?step) ?next
          case step => (evm_stepG [$ls,*, Relocated.lt $h, Relocated.lt_zero $h,
            Relocated.getElem_ite $h, Relocated.pushData_ite $h, Relocated.getElem_ite_zero $h,
            Relocated.pushData_ite_zero $h, NatCode.byteAtOrZero_ofNat, and_self, and_true,
            true_and, and_false, false_and, eq_self_iff_true, Nat.reduceEqDiff]) <;>
            exact Triple.of_imp fun _ h => h) <;> evm_tidyK)) <;>
      (try pop_mem) <;> evm_tidyK <;> pop_zeros))

/-- A write monotone in gas of the block that grows memory, which keeps the zeros of the growth. -/
syntax "pop_growG " term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| pop_growG $h [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mstore_known_zerosG ?lt ?op ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known_zerosG ?lt ?op ?nz ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))) <;> (try pop_mem) <;>
      evm_tidyK <;> pop_zeros))

end PqRegistrationsFv
