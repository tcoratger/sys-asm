module

public import PqRegistrationsFv.Verifier
public import PqRegistrationsFv.Layout
public import EthLib.Execution.Proofs.Evm.Logic.Relocated
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn

/-!
# The check of the proof of possession

- Both contracts run the same 153 bytes, but for the domain and the offset of the signature.
- From empty memory, the bytes build the calldata of `verify` and call the verifier.
- They end with a word that is zero exactly when the verifier accepts.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-! ## The bytes -/

/-- The 153 bytes of the check, with zeros for the domain and the offset of the signature. -/
def POP_NUMBER : Nat :=
  0x7f00000000000000000000000000000000000000000000000000000000000000005f524660205260585f6040 *
      256 ^ 109 +
    0x3760985f2060e45263de8f50a160e01b5f52606060045260c0602452610120604452602860645260286030 *
      256 ^ 66 +
    0x608437602860c4526108d8610124526108d860006101443760205f610a245f73f6cc809047689a1adf3c *
      256 ^ 24 +
    0xee4f53d6f1aa980c84835afa153d602018175f5160011817

/-- The block of the check, 153 bytes. -/
def POP_BLOCK : ByteArray := NatCode.ofNat POP_NUMBER 153

/-- The bytes that both contracts share: all but the 32 of the domain and the offset. -/
def POP_FIXED : Nat := 0x1fffffffffffbfffffffffffffffffe00000001

/-- The validator code holds the check from byte 109, with its domain and offset 130. -/
theorem relocated_validator :
    Relocated Validator.CODE 109 POP_BLOCK POP_FIXED 0 0 :=
  relocated_ofNat (by decide +kernel)

/-- The builder code holds the check from byte 81, with its domain and offset 88. -/
theorem relocated_builder :
    Relocated Builder.CODE 81 POP_BLOCK POP_FIXED 0 0 :=
  relocated_ofNat (by decide +kernel)

/-! ## Memory that grows with zeros -/

/-- `n` zero bytes have size `n`. -/
@[simp] theorem size_zeros (n : Nat) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

/-- Each byte of zero bytes is zero. -/
theorem byteAtOrZero_zeros (n i : Nat) : byteAtOrZero (zeros n) i = 0 := by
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

/-- Grown memory holds zeros past its old end. -/
theorem holds_memoryExtend_zeros (memory : ByteArray) (n : Nat) :
    Holds (memoryExtend memory n) memory.size (zeros n) := by
  refine Holds.of_byteAtOrZero (by rw [size_memoryExtend, size_zeros]; exact Nat.le_refl _)
    fun i hi => ?_
  rw [memoryExtend_eq, EthLib.Base.byteAtOrZero_append, ite_eq_right (by omega),
    Nat.add_sub_cancel_left]
  exact (byteAtOrZero_zeros n _).trans (byteAtOrZero_zeros n i).symm

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc pc' : Nat}
  {stack stack' : List U256} {size : Nat} {facts : List (Nat × ByteArray)} {gas gas' : Nat}
  {state state' : TransactionState} {substate substate' : Substate}
  {returnData returnData' : ByteArray}

/-- A frame after a write to grown memory knows the zeros of the growth outside the write. -/
theorem known_of_write_zeros {memory value : ByteArray} {start length : U256}
    {ranges : List (U256 × U256)} {evm : Evm fork Nat}
    (hz : length ≠ 0) (hlen : value.size = length.toNat) (hmem : (start, length) ∈ ranges)
    (hsize : memory.size = size) (hmod : size % 32 = 0) (hall : HoldsAll memory facts)
    (h : At code message pc' stack'
      (memoryWrite (memoryExtend memory (extendMemory size ranges).expandBy) start.toNat value)
      gas' state' substate' returnData evm) :
    Known code message pc' stack' (size + (extendMemory size ranges).expandBy)
      ((start.toNat, value) :: keep start.toNat length.toNat
        ((size, zeros (extendMemory size ranges).expandBy) :: facts)) gas' state'
      substate' returnData evm := by
  have cover := le_ceil32_add_expandBy size ranges (start, length) hmem hz
  rw [ceil32_of_mod hmod] at cover
  have fit : start.toNat + value.size ≤
      (memoryExtend memory (extendMemory size ranges).expandBy).size := by
    rw [size_memoryExtend, hsize, hlen]
    exact cover
  have hall' : HoldsAll (memoryExtend memory (extendMemory size ranges).expandBy)
      ((size, zeros (extendMemory size ranges).expandBy) :: facts) := fun fact hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hsize ▸ holds_memoryExtend_zeros memory _
    · exact holdsAll_memoryExtend hall _ fact hf
  have hm := h.2.2.2.2.2.1
  refine ⟨by rw [hm]; exact h, by rw [hm, size_memoryWrite fit, size_memoryExtend, hsize], ?_,
    by rw [hm, ← hlen]; exact holdsAll_memoryWrite_keep fit hall'⟩
  have := size_memoryExtend_mod (memory := memory) (by rw [hsize]; exact hmod) ranges
  rwa [size_memoryExtend, hsize] at this

/-- MSTORE that grows memory knows the zeros of the growth outside the word. -/
theorem mstore_known_zeros {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hgas : 3 + (extendMemory size [(start, 32)]).cost ≤ gas) :
    Hoare fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, 32)]).expandBy)
        ((start.toNat, wordBytes value) :: keep start.toNat 32
          ((size, zeros (extendMemory size [(start, 32)]).expandBy) :: facts))
        (gas - (3 + (extendMemory size [(start, 32)]).cost)) state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := Logic.mstore hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach,
    known_of_write_zeros (by decide) (size_wordBytes value) (List.mem_singleton_self _)
      hsize hmod hall hat'⟩

/-- CALLDATACOPY that grows memory knows the zeros of the growth outside the copy. -/
theorem calldatacopy_known_zeros {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hgas : 3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost ≤ gas) :
    Hoare fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest (size + (extendMemory size [(start, length)]).expandBy)
        ((start.toNat, ⟨(bufferRead message.calldata offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat
            ((size, zeros (extendMemory size [(start, length)]).expandBy) :: facts))
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory size [(start, length)]).cost))
        state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := Logic.calldatacopy hlt hbyte hgas evm hat
  rw [hsize] at hat'
  exact ⟨after, hreach, known_of_write_zeros hz (size_bufferRead _ _ _)
    (List.mem_singleton_self _) hsize hmod hall hat'⟩

/-! ## Steps over the block -/

open Lean.Parser.Tactic

/-- Evaluates the growth of memory and the prices of words, for numbers. -/
syntax "pop_mem" : tactic

macro_rules
  | `(tactic| pop_mem) => `(tactic| simp only [extendMemory, ceil32, wordCount, Nat.ceilDiv,
      memoryGasCost, keccak256Cost, WORD_BYTES, GasCosts.MEMORY_PER_WORD,
      GasCosts.OPCODE_KECCAK256_BASE, GasCosts.OPCODE_KECCAK256_PER_WORD, BitVec.reduceToNat,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow,
      BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, Nat.add_zero,
      Nat.zero_add, ByteArray.size_empty])

/-- Evaluates the sizes of the zeros in the facts, and the reads inside them. -/
syntax "pop_zeros" : tactic

macro_rules
  | `(tactic| pop_zeros) => `(tactic| ((try simp only [size_zeros, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLeDiff, Nat.reduceLT, decide_true, decide_false, ↓reduceIte, List.cons_append,
      List.nil_append]) <;> (try simp only [memoryReadBytes_zeros, Nat.reduceAdd,
      Nat.reduceLeDiff]) <;> (try evm_tidyK)))

/-- A read along facts that may hold zeros, by rewriting, as the read of EthLib does. -/
syntax "pop_read" : tactic

macro_rules
  | `(tactic| pop_read) => `(tactic| ((repeat (rw [readFacts]; simp only [List.find?_cons,
        List.find?_nil, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, decide_true,
        decide_false, size_wordBytes, size_zeros, ByteArray.size_append, size_bufferRead, size_byte,
        size_memoryReadBytes, memoryReadBytes_of_size, memoryReadBytes_bufferRead, Nat.add_zero,
        Nat.add_assoc, Nat.min_def, BitVec.reduceToNat, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, Option.map_some,
        Option.map_none])) <;>
      try with_reducible rfl))

/-- One step of the block of the check, at `o + k`, with the code facts from `h`. -/
syntax "pop_step " term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| pop_step $h [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mstore_known_of_fit ?lt ?op ?fit ?gas) ?next
         case op => evm_codeR $h [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_codeR $h [$ls,*]
         case gas => evm_gas)
      | (refine' Triple.seq (mstore_known ?lt ?op ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (keccak256_known_read ?lt ?op ?read ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case read => evm_read
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known_of_fit ?lt ?op ?nz ?fit ?gas) ?next
         case op => evm_codeR $h [$ls,*]
         case fit => evm_keepBytes evm_size
         case lt => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known ?lt ?op ?nz ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))
      | evm_stepR $h [$ls,*]) <;> (try pop_mem) <;> evm_tidyK <;> pop_zeros))

/-- A write of the block that grows memory, which keeps the zeros of the growth. -/
syntax "pop_grow " term:max " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| pop_grow $h [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mstore_known_zeros ?lt ?op ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case gas => (pop_mem <;> evm_gas))
      | (refine' Triple.seq (calldatacopy_known_zeros ?lt ?op ?nz ?gas) ?next
         case lt => evm_codeR $h [$ls,*]
         case op => evm_codeR $h [$ls,*]
         case nz => evm_decide
         case gas => (pop_mem <;> evm_gas))) <;> (try pop_mem) <;>
      evm_tidyK <;> pop_zeros))

/-! ## The calldata of the call -/

variable {o : Nat} {domain : U256} {sigAt : Nat}

/-- The word that the check hashes: the domain, the chain ID, then the first 88 bytes of input. -/
abbrev popHash (domain : U256) (message : Message fork) : U256 :=
  keccak (wordBytes domain ++ (wordBytes (BitVec.ofNat 256 message.blockEnv.chainId.toNat) ++
    ⟨(bufferRead message.calldata 0 88).toArray⟩))

/-- The check hashes its message and stores the hash, for 134 gas. -/
theorem pop_hash (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    (hdom : pushData code o 32 = domain) (hfork : .shapella ≤ fork) (hgas : 134 ≤ gas) :
    Hoare fork (Known code message o [] 0 [] gas state substate returnData)
      (Known code message (o + 52) [] 288
        [(228, wordBytes (popHash domain message)), (160, zeros 68), (260, zeros 28)]
        (gas - 134) state substate returnData) := by
  iterate 14 pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED, hdom]
  pop_grow h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk.mono (by simp)

/-- The facts of memory once the head and the first two arguments are written. -/
abbrev headFacts (message : Message fork) (m : U256) : List (Nat × ByteArray) :=
  [(292, wordBytes 2264#256), (288, zeros 4), (324, zeros 28), (196, wordBytes 40#256),
    (132, ⟨(bufferRead message.calldata 48 40).toArray⟩), (100, wordBytes 40#256),
    (68, wordBytes 288#256), (36, wordBytes 192#256), (4, wordBytes 96#256),
    (0, memoryReadBytes (wordBytes (BitVec.ofNat 256 (0xde8f50a1 * 2 ^ 224))) 0 4),
    (228, wordBytes m), (172, zeros 24), (260, zeros 28)]

/-- The check writes the selector, the offsets, the key and the lengths, for 92 gas. -/
theorem pop_head (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hfork : .shapella ≤ fork) (hgas : 92 ≤ gas) :
    Hoare fork (Known code message (o + 52) [] 288
        [(228, wordBytes m), (160, zeros 68), (260, zeros 28)] gas state substate returnData)
      (Known code message (o + 102) [] 352 (headFacts message m) (gas - 92) state substate
        returnData) := by
  iterate 26 pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  pop_grow h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-- The first 2,592 bytes of the calldata of `verify(pk, message, sig)`, as the check writes them.

The message is the word `m` and eight zero bytes; the last four bytes of padding come later. -/
def callBytes (pk : ByteArray) (m : U256) (sig : ByteArray) : ByteArray :=
  memoryReadBytes (wordBytes (BitVec.ofNat 256 (0xde8f50a1 * 2 ^ 224))) 0 4 ++
    (wordBytes 96#256 ++ (wordBytes 192#256 ++ (wordBytes 288#256 ++ (wordBytes 40#256 ++
      (pk ++ (zeros 24 ++ (wordBytes 40#256 ++ (wordBytes m ++ (zeros 28 ++ (zeros 4 ++
        (wordBytes 2264#256 ++ (sig ++ zeros 4))))))))))))

/-- The key that the check reads: the 40 bytes of input from byte 48. -/
abbrev popKey (message : Message fork) : ByteArray :=
  ⟨(bufferRead message.calldata 48 40).toArray⟩

/-- The signature that the check reads: the 2,264 bytes of input from byte `sigAt`. -/
abbrev popSig (message : Message fork) (sigAt : Nat) : ByteArray :=
  ⟨(bufferRead message.calldata sigAt 2264).toArray⟩

/-- The stack of the call to the verifier: all the gas left, the address, then the ranges. -/
abbrev callStack (g : Nat) : List U256 :=
  [BitVec.ofNat 256 g, 1408972281111343184203052841954552627050088006787#256, 0, 2596#256, 0,
    32#256]

/-- The check copies the signature and pushes the operands of the call, for 462 gas. -/
theorem pop_sig (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork) (hgas : 462 ≤ gas) :
    Hoare fork (Known code message (o + 102) [] 352 (headFacts message m) gas state substate
        returnData)
      (Known code message (o + 140) (callStack (gas - 462)) 2592
        [(0, callBytes (popKey message) m (popSig message sigAt))] (gas - 462) state substate
        returnData) := by
  iterate 3 pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED, hsig]
  pop_grow h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  iterate 6 pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Triple.of_imp fun evm hk => ?_
  exact (hk.readFacts (start := 0) (length := 2592) (by pop_read)).mono fun f hf => by
    rw [List.mem_singleton.mp hf]
    exact List.mem_cons_self

end PqRegistrationsFv
