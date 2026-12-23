module

public import PqRegistrationsFv.Verifier
public import PqRegistrationsFv.Layout
public import EthLib.Execution.Proofs.Evm.Logic.Relocated
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter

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

/-- One step of the block of the check, with the facts of the code. -/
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

The message is the hashed word and eight zero bytes; the last four bytes of padding come later. -/
def callBytes (pk : ByteArray) (m : U256) (sig : ByteArray) : ByteArray :=
  memoryReadBytes (wordBytes (BitVec.ofNat 256 (0xde8f50a1 * 2 ^ 224))) 0 4 ++
    (wordBytes 96#256 ++ (wordBytes 192#256 ++ (wordBytes 288#256 ++ (wordBytes 40#256 ++
      (pk ++ (zeros 24 ++ (wordBytes 40#256 ++ (wordBytes m ++ (zeros 28 ++ (zeros 4 ++
        (wordBytes 2264#256 ++ (sig ++ zeros 4))))))))))))

/-- The key that the check reads: the 40 bytes of input from byte 48. -/
abbrev popKey (message : Message fork) : ByteArray :=
  ⟨(bufferRead message.calldata 48 40).toArray⟩

/-- The signature that the check reads: the 2,264 bytes of input from its offset. -/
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

/-- Zero bytes then zero bytes are zero bytes. -/
theorem zeros_append (a b : Nat) : zeros a ++ zeros b = zeros (a + b) := by
  apply ByteArray.ext
  simp [zeros, Array.replicate_append_replicate]

/-- Zero bytes then zero bytes, before more bytes. -/
theorem zeros_append_assoc (a b : Nat) (rest : ByteArray) :
    zeros a ++ (zeros b ++ rest) = zeros (a + b) ++ rest := by
  rw [← ByteArray.append_assoc, zeros_append]

/-- The selector that the check writes is the selector of `verify(bytes,bytes,bytes)`. -/
theorem selector_eq :
    memoryReadBytes (wordBytes (BitVec.ofNat 256 (0xde8f50a1 * 2 ^ 224))) 0 4 = VERIFY_SELECTOR := by
  decide +kernel

/-- The bytes that the check writes, with four zero bytes more, are the ABI calldata of `verify`. -/
theorem callBytes_append {pk sig : ByteArray} (hpk : pk.size = 40) (hsig : sig.size = 2264)
    (m : U256) :
    callBytes pk m sig ++ zeros 4 = verifyCalldata pk (wordBytes m ++ zeros 8) sig := by
  simp only [callBytes, verifyCalldata, abiBytes, hpk, hsig, ByteArray.size_append, size_wordBytes,
    size_zeros, selector_eq, ByteArray.append_assoc, zeros_append, zeros_append_assoc,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub]

/-! ## The call -/

/-- The address word that the check pushes is the address of the verifier. -/
theorem toAddressMasked_verifier :
    EthLib.Base.toAddressMasked 1408972281111343184203052841954552627050088006787#256 =
      LEANXMSS_VERIFIER_ADDRESS := by
  decide +kernel

/-- The code of the verifier is no delegation indicator, as it does not have 23 bytes. -/
theorem delegatedAddress_verifier : delegatedAddress Verifier.CODE = none := by
  simp [delegatedAddress, isValidDelegation, Verifier.CODE, Verifier.CODE_SIZE, NatCode.size_ofNat,
    DELEGATION_SIZE]

/-- The calldata of the call, from memory that holds the bytes of the check, grown by 32. -/
theorem calldata_of_callBytes {memory pk sig : ByteArray} {m : U256} (hpk : pk.size = 40)
    (hsig : sig.size = 2264) (hsize : memory.size = 2592)
    (hold : Holds memory 0 (callBytes pk m sig)) :
    memoryReadBytes (memoryExtend memory 32) 0 2596 =
      verifyCalldata pk (wordBytes m ++ zeros 8) sig := by
  have hcs : (callBytes pk m sig).size = 2592 := by
    simp only [callBytes, ByteArray.size_append, size_wordBytes, size_zeros, hpk, hsig]
    rw [size_memoryReadBytes (by rw [size_wordBytes]; decide)]
  have hz := holds_memoryExtend_zeros memory 32
  rw [hsize, show zeros 32 = zeros 4 ++ zeros 28 by rw [zeros_append], ← hcs,
    ← Nat.zero_add (callBytes pk m sig).size] at hz
  have hall := (hold.memoryExtend 32).append hz.left
  rw [← callBytes_append hpk hsig, ← hall.2]
  simp [hcs]

/-- A call to an account pays at most 3,000 for the access, the cold price from Glamsterdam. -/
theorem callBaseCost_le (fork : Fork) (access : AccessKind) : callBaseCost fork access ≤ 3000 := by
  unfold callBaseCost accountAccessCost
  cases access <;> repeat' split
  all_goals decide

/-- The call that forwards all its gas gives the verifier its gas, and costs at most its own. -/
theorem callGas_bounds {fork : Fork} (hfork : .shapella ≤ fork) {extra : Nat} (hextra : extra ≤ 3000)
    (hgas : 3004 + 20163 ≤ gas) :
    VERIFIER_GAS ≤ (messageCallGas fork 0 gas gas 4 extra).subCall ∧
      (messageCallGas fork 0 gas gas 4 extra).cost + 4 ≤ gas ∧
      (messageCallGas fork 0 gas gas 4 extra).cost =
        (messageCallGas fork 0 gas gas 4 extra).subCall + extra := by
  have htw : fork ≥ .tangerineWhistle := Nat.le_trans (by decide) hfork
  simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, VERIFIER_GAS,
    ite_eq_left (And.intro htw (show extra + 4 ≤ gas by omega)), ite_true, Nat.add_zero,
    and_true]
  rw [Nat.min_def]
  split <;> omega

/-- The most gas that the call costs the frame: the access, the growth of memory, the verifier. -/
def CALL_COST : Nat := 3004 + VERIFIER_GAS

/-- The word that the verifier answers to the calldata of the check. -/
abbrev verdictWord (verdict : ByteArray → Bool) (pk : ByteArray) (m : U256) (sig : ByteArray) :
    U256 :=
  if verdict (verifyCalldata pk (wordBytes m ++ zeros 8) sig) then 1 else 0

/-- The memory that the call starts from: 2,592 bytes that begin with the bytes of the check. -/
abbrev CallMemory (pk : ByteArray) (m : U256) (sig : ByteArray) : Type :=
  { memory : ByteArray // memory.size = 2592 ∧ Holds memory 0 (callBytes pk m sig) }

/-- The check calls the verifier, which answers its verdict, and sends no other message.

The runner may fail only on the message to the verifier. -/
theorem pop_callOn {verdict : ByteArray → Bool} {pk sig : ByteArray} {m : U256}
    (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    (hpk : pk.size = 40) (hsz : sig.size = 2264)
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hgas : 3004 + 20163 ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage
      (Known code message (o + 140) (callStack gas) 2592 [(0, callBytes pk m sig)] gas state
        substate returnData)
      fun evm => ∃ g ss, gas ≤ g + CALL_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 141) [1] 2624 [(0, wordBytes (verdictWord verdict pk m sig))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (verdictWord verdict pk m sig)) evm := by
  refine HoareOn.of_exists
    (R := fun (x : CallMemory pk m sig) evm =>
      Known code message (o + 140) (callStack gas) 2592 [(0, callBytes pk m sig)] gas state
        substate returnData evm ∧ evm.memory = x.1)
    (fun evm hk => ⟨⟨evm.memory, hk.2.1, hk.2.2.2 _ List.mem_cons_self⟩, hk, rfl⟩)
    fun ⟨memory, hsize, hold⟩ => ?_
  have hext : extendMemory memory.size [(0, 2596), (0, 32)] = ⟨4, 32⟩ := by
    rw [hsize]
    decide
  have hbase := callBaseCost_le fork
    (AccessKind.of (EthLib.Base.toAddressMasked
      1408972281111343184203052841954552627050088006787#256) substate.accessedAddresses)
  have hroute := callKindRoute (kind := .staticcall) (route := none)
    (asked := BitVec.ofNat 256 gas) (byte := 0xfa) (op := .staticcall)
    («to» := 1408972281111343184203052841954552627050088006787#256) (inputStart := 0)
    (inputSize := 2596) (outputStart := 0) (outputSize := 32) (memory := memory) (gas := gas)
    (state := state) (substate := substate) (callee := VerifiesUpToGas verdict) (rest := [])
    (returnData := returnData) (code := code) (pc := o + 140) (message := message)
    (Nat.le_trans (by decide) hfork) (h.lt (by simp [POP_BLOCK, NatCode.size_ofNat]))
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork))
    (by rw [toAddressMasked_verifier]; exact hcode) (fun _ => delegatedAddress_verifier) hdepth
    (by rw [hext]; simp only [routeCost]; omega)
  -- The message that the call sends is one to the verifier.
  have hsends : ∀ caller msg, CallSends .staticcall message memory gas state substate
      (BitVec.ofNat 256 gas) 1408972281111343184203052841954552627050088006787#256 0 (2596 : U256) 0
      (32 : U256) Verifier.CODE none caller msg → VerifierMessage caller msg := by
    rintro caller msg ⟨-, -, m1, -, -, -, mt, mca, mc, -, md, m5, m6, -, -, -, mtx⟩
    simp only [hext, toAddressMasked_verifier, routeCost, routeAddr, Nat.add_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at m1 mca md m5 hbase
    generalize callBaseCost fork _ = extra at hbase m1
    obtain ⟨hsub, -, -⟩ := callGas_bounds hfork hbase hgas
    refine ⟨mc, by simp [mt], by simp [m5], ?_, by simp [m5], by rw [m1]; exact hsub, pk,
      wordBytes m ++ zeros 8, sig, hpk, by simp [size_wordBytes], hsz,
      by rw [md]; exact calldata_of_callBytes hpk hsz hsize hold⟩
    unfold precompileAddress
    rw [mca, mtx]
    simp only [Option.bind_some]
    cases hq : message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS with
    | none => rfl
    | some address => simp [hpre address hq]
  refine (hroute.mono hsends).consequence (fun evm hp => by
    have hm : evm.memory = memory := hp.2
    rw [← hm]; exact hp.1.1) ?_
  rintro after ⟨caller, msg, child, hsend, hcallee, -, hat⟩
  have hvm := hsends caller msg hsend
  obtain ⟨s1, s2, m1, -, -, -, -, -, -, -, md, -, -, -, -, -, -⟩ := hsend
  simp only [hext, toAddressMasked_verifier, routeCost, routeState, routeSub, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at s1 s2 m1 md hat hbase
  generalize callBaseCost fork _ = extra at hbase m1 hat
  obtain ⟨-, hcost, hcs⟩ := callGas_bounds hfork hbase hgas
  obtain ⟨msg', stopped, ⟨hle, hcov⟩, ⟨herr, hout, hst, hss, hsg⟩, hchild, -, hmin⟩ :=
    hcallee hvm.1 hvm.2.1 hvm.2.2.1 hvm.2.2.2.1 hvm.2.2.2.2
  -- The verifier stops with no error, so the frame that ends the message is its stopped frame.
  -- It keeps its own gas, at least the gas of the call less the gas of the verifier.
  simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false] at hchild
  replace herr : child.error = none := by rw [hchild]
  replace hst : child.state = caller.state :=
    (congrArg Evm.state hchild).trans hst
  replace hss : child.substate = caller.substate.child :=
    (congrArg Evm.substate hchild).trans hss
  replace hsg : msg.gas - VERIFIER_GAS ≤ child.gas := by omega
  have hcd : msg.calldata = verifyCalldata pk (wordBytes m ++ zeros 8) sig := by
    rw [md]
    exact calldata_of_callBytes hpk hsz hsize hold
  replace hout : child.output = wordBytes (if verdict msg.calldata then 1 else 0) := by
    rw [hchild, show msg.calldata = msg'.calldata from (congrArg Message.calldata hcov).symm]
    exact hout
  rw [hcd] at hout
  -- The output range takes the 32 bytes of the word.
  have hw : (wordBytes (verdictWord verdict pk m sig)).extract 0 32 =
      wordBytes (verdictWord verdict pk m sig) := by
    rw [← size_wordBytes (verdictWord verdict pk m sig)]
    exact ByteArray.extract_zero_size
  simp only [herr, hout, Option.isNone_none, ite_true, size_wordBytes, BitVec.reduceToNat,
    Nat.min_self] at hat
  rw [hw] at hat
  -- The caller goes on with the state and the logs of the verifier, which are its own.
  have hS : (incorporateChild fork caller child).state =
      (state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
        message.currentTarget := by
    simp [incorporateChild, herr, hst, s1]
  have hL : (incorporateChild fork caller child).substate.logs = substate.logs := by
    simp [incorporateChild, herr, hss, s2, Substate.child, Substate.empty]
  rw [hS] at hat
  refine ⟨gas - ((messageCallGas fork 0 gas gas 4 extra).cost + 4) + child.gas, _, ?_, hL, ?_⟩
  · unfold CALL_COST
    omega
  · have hk := known_of_write (facts := [(0, callBytes pk m sig)])
      (ranges := [(0, 2596), (0, 32)]) (start := 0) (length := 32) (size := memory.size)
      (by decide) (size_wordBytes _) (by simp) rfl (by rw [hsize])
      (fun f hf => by rw [List.mem_singleton.mp hf]; exact hold) (by rw [hext]; exact hat)
    rw [hext, hsize] at hk
    exact hk.mono fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self

/-- The check calls the verifier, which answers its verdict on the calldata of the check. -/
theorem pop_call {verdict : ByteArray → Bool} {pk sig : ByteArray} {m : U256}
    (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    (hpk : pk.size = 40) (hsz : sig.size = 2264)
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hgas : 3004 + 20163 ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareUnder fork (Verifies verdict)
      (Known code message (o + 140) (callStack gas) 2592 [(0, callBytes pk m sig)] gas state
        substate returnData)
      fun evm => ∃ g ss, gas ≤ g + CALL_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 141) [1] 2624 [(0, wordBytes (verdictWord verdict pk m sig))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (verdictWord verdict pk m sig)) evm :=
  ((pop_callOn h hfork hpk hsz hcode hpre hdepth hgas hlt).assumption
    fun _ _ _ => Verifies.upToGas).toUnder

/-! ## The answer -/

/-- The check turns the answer into its error word, zero when the verifier answers one: 28 gas. -/
theorem pop_answer (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {w : U256}
    (hfork : .shapella ≤ fork) (hgas : 28 ≤ gas) :
    Hoare fork (Known code message (o + 141) [1] 2624 [(0, wordBytes w)] gas state substate
        (wordBytes w))
      (Known code message (o + 153) [bitwiseOr (bitwiseXor 1#256 w) 0#256] 2624
        [(0, wordBytes w)] (gas - 28) state substate (wordBytes w)) := by
  pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  -- The size of the return data is the size of the word.
  refine Triple.seq (Known.of_at fun _ => returndatasize (Nat.le_trans (by decide) hfork)
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) (by omega)
    (by simp [STACK_LIMIT])) ?_
  simp only [size_wordBytes, Nat.add_assoc, Nat.reduceAdd]
  iterate 8 pop_step h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-- The error word is zero exactly when the verifier accepts. -/
theorem err_eq_zero {verdict : ByteArray → Bool} {pk sig : ByteArray} {m : U256} :
    bitwiseOr (bitwiseXor 1#256 (verdictWord verdict pk m sig)) 0#256 = 0 ↔
      verdict (verifyCalldata pk (wordBytes m ++ zeros 8) sig) = true := by
  unfold verdictWord
  cases verdict (verifyCalldata pk (wordBytes m ++ zeros 8) sig) <;> decide

/-! ## The whole check -/

/-- The gas that the check needs: its writes, the access to the verifier, and the verifier. -/
def POP_GAS : Nat := 688 + 3004 + 20163

/-- The most gas that the check costs: its writes, the call, and the reading of the answer. -/
def POP_COST : Nat := 716 + CALL_COST

/-- The word that the verifier answers to the check of the input. -/
abbrev popWord (verdict : ByteArray → Bool) (domain : U256) (message : Message fork)
    (sigAt : Nat) : U256 :=
  verdictWord verdict (popKey message) (popHash domain message) (popSig message sigAt)

/-- The check builds the calldata, calls the verifier and reaches its jump with its error word.

The runner may fail only on the message to the verifier. -/
theorem pop_checkOn {verdict : ByteArray → Bool} (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    -- The block pushes the domain and the offset of the signature in the input.
    (hdom : pushData code o 32 = domain)
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork)
    -- The verifier holds its code, and no precompile shadows it.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call does not exceed the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas of the check, and the word of its gas is its gas.
    (hgas : POP_GAS ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage
      (Known code message o [] 0 [] gas state substate returnData)
      fun evm => ∃ g ss, gas ≤ g + POP_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict domain message sigAt)) 0#256] 2624
          [(0, wordBytes (popWord verdict domain message sigAt))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (popWord verdict domain message sigAt)) evm := by
  unfold POP_GAS at hgas
  -- The calldata, written with no message.
  refine HoareOn.seq (HoareOn.of_hoare ((pop_hash h hdom hfork (by omega)).seq
    ((pop_head h hfork (by omega)).seq (pop_sig h hsig hsigLt hfork (by omega))))) ?_
  -- The call.
  refine HoareOn.seq (pop_callOn h hfork (by simp [bufferRead_length])
    (by simp [bufferRead_length]) hcode hpre hdepth (by omega) (by omega)) ?_
  -- The answer, from each gas and substate after the call.
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate // gas - 134 - 92 - 462 ≤ p.1 + CALL_COST ∧
        p.2.logs = substate.logs }) evm =>
      Known code message (o + 141) [1] 2624 [(0, wordBytes (popWord verdict domain message sigAt))]
        x.1.1 ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
          message.currentTarget) x.1.2 (wordBytes (popWord verdict domain message sigAt)) evm)
    (fun _ ⟨g, ss, hg, hl, hk⟩ => ⟨⟨(g, ss), hg, hl⟩, hk⟩) fun x => ?_
  have hg := x.2.1
  unfold CALL_COST VERIFIER_GAS at hg
  refine (HoareOn.of_hoare (pop_answer h hfork (by omega))).consequence (fun _ hk => hk)
    fun evm hk => ⟨x.1.1 - 28, x.1.2, ?_, x.2.2, hk⟩
  unfold POP_COST CALL_COST VERIFIER_GAS
  omega

/-- The check builds the calldata, calls the verifier and reaches its jump with its error word. -/
theorem pop_check {verdict : ByteArray → Bool} (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    -- The block pushes the domain and the offset of the signature in the input.
    (hdom : pushData code o 32 = domain)
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork)
    -- The verifier holds its code, and no precompile shadows it.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call does not exceed the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas of the check, and the word of its gas is its gas.
    (hgas : POP_GAS ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareUnder fork (Verifies verdict) (Known code message o [] 0 [] gas state substate returnData)
      fun evm => ∃ g ss, gas ≤ g + POP_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict domain message sigAt)) 0#256] 2624
          [(0, wordBytes (popWord verdict domain message sigAt))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (popWord verdict domain message sigAt)) evm :=
  ((pop_checkOn h hdom hsig hsigLt hfork hcode hpre hdepth hgas hlt).assumption
    fun _ _ _ => Verifies.upToGas).toUnder

/-! ## The calldata of the EIP -/

/-- A read inside the input is a slice of the input. -/
theorem read_eq_extract {data : ByteArray} {start size : Nat} (h : start + size ≤ data.size) :
    (⟨(bufferRead data start size).toArray⟩ : ByteArray) = data.extract start (start + size) := by
  rw [← bufferBytes_eq]
  refine EthLib.Base.eq_of_byteAtOrZero (by simp [size_bufferBytes]; omega) fun j => ?_
  rw [byteAtOrZero_bufferBytes, EthLib.Base.byteAtOrZero_extract]
  by_cases hj : j < size
  · simp [hj, show start + j < min (start + size) data.size by omega]
  · simp [hj, show ¬start + j < min (start + size) data.size by omega]

/-- The message that the check hashes is the message of the EIP, from the key in the input. -/
theorem popHash_eq (hsize : 88 ≤ message.calldata.size) :
    wordBytes (popHash domain message) ++ zeros 8 =
      popMessage domain (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        (message.calldata.extract 0 48) (popKey message) := by
  have hread : (⟨(bufferRead message.calldata 0 88).toArray⟩ : ByteArray) =
      message.calldata.extract 0 48 ++ popKey message := by
    rw [popKey, read_eq_extract hsize, read_eq_extract (by omega),
      ByteArray.extract_append_extract]
    rfl
  rw [popMessage, popHash, hread]
  simp only [ByteArray.append_assoc]

/-- The validator check calls the verifier on the calldata of the EIP. -/
theorem pop_calldata_validator (hsize : message.calldata.size = 2394) :
    -- Left: the calldata that the code builds for the verifier, for any domain word.
    verifyCalldata (popKey message) (wordBytes (popHash domain message) ++ zeros 8)
        (popSig message 130) =
      -- Right: the ABI call of the verify function that the EIP specifies.
      -- Its first argument is the leanXMSS key, bytes 48 to 88 of the input.
      verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
        -- Its second argument is the proof-of-possession message over the chain id and both keys.
        (popMessage domain (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
        -- Its third argument is the signature, bytes 130 to 2,394.
        (message.calldata.extract 130 2394) := by
  have hkey : popKey message = (message.calldata.extract 48 128).extract 0 40 := by
    rw [popKey, read_eq_extract (by omega), ByteArray.extract_extract]
    rfl
  rw [popHash_eq (by omega), hkey, popSig, read_eq_extract (by omega)]

/-- The builder check calls the verifier on the calldata of the EIP. -/
theorem pop_calldata_builder (hsize : message.calldata.size = 2352) :
    -- Left: the calldata that the code builds for the verifier, for any domain word.
    verifyCalldata (popKey message) (wordBytes (popHash domain message) ++ zeros 8)
        (popSig message 88) =
      -- Right: the ABI call of the verify function that the EIP specifies.
      -- Its first argument is the leanXMSS key, bytes 48 to 88 of the input.
      verifyCalldata (message.calldata.extract 48 88)
        -- Its second argument is the proof-of-possession message over the chain id and both keys.
        (popMessage domain (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          (message.calldata.extract 0 48) (message.calldata.extract 48 88))
        -- Its third argument is the signature, bytes 88 to 2,352.
        (message.calldata.extract 88 2352) := by
  have hkey : popKey message = message.calldata.extract 48 88 := by
    rw [popKey, read_eq_extract (by omega)]
  rw [popHash_eq (by omega), hkey, popSig, read_eq_extract (by omega)]

end PqRegistrationsFv
