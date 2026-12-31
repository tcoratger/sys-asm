module

public import DepositFv.Checks

/-!
# The run of the code around its two calls of the registry

- The code asks the registry for the word of a key, then compares it with 0 or with 1.
- It asks the registry to set the word of the key to a word of its stack.
- Each call must succeed, and return exactly what the interface of the registry says.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {start gas size : Nat}
  {role : Role} {state : TransactionState} {substate : Substate} {returnData : ByteArray}
  {facts : List (Nat × ByteArray)}

/-- The stack of the read of the registry, below the gas that it sends. -/
abbrev readStack : List U256 := [0x8395, 0, 36, 2784, 32]

/-- The stack of the write to the registry, below the gas that it sends. -/
abbrev writeStack : List U256 := [0x8395, 0, 0, 68, 0, 0]

/-- The registry key that the code computes from the input. -/
abbrev inputKey (input : ByteArray) (role : Role) : U256 :=
  occupancyKey role (readBytes input 1 40)

/-- The calldata of `getValue(key)`. -/
def readInput (key : U256) : ByteArray := SystemRegistryFv.GET_VALUE_SELECTOR ++ wordBytes key

/-- The calldata of `setValue(key, word)`. -/
def writeInput (key word : U256) : ByteArray :=
  SystemRegistryFv.SET_VALUE_SELECTOR ++ (wordBytes key ++ wordBytes word)

/-- The word of the read starts with the selector of `getValue(bytes32)`. -/
theorem readSelector_word : memoryReadBytes (wordBytes
      0x6984394000000000000000000000000000000000000000000000000000000000#256) 0 4 =
    SystemRegistryFv.GET_VALUE_SELECTOR := by
  decide +kernel

/-- The word of the write starts with the selector of `setValue(bytes32,bytes32)`. -/
theorem writeSelector_word : memoryReadBytes (wordBytes
      0x15459db900000000000000000000000000000000000000000000000000000000#256) 0 4 =
    SystemRegistryFv.SET_VALUE_SELECTOR := by
  decide +kernel

/-! ## The read of the word of a key -/

/-- The code hashes the key of the input, and writes the calldata of the read.

Memory is empty, or as the call of the verifier leaves it. -/
theorem lookup_run (lookups : LookupAt code start role) (hfork : .shapella ≤ fork)
    (hsize : size = 0 ∨ size = 2688) (hgas : 1000 ≤ gas) :
    HoareG fork (Known code message start [] size [] gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 1000 ∧ Known code message (start + 103) readStack (max size 2656)
        [(0, readInput (inputKey message.calldata role)),
          (2624, wordBytes (inputKey message.calldata role))] g state substate returnData z) := by
  have h := lookups.block
  have h1 := lookups.domain
  rw [readInput, ← readSelector_word]
  rcases hsize with rfl | rfl <;>
    iterate 24 block_stepG h LOOKUP [h1]
  all_goals
    refine Triple.of_imp fun z hz => ⟨_, ?_, (hz.readFacts (start := 0) (length := 36)
      (by evm_read)).mono fun fact hf => ?_⟩
    · omega
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hf]
        exact .tail _ (.tail _ (.tail _ List.mem_cons_self))

/-- The code goes on when the read succeeded, and returned one word. -/
theorem looked_run (lookups : LookupAt code start role) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {flag : U256} :
    HoareG fork (Known code message (start + 105) [flag] size facts gas state substate returnData)
      (Checked (callError 32#256 flag returnData = 0)
        (fun z => ∃ g, gas ≤ g + 100 ∧
          Known code message (start + 115) [] size facts g state substate returnData z)) := by
  have h := lookups.block
  block_stepG h LOOKUP
  refine Triple.seq (Known.of_atG fun _ => returndatasizeG (Nat.le_trans (by decide) hfork)
    (by block_code h LOOKUP) (by block_code h LOOKUP) (by omega)
    (by simp [STACK_LIMIT])) ?_
  rw [show start + 106 + 1 = start + 107 from rfl]
  iterate 4 block_stepG h LOOKUP
  refine Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ =>
    Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · block_code h LOOKUP
  · block_code h LOOKUP

/-- The code goes on when the word of the key is 0. -/
theorem unused_run (unused : UnusedAt code start) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {word : U256} :
    HoareG fork (Known code message start [] size ((2784, wordBytes word) :: facts) gas state
        substate returnData)
      (Checked (word = 0) (fun z => ∃ g, gas ≤ g + 100 ∧ Known code message (start + 8) [] size
        ((2784, wordBytes word) :: facts) g state substate returnData z)) := by
  have h := unused.block
  iterate 3 block_stepG h UNUSED
  refine Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ =>
    Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · block_code h UNUSED
  · block_code h UNUSED

/-- The code goes on when the word of the key is 1. -/
theorem used_run (used : UsedAt code start) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {word : U256} :
    HoareG fork (Known code message start [] size ((2784, wordBytes word) :: facts) gas state
        substate returnData)
      (Checked (bitwiseXor 1#256 word = 0) (fun z => ∃ g, gas ≤ g + 100 ∧
        Known code message (start + 11) [] size ((2784, wordBytes word) :: facts) g state substate
          returnData z)) := by
  have h := used.block
  iterate 5 block_stepG h USED
  refine Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ =>
    Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · block_code h USED
  · block_code h USED

/-! ## The write of the word of a key -/

/-- The code writes the calldata of the write, up to the check that the registry has a code. -/
theorem writeInput_run (writes : WriteAt code start) (hfork : .shapella ≤ fork)
    (hsize : 2816 ≤ size) (hgas : 100 ≤ gas) {key word : U256} :
    HoareG fork (Known code message start [word] size [(2624, wordBytes key)] gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧ Known code message (start + 48) [0x8395] size
        [(0, writeInput key word)] g state substate returnData z) := by
  have h := writes.block
  rw [writeInput, ← writeSelector_word]
  iterate 10 block_stepG h WRITE
  refine Triple.of_imp fun z hz => ⟨_, ?_, (hz.readFacts (start := 0) (length := 68)
    (by evm_read)).mono fun fact hf => ?_⟩
  · omega
  · rw [List.mem_singleton.mp hf]
    exact List.mem_cons_self

/-- The code checks that the registry has a code, and pushes the operands of the write.

The registry holds a code of fewer than `2^256` bytes that is not empty. -/
theorem codeSize_run (writes : WriteAt code start)
    (hfork : .shapella ≤ fork) (hgas : 5000 ≤ gas) {registryCode : ByteArray}
    (hcode : state.getCode (state.getAccount REGISTRY_ADDRESS).codeHash = .ok registryCode)
    (hsize : BitVec.ofNat 256 registryCode.size ≠ 0) :
    HoareG fork (Known code message (start + 48) [0x8395] size facts gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 5000 ∧ Known code message (start + 63) writeStack size facts g
        (state.recordAccountRead REGISTRY_ADDRESS)
        { substate with accessedAddresses := substate.accessedAddresses.insert REGISTRY_ADDRESS }
        returnData z) := by
  have h := writes.block
  have address : EthLib.Base.toAddressMasked 0x8395 = REGISTRY_ADDRESS := by decide +kernel
  have price : externalBaseCost fork
      (AccessKind.of REGISTRY_ADDRESS substate.accessedAddresses) ≤ 3100 := by
    unfold externalBaseCost accountAccessCost
    cases AccessKind.of REGISTRY_ADDRESS substate.accessedAddresses <;> repeat' split
    all_goals decide
  refine Triple.seq (Known.of_atG fun _ => extcodesize_of_berlin_leG
    (Nat.le_trans (by decide) hfork)
    (by block_code h WRITE) (by block_code h WRITE)
    (by rw [address]; exact hcode) rfl (by rw [address]; omega)) ?_
  rw [address, show start + 48 + 1 = start + 49 from rfl]
  generalize hleft : gas - externalBaseCost fork _ = left
  iterate 2 block_stepG h WRITE
  refine Triple.seq (Known.of_atG fun _ => jumpi_of_eq_zeroG
    (by block_code h WRITE) (by block_code h WRITE) (by omega)
    (by simpa [isZero] using hsize)) ?_
  rw [show start + 53 + 1 = start + 54 from rfl]
  iterate 6 block_stepG h WRITE
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The code goes on when the write succeeded and returned nothing. -/
theorem written_run (writes : WriteAt code start) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {flag : U256} :
    HoareG fork (Known code message (start + 65) [flag] size [] gas state substate returnData)
      (Checked (bitwiseOr (BitVec.ofNat 256 returnData.size) (isZero flag) = 0)
        (fun z => ∃ g, gas ≤ g + 100 ∧ Known code message (start + 72) [] size [] g state
          substate returnData z)) := by
  have h := writes.block
  block_stepG h WRITE
  refine Triple.seq (Known.of_atG fun _ => returndatasizeG (Nat.le_trans (by decide) hfork)
    (by block_code h WRITE) (by block_code h WRITE) (by omega)
    (by simp [STACK_LIMIT])) ?_
  rw [show start + 66 + 1 = start + 67 from rfl]
  iterate 2 block_stepG h WRITE
  refine Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ =>
    Triple.of_imp fun z hz => ⟨_, by omega, hz⟩
  · block_code h WRITE
  · block_code h WRITE

end DepositFv
