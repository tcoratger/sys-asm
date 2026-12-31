module

public import DepositFv.Calls
public import DepositFv.RegistryBlocks
public import SystemRegistryFv.Safe

/-!
# What the two calls of the registry do, by the proof of the registry

- The read returns the word of the key, and changes nothing.
- The write needs a grant of the deposit contract, and sets the word of the key.
- Both follow from the safety of the registry, at any gas and under any meter.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (valueSlot authoritySlot call_safe_meter callOf Request.write)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {state after : TransactionState} {substate afterLogs : Substate} {returned : ByteArray}
  {caller child : Evm fork M} {msg : Message fork} {key word : U256}

/-- Memory that holds the bytes of a word loads that word. -/
private theorem loadWord_of_holds {memory : ByteArray} {start : Nat} {word : U256}
    (h : Holds memory start (wordBytes word)) : loadWord memory start 32 = word := by
  obtain ⟨fit, read⟩ := h
  rw [size_wordBytes] at fit read
  rw [memoryReadBytes_eq_bufferBytes fit, ← wordBytes_loadWord_eq_bufferBytes] at read
  rw [← loadWord_wordBytes (loadWord memory start 32), read, loadWord_wordBytes]

/-- The input of the read has 36 bytes. -/
theorem size_readInput (key : U256) : (readInput key).size = 36 := by
  rw [readInput, ByteArray.size_append, size_wordBytes]; rfl

/-- The input of the write has 68 bytes. -/
theorem size_writeInput (key word : U256) : (writeInput key word).size = 68 := by
  rw [writeInput, ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_wordBytes]
  rfl

/-- The registry decodes the input of the read as `getValue(key)`. -/
theorem decode_readInput (key : U256) :
    SystemRegistryFv.decode (readInput key) = some (.getValue key) := by
  have selector : (readInput key).extract 0 4 = SystemRegistryFv.GET_VALUE_SELECTOR :=
    ByteArray.extract_append_eq_left rfl
  have word : loadWord (readInput key) 4 32 = key :=
    loadWord_of_holds (holds_self (readInput key)).right
  simp only [SystemRegistryFv.decode, size_readInput, selector, word, and_self, ite_true]

/-- The registry decodes the input of the write as `setValue(key, word)`. -/
theorem decode_writeInput (key word : U256) :
    SystemRegistryFv.decode (writeInput key word) = some (.setValue key word) := by
  have selector : (writeInput key word).extract 0 4 = SystemRegistryFv.SET_VALUE_SELECTOR :=
    ByteArray.extract_append_eq_left rfl
  have words := (holds_self (writeInput key word)).right
  have first : loadWord (writeInput key word) 4 32 = key := loadWord_of_holds words.left
  have second : loadWord (writeInput key word) 36 32 = word := by
    have held := words.right
    rw [size_wordBytes] at held
    exact loadWord_of_holds held
  have other : SystemRegistryFv.SET_VALUE_SELECTOR ≠ SystemRegistryFv.GET_VALUE_SELECTOR := by
    decide
  simp only [SystemRegistryFv.decode, size_writeInput, selector, first, second, other, false_and,
    and_self, ite_true, ite_false]

/-- A read that succeeds returned the word of the key, with no other effect. -/
theorem read_answered (hfork : .shapella ≤ fork) (free : NoPrecompileAt message REGISTRY_ADDRESS)
    (hcode : state.getCode (state.getAccount REGISTRY_ADDRESS).codeHash = .ok SystemRegistryFv.CODE)
    (answered : Answered .staticcall message state substate REGISTRY_ADDRESS SystemRegistryFv.CODE
      (readInput key) caller msg child after afterLogs returned) :
    returned = wordBytes (storageOf state REGISTRY_ADDRESS (valueSlot key)) ∧
      TransactionState.ReadsAs after state ∧ afterLogs.logs = substate.logs := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨-, reads, sameLogs⟩ := answered.static paris hcode
  obtain ⟨sent, callerState, ends, ok, rfl, logs, rfl⟩ := answered
  obtain ⟨meter, held, ended, run, rfl⟩ := ends (by rw [sent.target]; rfl)
  obtain ⟨outcome, called, ⟨-, output, -⟩, -⟩ := (call_safe_meter hfork sent.code
    (sent.precompileAddress_eq_none free) (by rw [sent.calldata, size_readInput]; decide) run).1 ok
  rw [callOf, sent.value, sent.calldata, sent.currentTarget, callerState,
    SystemRegistryFv.call, decode_readInput] at called
  cases called
  exact ⟨output, reads, sameLogs⟩

/-- A write that succeeds had a grant, and set the word of the key, with no other effect. -/
theorem write_answered (hfork : .shapella ≤ fork) (free : NoPrecompileAt message REGISTRY_ADDRESS)
    (answered : Answered .call message state substate REGISTRY_ADDRESS SystemRegistryFv.CODE
      (writeInput key word) caller msg child after afterLogs returned) :
    storageOf state REGISTRY_ADDRESS (authoritySlot message.currentTarget) = 1 ∧
      message.isStatic = false ∧ returned = .empty ∧
      WritesStorage REGISTRY_ADDRESS
        (setSlot (storageOf state REGISTRY_ADDRESS) (valueSlot key) word) state after ∧
      afterLogs.logs = substate.logs := by
  obtain ⟨sent, callerState, ends, ok, rfl, logs, rfl⟩ := answered
  obtain ⟨meter, held, ended, run, rfl⟩ := ends (by rw [sent.target]; rfl)
  obtain ⟨outcome, called, ⟨-, output, writes, noLogs, -⟩, mayWrite⟩ := (call_safe_meter hfork
    sent.code (sent.precompileAddress_eq_none free)
    (by rw [sent.calldata, size_writeInput]; decide) run).1 ok
  rw [callOf, sent.value, sent.calldata, sent.currentTarget, sent.caller, callerState,
    SystemRegistryFv.call, decode_writeInput] at called
  rw [sent.currentTarget, callerState] at writes
  have same : storageOf (calledState state message REGISTRY_ADDRESS) REGISTRY_ADDRESS =
    storageOf state REGISTRY_ADDRESS := rfl
  simp only [same, ne_eq, not_true_eq_false, ite_false, Option.bind_some, Request.write,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at called
  obtain ⟨_, ⟨grant, rfl⟩, rfl⟩ := called
  refine ⟨grant, by simpa [sent.isStatic] using mayWrite rfl, output, writes, ?_⟩
  rw [logs, noLogs]
  exact Array.append_empty

end DepositFv
