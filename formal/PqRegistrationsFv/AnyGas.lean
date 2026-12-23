module

public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.VerifierAnyGas
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.CallSteps
public import EthLib.Execution.Proofs.Evm.Logic.FaultTables
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Logic.Call
public import EthLib.Execution.Proofs.Evm.Call.BlockState

/-!
# The end of a message to a contract, under any gas meter

- A message to a contract ends as the run of its code, rolled back on an error.
- The frame that ends it is safe for an add function when the run of the code is.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-! ## The ends of a call -/

/-- What the EIP's add function asks of the frame that ends a call, at any gas.

- With no error: the EIP accepts, and the frame returns nothing, writes the queue and logs.
- With an error: the state reads as at the start, and the output is empty.
- The consumers of a frame with an error drop its logs. -/
def AddSafe (add : Option ((U256 → U256) × ByteArray)) (message : Message fork)
    (state : TransactionState) (substate : Substate) {Meter : Type} [GasMeter Meter]
    (ended : Evm fork Meter) : Prop :=
  (ended.error = none →
    match add with
    | some (store, data) =>
      ended.output = .empty ∧ WritesStorage message.currentTarget store state ended.state ∧
        ended.substate.logs = substate.logs.push
          { address := message.currentTarget, topics := [], data := data }
    | none => False) ∧
  (ended.error ≠ none → TransactionState.ReadsAs ended.state state ∧ ended.output = .empty)

/-- The add function of the validator contract on a message. -/
abbrev addV (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- The add function of the builder contract on a message. -/
abbrev addB (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- From Paris, a message to code ends as the run of its frame, rolled back on an error.

With no value, the frame starts from the state and the substate of the message.

That holds for any lawful meter of gas. -/
theorem processMessage_frame {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .paris ≤ fork) (hself : precompileAddress fork message = none)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ∃ S ss stopped, ∃ within : GasMeter.gasHeld meter ≤ message.gas,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss meter) within = .ok stopped ∧
      ended.val = rollbackOnError state stopped ∧
        (message.value = 0 → S = state ∧ ss = substate) := by
  -- The run of the frame gives the end of the message.
  have ended_of : ∀ {S ss}, (processMessage fork message state substate meter held).map
      Subtype.val = (runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message S ss meter) held).map
          (rollbackOnError state) → (message.value = 0 → S = state ∧ ss = substate) →
      ∃ S ss stopped, ∃ within : GasMeter.gasHeld meter ≤ message.gas,
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message S ss meter) within = .ok stopped ∧
        ended.val = rollbackOnError state stopped ∧
          (message.value = 0 → S = state ∧ ss = substate) := by
    intro S ss hmap hval
    rw [hrun] at hmap
    revert hmap
    cases hr : runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message S ss meter) held with
    | error e => intro hmap; cases hmap
    | ok stopped =>
      intro hmap
      exact ⟨S, ss, stopped, held, hr, Except.ok.inj hmap, hval⟩
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · cases hmove : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value with
    | error e =>
      have hv : ¬message.value = 0#256 := transfers.2
      rw [processMessage_unfold] at hrun
      simp [Except.map, transfers, hv, bind, Except.bind, Except.mapError, hmove] at hrun
    | ok movedState =>
      exact ended_of (processMessage_map_val_value transfers hmove hself rfl)
        fun hv => absurd hv transfers.2
  · refine ended_of (processMessage_map_val transfers hself rfl) fun _ => ⟨?_, rfl⟩
    exact startState_of_paris hfork message state

/-- The frame that ends a message meets the safety of an add function, from its stopped frame.

With no error, the stopped frame does what the add function says.
With an error, the rollback gives back the state of the message, and keeps the empty output.

That holds for any lawful meter of gas. -/
theorem addSafe_of_frame {add : Option ((U256 → U256) × ByteArray)} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {stopped : Evm fork Meter}
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hend : ended.val = rollbackOnError state stopped)
    (hgood : stopped.error = none →
      match add with
      | some (store, data) =>
        stopped.output = .empty ∧ WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => False)
    (hbad : stopped.error ≠ none → stopped.output = .empty) :
    AddSafe add message state substate ended.val := by
  have hb := blockState_processMessage hrun
  rw [hend] at hb ⊢
  by_cases herr : stopped.error = none
  · simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ⟨fun _ => hgood herr, fun h => absurd herr h⟩
  · have hsome : stopped.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
    simp only [rollbackOnError, hsome, ite_true] at hb ⊢
    exact ⟨fun h => absurd h herr, fun _ => ⟨TransactionState.readsAs_restoreTxState hb, hbad herr⟩⟩

end PqRegistrationsFv
