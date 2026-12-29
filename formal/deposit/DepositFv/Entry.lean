module

public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import SystemRegistryFv.Messages

/-!
# The start and the end of a message that runs a code

- The frame starts once the value of the message has moved to the contract.
- The move keeps the code of every account.
- An error rolls back the whole message, the move of the value included.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state entry : TransactionState}
  {substate entrySubstate : Substate}

/-- A message that runs a code ends as the frame of the code, rolled back on an error.

The frame starts from the state that the message enters, under any lawful meter of gas. -/
theorem processMessage_entered {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hself : precompileAddress fork message = none)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ∃ entry entrySubstate stopped, Entered fork message state substate entry entrySubstate ∧
      (∃ within : GasMeter.gasHeld meter ≤ message.gas,
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message entry entrySubstate meter) within = .ok stopped) ∧
      ended.val = rollbackOnError state stopped := by
  -- The run of the frame gives the end of the message.
  have ended_of : ∀ {entry entrySubstate},
      Entered fork message state substate entry entrySubstate →
      (processMessage fork message state substate meter held).map Subtype.val =
        (runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message entry entrySubstate meter) held).map (rollbackOnError state) →
      ∃ entry entrySubstate stopped, Entered fork message state substate entry entrySubstate ∧
        (∃ within : GasMeter.gasHeld meter ≤ message.gas,
          runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
            (startFrame message entry entrySubstate meter) within = .ok stopped) ∧
        ended.val = rollbackOnError state stopped := by
    intro entry entrySubstate entered hmap
    rw [hrun] at hmap
    revert hmap
    cases hr : runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message entry entrySubstate meter) held with
    | error e => intro hmap; cases hmap
    | ok stopped =>
      intro hmap
      exact ⟨entry, entrySubstate, stopped, entered, ⟨held, hr⟩, Except.ok.inj hmap⟩
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · cases hmove : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value with
    | error e =>
      have hv : ¬message.value = 0#256 := transfers.2
      rw [processMessage_unfold] at hrun
      simp [Except.map, transfers, hv, bind, Except.bind, Except.mapError, hmove] at hrun
    | ok moved =>
      exact ended_of (.inr ⟨transfers, hmove, rfl⟩)
        (processMessage_map_val_value transfers hmove hself rfl)
  · exact ended_of (.inl ⟨transfers, rfl, rfl⟩) (processMessage_map_val transfers hself rfl)

/-- A message whose frame stops with no error ends with that frame. -/
theorem processMessage_of_entered {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {stopped : Evm fork Meter}
    (hself : precompileAddress fork message = none)
    (entered : Entered fork message state substate entry entrySubstate)
    (run : runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
      (startFrame message entry entrySubstate meter) held = .ok stopped)
    (ok : stopped.error = none) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      ended.val = stopped := by
  have rolled : rollbackOnError state stopped = stopped := by simp [rollbackOnError, ok]
  rw [← rolled]
  rcases entered with ⟨transfers, rfl, rfl⟩ | ⟨transfers, moved, rfl⟩
  · exact SystemRegistryFv.processMessage_of_runFrame
      (fun h => processMessage_map_val transfers hself h) run
  · exact SystemRegistryFv.processMessage_of_runFrame
      (fun h => processMessage_map_val_value transfers moved hself h) run

/-- From Paris, a message with no value enters the state that it is sent from. -/
theorem entered_of_noValue (hfork : .paris ≤ fork) (value : message.value = 0) :
    Entered fork message state substate state substate :=
  .inl ⟨fun moves => moves.2 value, (SystemRegistryFv.startState_of_paris hfork _ _).symm, rfl⟩

/-- From Paris, a message enters a state with the same code at every address. -/
theorem getCode_entered (hfork : .paris ≤ fork) {address : Address} {code : ByteArray}
    (entered : Entered fork message state substate entry entrySubstate)
    (hcode : state.getCode (state.getAccount address).codeHash = .ok code) :
    entry.getCode (entry.getAccount address).codeHash = .ok code := by
  rw [Entered, SystemRegistryFv.startState_of_paris hfork] at entered
  rcases entered with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact hcode
  · rw [TransactionState.getCode_moveEther moved,
      (TransactionState.moveEther_nonce_codeHash moved address).2]
    exact hcode

end DepositFv
