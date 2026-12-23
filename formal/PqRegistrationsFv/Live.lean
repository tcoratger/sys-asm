module

public import PqRegistrationsFv.Xmss

/-!
# Liveness of the registration contracts: the parts both contracts share

- The only message of a call is the one to the verifier, and the interpreter never fails on it.
- A call whose frame stops as the EIP says ends as the EIP says, rolled back on a revert.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)

variable {fork : Fork}

/-! ## The ends of a call -/

/-- What the EIP's add function `add` asks of the frame `ended` that ends a call, with enough gas.

- When the EIP accepts: no error, no output, the writes of the queue and the log.
- Otherwise: a revert with no output, and the state reads as at the start. -/
def AddLive (add : Option ((U256 → U256) × ByteArray)) (message : Message fork)
    (state : TransactionState) (substate : Substate) {Meter : Type} [GasMeter Meter]
    (ended : Evm fork Meter) : Prop :=
  match add with
  | some (store, data) =>
    ended.error = none ∧ ended.output = .empty ∧
      WritesStorage message.currentTarget store state ended.state ∧
      ended.substate.logs = substate.logs.push
        { address := message.currentTarget, topics := [], data := data }
  | none => ended.error = some .revert ∧ ended.output = .empty ∧
      TransactionState.ReadsAs ended.state state

/-- A frame that ends a call as the EIP's add function `add` says has no error exactly when `add`
accepts. -/
theorem AddLive.ok_iff {add : Option ((U256 → U256) × ByteArray)} {message : Message fork}
    {state : TransactionState} {substate : Substate} {Meter : Type} [GasMeter Meter]
    {ended : Evm fork Meter} (h : AddLive add message state substate ended) :
    ended.error = none ↔ add.isSome := by
  unfold AddLive at h
  split at h <;> simp only [Option.isSome_some, Option.isSome_none]
  · exact iff_of_true h.1 trivial
  · exact iff_of_false (by rw [h.1]; nofun) (by simp)

/-- The value moves when the message sends it: the caller checked the balance. -/
abbrev ValueMoves (message : Message fork) (state : TransactionState) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 →
    ∃ moved, (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value = .ok moved

/-! ## The message to the verifier -/

/-- The interpreter never fails on a message to the verifier.

The message has the gas of the verifier, and the verifier stops with that gas. -/
theorem processRunner_ne_error (hfork : .shapella ≤ fork) (bound : Nat) {caller : Evm fork Nat}
    {message : Message fork} (lt : message.gas < bound) (e : EvmError)
    (h : VerifierMessage caller message) :
    processRunner (Meter := Nat) fork bound caller message lt ≠ .error e := by
  obtain ⟨hcode, htarget, noValue, noPrecompile, -, hgas, pk, signed, sig, hpk, hsigned, hsig,
    hdata⟩ := h
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht]
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  obtain ⟨stopped, hrun, -⟩ := (LeanXmssFv.answers (state := startState fork message caller.state)
    (substate := caller.substate.child) (returnData := .empty) hfork hsize
    (verifier_gas_eq ▸ hgas)).runFrame (bound := message.gas)
    (runChild := processRunner fork message.gas)
    (at_startFrame (hcode.trans verifier_code_eq) _ _) (Nat.le_refl _)
  have hmap := processMessage_map_val (state := caller.state) noValue noPrecompile hrun
  intro herr
  rw [herr] at hmap
  cases hmap

/-! ## From the frame to the message -/

section Message

variable {message : Message fork} {state : TransactionState} {substate : Substate}
  {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- A message to code ends with a frame when the run of its frame stops.

The frame that ends it is the stopped frame, rolled back on a failure.

That holds for any lawful meter of gas. -/
theorem processMessage_of_runFrame {S : TransactionState} {ss : Substate}
    {stopped : Evm fork Meter}
    (hmap : ∀ {result : Except EvmError (Evm fork Meter)},
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = result →
      (processMessage (Meter := Meter) fork message state substate).map Subtype.val =
        result.map (rollbackOnError state))
    (hrun : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas)
      (startFrame message S ss (GasMeter.start message.gas message.reservoir))
      (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped) :
    ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
      ended.val = rollbackOnError state stopped := by
  have h := hmap hrun
  cases hp : processMessage (Meter := Meter) fork message state substate with
  | error e => rw [hp] at h; cases h
  | ok ended => rw [hp] at h; exact ⟨ended, rfl, Except.ok.inj h⟩

/-- A message that ends with a frame rolled back from a revert with no output reverts.

Its state reads as the state it started from, for any lawful meter of gas. -/
theorem addLive_none_of_revert
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {stopped : Evm fork Meter}
    (hrun : processMessage (Meter := Meter) fork message state substate = .ok ended)
    (hend : ended.val = rollbackOnError state stopped) (herr : stopped.error = some .revert)
    (hout : stopped.output = .empty) :
    AddLive none message state substate ended.val := by
  have hb := blockState_processMessage hrun
  rw [hend] at hb ⊢
  simp only [rollbackOnError, herr, Option.isSome_some, ite_true] at hb ⊢
  exact ⟨rfl, hout, TransactionState.readsAs_restoreTxState hb⟩

/-- A message to the code of a contract ends as the EIP's add function `add` says.

- With a value, `add` accepts none, and the code reverts with no output from any start.
- With none, the frame of the message stops as `add` says.

That holds for any lawful meter of gas. -/
theorem addLive_of_frame_meter {add : Option ((U256 → U256) × ByteArray)}
    -- From Paris, a message starts from the state of its caller.
    (hfork : .paris ≤ fork)
    -- The code address of the message is no precompile.
    (hself : precompileAddress fork message = none)
    -- A message with value moves it.
    (hmove : ValueMoves message state)
    -- With no value, the frame of the message stops as `add` says.
    (hzero : message.value = 0 → ∃ stopped : Evm fork Meter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped ∧
      match add with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none =>
        TransactionState.ReadsAs stopped.state state ∧ stopped.error = some .revert ∧
          stopped.output = .empty)
    -- With a value, the code reverts with no output, from any state and substate.
    (hvalue : message.value ≠ 0 → add = none ∧ ∀ S ss, ∃ stopped : Evm fork Meter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty) :
    ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
      AddLive add message state substate ended.val := by
  have hstart := startState_of_paris hfork message state
  by_cases hv : message.value = 0
  · -- No value: the frame starts from the state and the substate of the message.
    have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) :=
      fun h => h.2 hv
    obtain ⟨stopped, hrun, hpost⟩ := hzero hv
    rw [← hstart] at hrun
    obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
      (fun h => processMessage_map_val noValue hself h) hrun
    refine ⟨ended, hpm, ?_⟩
    rcases add with _ | ⟨store, data⟩
    · exact addLive_none_of_revert hpm hend hpost.2.1 hpost.2.2
    · obtain ⟨herr, hout, hw, hl⟩ := hpost
      rw [hend]
      simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact ⟨herr, hout, hw, hl⟩
  · -- A value: the add function accepts none, and the code reverts.
    obtain ⟨hadd, hrev⟩ := hvalue hv
    subst hadd
    by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
    · obtain ⟨moved, hmoved⟩ := hmove transfers.1 transfers.2
      obtain ⟨stopped, hrun, herr, hout⟩ := hrev moved
        { substate with
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
      obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
        (fun h => processMessage_map_val_value transfers hmoved hself h) hrun
      exact ⟨ended, hpm, addLive_none_of_revert hpm hend herr hout⟩
    · obtain ⟨stopped, hrun, herr, hout⟩ := hrev (startState fork message state) substate
      obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
        (fun h => processMessage_map_val transfers hself h) hrun
      exact ⟨ended, hpm, addLive_none_of_revert hpm hend herr hout⟩

/-- A message to the code of a contract ends as the EIP's add function `add` says.

- With a value, `add` accepts none, and the code reverts with no output from any start.
- With none, the frame of the message stops as `add` says. -/
theorem addLive_of_frame {add : Option ((U256 → U256) × ByteArray)}
    -- From Paris, a message starts from the state of its caller.
    (hfork : .paris ≤ fork)
    -- The code address of the message is no precompile.
    (hself : precompileAddress fork message = none)
    -- A message with value moves it.
    (hmove : ValueMoves message state)
    -- With no value, the frame of the message stops as `add` says.
    (hzero : message.value = 0 → ∃ stopped : Evm fork Nat,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      match add with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none stopped)
    -- With a value, the code reverts with no output, from any state and substate.
    (hvalue : message.value ≠ 0 → add = none ∧ ∀ S ss, ∃ stopped : Evm fork Nat,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      AddLive add message state substate ended.val :=
  addLive_of_frame_meter hfork hself hmove hzero hvalue

end Message

end PqRegistrationsFv
