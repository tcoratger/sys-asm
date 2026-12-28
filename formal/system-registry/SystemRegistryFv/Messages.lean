module

public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger

/-!
# From the frame of a code to its message

- A message to code ends as the run of its frame, rolled back on an error.
- A frame under a meter is seen through counters of arbitrarily large gas.
- A specification under one counter runs a covering frame under the state gas meter.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-! ## The end of a message -/

/-- From Paris, a message starts from the state of its caller. -/
theorem startState_of_paris (hfork : .paris ≤ fork) (message : Message fork)
    (state : TransactionState) : startState fork message state = state := by
  exact ite_eq_right fun h => absurd hfork (Nat.not_le.mpr h)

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

/-- The value moves when the message sends it: the caller checked the balance. -/
abbrev ValueMoves (message : Message fork) (state : TransactionState) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 →
    ∃ moved, (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value = .ok moved

/-- A message to code ends with a frame when the run of its frame stops.

The frame that ends it is the stopped frame, rolled back on a failure.

That holds for any lawful meter of gas, and any meter that the message starts from. -/
theorem processMessage_of_runFrame {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {S : TransactionState} {ss : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {stopped : Evm fork Meter}
    (hmap : ∀ {result : Except EvmError (Evm fork Meter)},
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss meter) held = result →
      (processMessage fork message state substate meter held).map Subtype.val =
        result.map (rollbackOnError state))
    (hrun : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas)
      (startFrame message S ss meter) held = .ok stopped) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      ended.val = rollbackOnError state stopped := by
  have h := hmap hrun
  cases hp : processMessage fork message state substate meter held with
  | error e => rw [hp] at h; cases h
  | ok ended => rw [hp] at h; exact ⟨ended, rfl, Except.ok.inj h⟩

/-! ## Frames under a meter -/

section Meter

variable {M : Type} [GasMeter M] {code : ByteArray} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {returnData : ByteArray}

omit [GasMeter M] in
/-- The frame that a message starts under a meter, moved to any counter, is a frame of its code. -/
theorem at_startFrame_any (hcode : message.code = code) (state : TransactionState)
    (substate : Substate) (meter : M) (g : Nat) :
    At code message 0 [] .empty g state substate .empty
      (asCounter (startFrame message state substate meter) g) := by
  subst hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A running frame of checked code at an opcode position is ready for a meter. -/
theorem meterReady_of_at {gas : Nat} {low : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData low)
    (supported : SupportedCode code = true)
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code) :
    MeterReady low :=
  let ⟨a, b, c, _⟩ := hat.ready supported boundary
  ⟨a, b, fun _ => c⟩

/-- A claim for every lawful meter holds for the meter that the fork runs. -/
theorem withForkMeter_of {fork : Fork}
    {P : (Meter : Type) → [GasMeter Meter] → [LawfulGasMeter Meter] → Prop}
    (h : ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter], P Meter) :
    withForkMeter fork P := by
  unfold withForkMeter
  split <;> exact h _

end Meter

/-! ## Runs under the state gas meter -/

/-- The start frame of a message under any state gas meter covers a frame under one counter.

That frame holds the execution gas left in the meter.
The gas that the meter holds must fit a word. -/
theorem covered_startFrame_from {code : ByteArray} {message : Message fork}
    (hcode : message.code = code) (state : TransactionState) (substate : Substate)
    {meter : StateGasMeter} (fits : GasMeter.gasHeld meter < 2 ^ 256) :
    Covered (At code message 0 [] .empty meter.gasLeft state substate .empty)
      (startFrame message state substate meter) :=
  ⟨_, at_startFrame_any hcode state substate meter meter.gasLeft, ⟨meter, Nat.le_refl _, rfl⟩,
    fits⟩

/-- A specification over checked code with no message runs a covering frame to its end.

The run is under the state gas meter, under any runner of messages. -/
theorem runFrame_covered_noMessage {P Q : Evm fork Nat → Prop}
    (h : SpecOn fork (fun _ _ _ => True) (fun _ _ => False) P Q)
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    (ends : ∀ low, Q low → Carried low.error) {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {evm : Evm fork StateGasMeter}
    (start : Covered P evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped ∧
      ∃ low, Q low ∧ FollowsMeter low stopped := by
  rcases (h.covered (calleeH := fun _ _ _ => True) ready ends
      fun _ _ _ _ _ _ _ _ _ => trivial).runFrame (runChild := runChild)
      (fun _ _ _ _ _ => trivial) start within with
    ⟨stopped, hrun, low, hq, follows, -⟩ | ⟨_, _, _, _, _, _, _, -, _, ⟨_, _, _, _, hS⟩, -⟩
  · exact ⟨stopped, hrun, low, hq, follows⟩
  · exact hS.elim

/-- From Glamsterdam, a message of code that the ledger follows uses the state gas of its slots.

- It starts from any state gas meter, carries no value, and ends with no error.
- The state gas it uses is that of a new slot per fresh slot, over the net change.
- A fresh slot holds a nonzero word that was zero before the transaction. -/
theorem stateGasUsed_sub_of_ledgerCode (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The code of the message is one that the ledger follows.
    (code : LedgerCode message.code = true)
    -- The code address of the message is no precompile.
    (hself : precompileAddress fork message = none)
    -- The message carries no value.
    (hv : message.value = 0)
    -- The message runs from the meter, to the frame that ends it.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- That frame has no error.
    (ok : ended.val.error = none) :
    ended.val.gas.stateGasUsed - meter.stateGasUsed = STORAGE_SET_STATE_GAS *
      ((ended.val.state.freshSlots.card : Int) - state.freshSlots.card) := by
  -- With no value, the frame of the code starts from the state and the meter of the message.
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself h
  obtain ⟨rfl, rfl⟩ := hval hv
  -- With no error, the rollback keeps the frame.
  have hok : stopped.error = none := by
    rw [hend] at ok
    unfold rollbackOnError at ok
    split at ok <;> exact ok
  rw [hend]
  simp only [rollbackOnError, hok, Option.isSome_none, Bool.false_eq_true, ite_false]
  -- The run of the frame keeps the slot ledger: state gas used less a new slot per fresh slot.
  have hl := (ledgerKept_runFrame hfork (processRunner_childLedger hfork message.gas) code rfl
    (fun _ => zero_boundary _) hs hok).2
  simp only [slotLedger, startFrame] at hl
  rw [Int.mul_sub]
  omega

/-- A message that fails uses the state gas its meter had used, from a meter that enters a frame.

Such a meter has drawn no state gas from the gas left, and its baseline is its reservoir. -/
theorem stateGasUsed_processMessage_of_error_from {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The meter has no state gas from the gas left, and its baseline is its reservoir.
    (entry : meter.spill = 0 ∧ meter.baseline = meter.reservoir)
    -- The message runs from the meter, to the frame that ends it.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- That frame has an error.
    (failed : ended.val.error ≠ none) :
    ended.val.gas.stateGasUsed = meter.stateGasUsed := by
  -- A failure restores the reservoir to the baseline and drops the state gas from the gas left.
  obtain ⟨hspill, hres⟩ := StateGasMeter.processMessage_of_error h failed
  -- The message keeps the starting reservoir and the committed state gas of its meter.
  have hg := StateGasMeter.processMessage_grant h
  have hc := StateGasMeter.processMessage_committed h
  simp only [StateGasMeter.stateGasUsed, hspill, hres, hg, hc, entry.1, entry.2]

end SystemRegistryFv
