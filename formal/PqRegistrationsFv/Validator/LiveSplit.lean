module

public import PqRegistrationsFv.Validator.EnqueueSplit
public import PqRegistrationsFv.Validator.LiveMeter
public import PqRegistrationsFv.Xmss

/-!
# Liveness of the validator contract with execution gas and reservoir apart

- From Glamsterdam, a call needs execution gas for its add path, and state gas for its six writes.
- The state gas may come from the reservoir, the execution gas only from the gas left.
- Up to the enqueue, the run follows a run under one counter, and draws no state gas.
- The enqueue runs straight under the state gas meter, on 80,000 execution gas.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)
open PqRegistrationsFv.Input (xor_size)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The frame under the state gas meter -/

/-- **From Glamsterdam, the frame of a call runs to its end as the add function says.**

It holds from any state gas meter, its execution gas and reservoir less its spill apart. -/
theorem frame_split {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .glamsterdam ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message) (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256) (hlt : message.gas < 2 ^ 256)
    (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤
      meter.gasLeft + (meter.reservoir - meter.spill)) :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate meter) held = .ok stopped ∧
      match addV xmssVerdict message state with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none =>
        TransactionState.ReadsAs stopped.state state ∧ stopped.error = some .revert ∧
          stopped.output = .empty := by
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  unfold EXEC_GAS_VALIDATOR at hexec hstate
  have fits : GasMeter.gasHeld meter < 2 ^ 256 := Nat.lt_of_le_of_lt held hlt
  have hleft : meter.gasLeft < 2 ^ 256 := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at fits
    omega
  -- Up to the enqueue, or to a revert, under one counter, carried to the meter.
  obtain ⟨after, reach, ⟨low, hq, covers⟩, hledger, hkept⟩ := lift_split hfork
    (reach_enqueue (verdict := xmssVerdict) (returnData := .empty) hsh hcaller hvcode hpre hdepth
      hdata (by omega) hleft)
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
    (fun _ h => h.elim (fun h => .inr h.2.1.2.1) fun ⟨_, _, _, _, _, hat, _⟩ =>
      .inl hat.2.2.2.2.2.2.2.2.1)
    (covered_startFrame_from hcode state substate fits)
    (by show LedgerCode message.code = true; rw [hcode]; exact ledgerCode_CODE) held
  have hrun := runFrame_eq_of_reaches (runChild := processRunner fork message.gas)
    StepBy.gasHeld_le StepBy.runFrame_eq reach held
  rcases hq with ⟨hstop, ⟨hreads, herr, hout⟩, hadd⟩ |
    ⟨sw, g, S, ss, rd, hat, hmem, hg, hmore, -, -⟩
  · -- A revert: the frame stops as the frame under one counter.
    obtain ⟨m, -, rfl⟩ := covers.followsMeter_of_stopped hstop
    refine ⟨_, hrun.trans (runFrame_of_running_eq_false hstop), ?_⟩
    rw [show addV xmssVerdict message state = none from hadd]
    exact ⟨hreads, herr, hout⟩
  -- The enqueue: the frame at its JUMPDEST holds the budget of the straight code.
  obtain ⟨m, hle, rfl⟩ := covers.followsMeter (op := .jumpdest)
    (by rw [hat.1, hat.2.2.2.1]; simp only [CODE, CODE_NUMBER, CODE_SIZE,
      NatCode.byteAtOrZero_ofNat]; decide) rfl
  have hgas : low.gas = g := hat.2.2.2.2.2.2.1
  have hS : low.state = S := hat.2.2.2.2.2.2.2.2.2.2.1
  have hres : meter.reservoir - meter.spill ≤ m.reservoir := by
    refine reservoir_le_of_ledger (n := state.freshSlots.card) ?_ hkept
    have h := hledger hat.2.2.2.2.2.2.2.2.1
    unfold slotLedger at h
    simp only [withStateGas, hS, freshSlots_of_readsMore hmore] at h
    exact h
  have hat' : AtS CODE message 275 [sw] low.memory.size 6 80000 (withStateGas low m) := by
    refine ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, rfl, hat.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
    · simp only [withStateGas, hS]
      rw [hmore.rest]
      exact hacc
    · simp only [withStateGas]
      omega
    · simp only [withStateGas]
      omega
  -- The straight code runs to STOP with no error.
  obtain ⟨stopped, reach2, hstop, herr⟩ := tailS hfork (hat.2.2.1 ▸ hstatic) hmem _ hat'
  have hrun' := hrun.trans (runFrame_of_reaches reach2 hstop _)
  refine ⟨stopped, hrun', ?_⟩
  -- What it does is what the add function says.
  have h := frame_safe_meter hsh hcode hcaller hdata (Or.inl ⟨hvcode, rfl⟩)
    (fun _ => verifierSound_xmss hsh) hpre hrun' (not_quietFail herr)
  revert h
  rcases addV xmssVerdict message state with _ | ⟨store, data⟩
  · exact False.elim
  · exact fun ⟨hout, hw, hl, _⟩ => ⟨herr, hout, hw, hl⟩

/-! ## Liveness with execution gas and reservoir apart -/

/-- **From Glamsterdam, a call never aborts on enough execution gas and reservoir apart.**

- The execution gas left covers `EXEC_GAS_VALIDATOR`, the add path without its state gas.
- With the reservoir, it also covers the state gas of six new slots, by EIP-8037.
- The meter is any, as after the state gas charges of EIP-7702 authorizations.
- The bound counts the reservoir less the state gas already spilled: the proof is conservative.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start. -/
theorem add_live_validator_split {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The execution gas left covers the add path without its state gas.
    (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    -- With the reservoir less the spill, it also covers six new slots of state gas.
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤
      meter.gasLeft + (meter.reservoir - meter.spill))
    -- GAS pushes the gas left as a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    -- The message ends with no abort, as the EIP's add function says.
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val :=
  addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove
    (fun _ => frame_split hfork hcode hcaller hstatic hacc hvcode hpre hdepth hdata hlt
      hexec hstate)
    fun hv => ⟨by simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or,
        ↓reduceIte],
      runFrame_revert_value_meter (Nat.le_trans (by decide) hfork) hcode hcaller hv
        (by unfold EXEC_GAS_VALIDATOR at hexec; omega) hlt⟩

/-- **From Glamsterdam, a message never aborts on enough execution gas and reservoir apart.**

- Its gas covers `EXEC_GAS_VALIDATOR`, the add path without its state gas.
- With its reservoir, it also covers the state gas of six new slots, by EIP-8037.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start. -/
theorem add_live_validator_split_start
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The gas of the message covers the add path without its state gas.
    (hexec : EXEC_GAS_VALIDATOR ≤ message.gas)
    -- With the reservoir of the message, it also covers six new slots of state gas.
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ message.gas + message.reservoir)
    -- GAS pushes the gas left as a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    -- The message ends with no abort, as the EIP's add function says.
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val :=
  -- The meter that a message starts with holds its gas and its reservoir, with no spill.
  add_live_validator_split (meter := GasMeter.start message.gas message.reservoir) hfork hcode
    hself hcaller hstatic hacc hvcode hpre hdepth hdata hexec hstate hlt hmove

/-- From Glamsterdam, on enough execution gas and reservoir apart, a call ends with no error
exactly when the EIP accepts. -/
theorem ok_iff_accepts_validator_split {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤
      meter.gasLeft + (meter.reservoir - meter.spill))
    (hlt : message.gas < 2 ^ 256) (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator_split hfork hcode hself hcaller hstatic hacc
    hvcode hpre hdepth hdata hexec hstate hlt hmove
  exact ⟨ended, hrun, hlive.ok_iff⟩

/-- From Glamsterdam, on enough gas and reservoir apart, a message ends with no error exactly
when the EIP accepts. -/
theorem ok_iff_accepts_validator_split_start
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hexec : EXEC_GAS_VALIDATOR ≤ message.gas)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ message.gas + message.reservoir)
    (hlt : message.gas < 2 ^ 256) (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) :=
  ok_iff_accepts_validator_split (meter := GasMeter.start message.gas message.reservoir) hfork
    hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hexec hstate hlt hmove

end PqRegistrationsFv.Validator
