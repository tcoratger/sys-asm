module

public import PqRegistrationsFv.LiveMeter
public import PqRegistrationsFv.Validator.Live

/-!
# Liveness of the validator contract under the state gas meter

- With enough execution gas and any reservoir, a call from another address never aborts.
- It ends with no error exactly when the EIP's add function accepts, with its writes and log.
- Otherwise it reverts with no output and leaves the state as it was.
- So liveness holds for the meter of every fork, the state gas meter from Glamsterdam included.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The frame -/

/-- **A call from another address does what the EIP's add function says, under the state gas
meter.**

The frame covers a frame of the contract under one counter, and the run never aborts.
The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem spec_add_xmss_live_meter
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas under one counter for the slowest path.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame that covers a frame of the contract.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (start : Covered (At CODE message 0 [] .empty gas state substate returnData) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      match addValidator xmssVerdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          message.caller message.value message.calldata
          (storageOf state message.currentTarget) with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none =>
        TransactionState.ReadsAs stopped.state state ∧ stopped.error = some .revert ∧
          stopped.output = .empty := by
  obtain ⟨stopped, hrun, low, hq, follows⟩ := runFrame_covered_xmss hfork
    (spec_addOn hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt)
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
    (fun _ h => carried_of_addStops h) start within
  exact ⟨stopped, hrun, addStops_followsMeter hq follows⟩

/-! ## The message -/

/-- A call with a value reverts with no output under the state gas meter, from any state and
substate. -/
theorem runFrame_revert_value_meter (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hv : message.value ≠ 0)
    (hgas : 100 ≤ message.gas) (hlt : message.gas < 2 ^ 256) (S : TransactionState)
    (ss : Substate) :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty := by
  obtain ⟨stopped, hrun, low, hq, _, -, rfl⟩ := runFrame_covered_noMessage
    (SpecOn.of_spec (revert_value (returnData := .empty) hcaller hv hfork hgas))
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _)) (fun _ h => .inr h.2.1)
    (covered_startFrame hcode S ss hlt) (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  exact ⟨_, hrun, hq.2.1, hq.2.2⟩

/-- **T2, validator, state gas meter.** With enough gas, a call never aborts and ends as the EIP
says.

The gas bound is on the execution gas of the message, and the reservoir is any.
It ends with no error exactly when the EIP accepts, with the EIP's writes and log.
Otherwise it reverts with no output, and the state reads as at the start.
The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem add_live_validator_meter
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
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
    -- The gas of the slowest path, and GAS pushes the gas left as a word.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value_meter hfork hcode hcaller hv (by omega) hlt⟩
  · exact spec_add_xmss_live_meter hfork hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt
      (covered_startFrame hcode state substate hlt) _
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

/-- With enough gas, the call ends with no error exactly when the EIP accepts, under the state gas
meter. -/
theorem ok_iff_accepts_validator_meter
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator_meter hfork hcode hself hcaller hstatic hacc
    hvcode hpre hdepth hdata hgas hlt hmove
  exact ⟨ended, hrun, hlive.ok_iff⟩

/-- With enough gas, a consolidation is added whatever the verifier address holds, under the state
gas meter.

The path of a consolidation sends no message, so nothing is assumed of the verifier. -/
theorem consolidation_live_meter (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hsize : message.calldata.size = 128)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV (fun _ => false) message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value_meter hfork hcode hcaller hv (by omega) hlt⟩
  · obtain ⟨stopped, hrun, low, hq, follows⟩ := runFrame_covered_noMessage
      (spec_consolidation (verdict := fun _ => false) (returnData := .empty) hfork hcaller
        hstatic hacc hsize hgas)
      (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
      (fun _ h => carried_of_addStops h) (covered_startFrame hcode state substate hlt)
      (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
    exact ⟨stopped, hrun, addStops_followsMeter hq follows⟩
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

/-! ## With the meter of the fork -/

/-- T2 for the meter that the fork runs: one counter before Glamsterdam, state gas from it. -/
theorem add_live_validator_fork
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        AddLive (addV xmssVerdict message state) message state substate ended.val := by
  unfold withForkMeter
  split
  · exact add_live_validator_meter hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata
      hgas hlt hmove
  · exact add_live_validator hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas
      hlt hmove

/-- The call ends with no error exactly when the EIP accepts, under the meter that the fork runs.
-/
theorem ok_iff_accepts_validator_fork
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  unfold withForkMeter
  split
  · exact ok_iff_accepts_validator_meter hfork hcode hself hcaller hstatic hacc hvcode hpre
      hdepth hdata hgas hlt hmove
  · exact ok_iff_accepts_validator hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth
      hdata hgas hlt hmove

/-- A consolidation is added whatever the verifier address holds, under the meter that the fork
runs. -/
theorem consolidation_live_fork (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hsize : message.calldata.size = 128)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        AddLive (addV (fun _ => false) message state) message state substate ended.val := by
  unfold withForkMeter
  split
  · exact consolidation_live_meter hfork hcode hself hcaller hstatic hacc hsize hgas hlt hmove
  · exact consolidation_live hfork hcode hself hcaller hstatic hacc hsize hgas hmove

end PqRegistrationsFv.Validator
