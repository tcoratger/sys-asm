module

public import PqRegistrationsFv.LiveMeter
public import PqRegistrationsFv.CodeScan
public import PqRegistrationsFv.Validator.Live

/-!
# Liveness of the validator contract under the state gas meter

- With enough execution gas, a call from another address never aborts, from any meter.
- It ends with no error exactly when the EIP's add function accepts, with its writes and log.
- Otherwise it reverts with no output and leaves the state as it was.
- So liveness holds for the meter of every fork, the state gas meter from Glamsterdam included.
- From Glamsterdam, a call that adds pays exactly the state gas of its six writes, by EIP-8037.
- That holds of any call that ends with no error, whatever its gas and its meter.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The frame -/

/-- **A call from another address does what the EIP's add function says.**

It holds under the state gas meter.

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

/-- A call with a value reverts with no output under any state gas meter, state and substate. -/
theorem runFrame_revert_value_meter {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hfork : .shapella ≤ fork)
    (hcode : message.code = CODE) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hv : message.value ≠ 0) (hgas : 100 ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256)
    (S : TransactionState) (ss : Substate) :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss meter) held = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty := by
  obtain ⟨stopped, hrun, low, hq, _, -, rfl⟩ := runFrame_covered_noMessage
    (SpecOn.of_spec (revert_value (returnData := .empty) hcaller hv hfork hgas))
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _)) (fun _ h => .inr h.2.1)
    (covered_startFrame_from hcode S ss (Nat.lt_of_le_of_lt held hlt)) held
  exact ⟨_, hrun, hq.2.1, hq.2.2⟩

/-- **With enough execution gas, a call never aborts, from any state gas meter.**

- The meter is any, as after the state gas charges of EIP-7702 authorizations.
- The gas bound is on the execution gas left in the meter, and the reservoir is any.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start.
- The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem add_live_validator_from {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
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
    -- The execution gas of the slowest path is left in the meter.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ meter.gasLeft)
    -- GAS pushes the gas left as a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  -- The gas that the meter holds is at most that of the message, which fits a word.
  have fits : GasMeter.gasHeld meter < 2 ^ 256 := Nat.lt_of_le_of_lt held hlt
  have hleft : meter.gasLeft < 2 ^ 256 := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at fits
    omega
  refine addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value_meter hfork hcode hcaller hv (by omega) hlt⟩
  · exact spec_add_xmss_live_meter hfork hcaller hstatic hacc hvcode hpre hdepth hdata hgas hleft
      (covered_startFrame_from hcode state substate fits) _
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

/-- **With enough execution gas, a call never aborts, under the state gas meter.**

- The gas bound is on the execution gas of the message, and the reservoir is any.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start.
- The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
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
      AddLive (addV xmssVerdict message state) message state substate ended.val :=
  -- The meter that a message starts with holds its gas as execution gas.
  add_live_validator_from (meter := GasMeter.start message.gas message.reservoir) hfork hcode
    hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt hmove

/-- From any state gas meter, the call ends with no error exactly when the EIP accepts. -/
theorem ok_iff_accepts_validator_from {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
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
    (hgas : 135500 * storageGasScale fork + 30000 ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator_from hfork hcode hself hcaller hstatic hacc
    hvcode hpre hdepth hdata hgas hlt hmove
  exact ⟨ended, hrun, hlive.ok_iff⟩

/-- Under the state gas meter, the call ends with no error exactly when the EIP accepts. -/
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
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) :=
  ok_iff_accepts_validator_from (meter := GasMeter.start message.gas message.reservoir) hfork
    hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt hmove

/-- From any state gas meter, a consolidation is added whatever the verifier address holds.

The path of a consolidation sends no message, so nothing is assumed of the verifier. -/
theorem consolidation_live_from {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hsize : message.calldata.size = 128)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      AddLive (addV (fun _ => false) message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value_meter hfork hcode hcaller hv (by omega) hlt⟩
  · obtain ⟨stopped, hrun, low, hq, follows⟩ := runFrame_covered_noMessage
      (spec_consolidation (verdict := fun _ => false) (returnData := .empty) hfork hcaller
        hstatic hacc hsize hgas)
      (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
      (fun _ h => carried_of_addStops h)
      (covered_startFrame_from hcode state substate (Nat.lt_of_le_of_lt held hlt)) held
    exact ⟨stopped, hrun, addStops_followsMeter hq follows⟩
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

/-- Under the state gas meter, a consolidation is added whatever the verifier address holds.

The path of a consolidation sends no message, so nothing is assumed of the verifier. -/
theorem consolidation_live_meter
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hsize : message.calldata.size = 128)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV (fun _ => false) message state) message state substate ended.val :=
  consolidation_live_from (meter := GasMeter.start message.gas message.reservoir) hfork hcode
    hself hcaller hstatic hacc hsize hgas hlt hmove

/-! ## The state gas of a call -/

/-- Each opcode of the runtime code is one that the ledger of state gas follows.

Its one call is STATICCALL, and it has no creation and no SELFDESTRUCT. -/
theorem ledgerCode_CODE : LedgerCode CODE = true := by
  -- The check reads the opcodes on the number of the code.
  simp only [LedgerCode, CODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- A call that the validator add function accepts stores the five words of its request.

The add function accepts only a call with no value. -/
theorem addValidator_eq_some {verdict : ByteArray → Bool} {chainId : U256} {caller : Address}
    {value : U256} {input : ByteArray} {read store : U256 → U256} {data : ByteArray}
    (h : addValidator verdict chainId caller value input read = some (store, data)) :
    value = 0 ∧ store = insert (validatorRequestWords caller input) read := by
  unfold addValidator at h
  split at h
  · cases h
  rename_i hv
  refine ⟨by simpa using (not_or.mp hv).1, ?_⟩
  split at h
  · rename_i h1
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
      simp [validatorRequestWords, h1]
    · cases h
  · rename_i h1
    dsimp only at h
    split at h
    · split at h
      · cases h
        simp [validatorRequestWords, h1]
      · cases h
    · cases h

/-- **From Glamsterdam and any state gas meter, a call that adds pays for its writes.**

- The gas and the meter are any, and the call ends with no error.
- The verifier address holds the verifier, assumed to answer its verdict, or no code.
- The call then uses the state gas of the six writes of its request, by EIP-8037.
- The add function accepts only a call with no value, so no ether moves before the frame. -/
theorem add_stateGas_safe_validator_from {verdict effective : ByteArray → Bool}
    {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with the state gas meter.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier, with its verdict, or no code.
    (hver : VerifierAt state verdict effective)
    -- The verifier code answers its verdict when it ends with no error.
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message runs from the meter to the frame that ends it.
    (hrun : processMessage fork message state substate meter held = .ok ended)
    -- That frame has no error.
    (hok : ended.val.error = none) :
    -- Left: the state gas that the call adds to the meter.
    ended.val.gas.stateGasUsed - meter.stateGasUsed =
      -- Right: the EIP-8037 charge of the writes of the request, given the slots before and now.
      insertStateGas fork (originalOf state message.currentTarget)
        (validatorRequestWords message.caller message.calldata)
        (storageOf state message.currentTarget) := by
  have shapella : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hsafe :=
    (add_safe_validator_meter shapella hcode hself hcaller hdata hver hV hpre hrun).1 hok
  have horig := original_validator_meter shapella hcode hself hcaller hdata hver hV hpre hrun hok
  revert hsafe
  rcases hadd : addV effective message state with _ | ⟨store, data⟩
  · exact False.elim
  rintro ⟨-, hw, -⟩
  obtain ⟨hv, rfl⟩ := addValidator_eq_some hadd
  -- The call has no value, so the slot ledger of the frame gives its state gas.
  have hused := stateGasUsed_sub_of_ledgerCode hfork (by rw [hcode]; exact ledgerCode_CODE) hself
    hv hrun hok
  exact stateGasUsed_eq_insertStateGas hfork hused hw horig

/-- **From Glamsterdam, a call that adds pays for its writes, whatever its gas.**

- The call starts from the meter of its message and ends with no error.
- The verifier address holds the verifier, assumed to answer its verdict, or no code.
- The call then pays the state gas of the six writes of its request, by EIP-8037.
- The add function accepts only a call with no value, so no ether moves before the frame. -/
theorem add_stateGas_safe_validator_meter {verdict effective : ByteArray → Bool}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with the state gas meter.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier, with its verdict, or no code.
    (hver : VerifierAt state verdict effective)
    -- The verifier code answers its verdict when it ends with no error.
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message runs from the meter it starts with, to the frame that ends it.
    (hrun : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    -- That frame has no error.
    (hok : ended.val.error = none) :
    ended.val.gas.stateGasUsed = insertStateGas fork (originalOf state message.currentTarget)
      (validatorRequestWords message.caller message.calldata)
      (storageOf state message.currentTarget) := by
  -- The meter that a message starts with has used no state gas.
  have h := add_stateGas_safe_validator_from hfork hcode hself hcaller hdata hver hV hpre hrun hok
  rwa [stateGasUsed_gasMeter_start, Int.sub_zero] at h

/-- From Glamsterdam and any state gas meter, a call that adds pays at most six new slots.

It pays state gas only for a slot whose word is zero now and was zero before the transaction. -/
theorem stateGas_le_safe_validator_from {verdict effective : ByteArray → Bool}
    {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    ended.val.gas.stateGasUsed - meter.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (validatorRequestWords message.caller message.calldata)
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      ended.val.gas.stateGasUsed - meter.stateGasUsed ≤ 6 * STORAGE_SET_STATE_GAS := by
  rw [add_stateGas_safe_validator_from hfork hcode hself hcaller hdata hver hV hpre hrun hok]
  have hlen := insertStateGas_le_length hfork (originalOf state message.currentTarget)
    (validatorRequestWords message.caller message.calldata) (storageOf state message.currentTarget)
  rw [show (validatorRequestWords message.caller message.calldata).length = 5 from rfl] at hlen
  refine ⟨insertStateGas_le hfork _ _ _, ?_⟩
  rw [storageSetStateGas_eq] at *
  omega

/-- From Glamsterdam, a call that adds pays at most the state gas of six new slots, for any gas.

It pays state gas only for a slot whose word is zero now and was zero before the transaction. -/
theorem stateGas_le_safe_validator {verdict effective : ByteArray → Bool}
    -- The meter that the message starts with, and the frame that ends it.
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The fork is Glamsterdam or later, where EIP-8037 state gas applies.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier code, whose verdict the call sees, or no code.
    -- With no code there, the call sees every signature refused.
    (hver : VerifierAt state verdict effective)
    -- The verifier code, when it ends with no error, returns its verdict on the input.
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message)
    -- The message runs from the meter it starts with to the frame that ends it.
    (hrun : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    -- That frame ends with no error.
    (hok : ended.val.error = none) :
    -- The state gas used is at most 97,920 per written slot that is fresh.
    -- A fresh slot is zero before the transaction and zero now.
    ended.val.gas.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (validatorRequestWords message.caller message.calldata)
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      -- So it is at most 6 times 97,920.
      ended.val.gas.stateGasUsed ≤ 6 * STORAGE_SET_STATE_GAS := by
  -- The meter that a message starts with has used no state gas.
  have h := stateGas_le_safe_validator_from hfork hcode hself hcaller hdata hver hV hpre hrun hok
  rwa [stateGasUsed_gasMeter_start, Int.sub_zero] at h

/-- **From Glamsterdam and a meter that enters a frame, a call pays for its writes.**

- The meter has drawn no state gas from the gas left, and its baseline is its reservoir.
- That holds at the entry of a frame, and after the commit of EIP-7702 authorizations.
- With enough execution gas, the call never aborts and ends as the EIP says.
- A call that adds uses the state gas of the six writes of its request, by EIP-8037.
- A call that reverts uses no state gas. -/
theorem add_stateGas_validator_from {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with the state gas meter.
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
    -- The execution gas of the slowest path is left in the meter.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state)
    -- The meter has no state gas from the gas left, and its baseline is its reservoir.
    (entry : meter.spill = 0 ∧ meter.baseline = meter.reservoir) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val ∧
      ended.val.gas.stateGasUsed - meter.stateGasUsed =
        match addV xmssVerdict message state with
        | some _ => insertStateGas fork (originalOf state message.currentTarget)
            (validatorRequestWords message.caller message.calldata)
            (storageOf state message.currentTarget)
        | none => 0 := by
  have shapella : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator_from shapella hcode hself hcaller hstatic
    hacc hvcode hpre hdepth hdata hgas hlt hmove
  refine ⟨ended, hrun, hlive, ?_⟩
  revert hlive
  rcases hadd : addV xmssVerdict message state with _ | ⟨store, data⟩
  · -- A call that reverts rolls its state gas back to that of the meter.
    intro hlive
    rw [stateGasUsed_processMessage_of_error_from entry hrun (by rw [hlive.1]; nofun),
      Int.sub_self]
  · -- A call that adds ends with no error, so the safety above gives its state gas.
    intro hlive
    exact add_stateGas_safe_validator_from hfork hcode hself hcaller hdata (.inl ⟨hvcode, rfl⟩)
      (fun _ => verifierSound_xmss shapella) hpre hrun hlive.1

/-- **From Glamsterdam, a call pays the state gas of its writes, and never aborts.**

- With enough gas, it never aborts and ends as the EIP says.
- A call that adds pays the state gas of the six writes of its request, by EIP-8037.
- Each write charges the state gas of a new slot less a refill.
- Both depend on the word before the transaction, the word now and the new word.
- A call that reverts uses no state gas. -/
theorem add_stateGas_validator_meter
    -- A fork with the state gas meter.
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
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val ∧
      ended.val.gas.stateGasUsed =
        match addV xmssVerdict message state with
        | some _ => insertStateGas fork (originalOf state message.currentTarget)
            (validatorRequestWords message.caller message.calldata)
            (storageOf state message.currentTarget)
        | none => 0 := by
  -- The meter that a message starts with enters its frame and has used no state gas.
  obtain ⟨ended, hrun, hlive, hused⟩ := add_stateGas_validator_from
    (meter := GasMeter.start message.gas message.reservoir) hfork hcode hself hcaller hstatic
    hacc hvcode hpre hdepth hdata hgas hlt hmove ⟨rfl, rfl⟩
  rw [stateGasUsed_gasMeter_start, Int.sub_zero] at hused
  exact ⟨ended, hrun, hlive, hused⟩

/-- From Glamsterdam and a meter that enters a frame, a call that adds pays at most six new slots.

- It pays state gas only for a slot whose word is zero now and was zero before the transaction.
- The meter has drawn no state gas from the gas left, and its baseline is its reservoir. -/
theorem stateGas_le_validator_from {meter : StateGasMeter}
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
    (hgas : 135500 * storageGasScale fork + 30000 ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state)
    (entry : meter.spill = 0 ∧ meter.baseline = meter.reservoir) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      ended.val.gas.stateGasUsed - meter.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (validatorRequestWords message.caller message.calldata)
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      ended.val.gas.stateGasUsed - meter.stateGasUsed ≤ 6 * STORAGE_SET_STATE_GAS := by
  obtain ⟨ended, hrun, -, hused⟩ := add_stateGas_validator_from (substate := substate) hfork
    hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt hmove entry
  refine ⟨ended, hrun, ?_⟩
  have hle := insertStateGas_le hfork (originalOf state message.currentTarget)
    (validatorRequestWords message.caller message.calldata) (storageOf state message.currentTarget)
  have hlen := insertStateGas_le_length hfork (originalOf state message.currentTarget)
    (validatorRequestWords message.caller message.calldata) (storageOf state message.currentTarget)
  rw [show (validatorRequestWords message.caller message.calldata).length = 5 from rfl] at hlen
  rw [hused]
  split
  · refine ⟨hle, ?_⟩
    rw [storageSetStateGas_eq] at *
    omega
  · exact ⟨Int.mul_nonneg (by decide) (Int.natCast_nonneg _), by decide⟩

/-- From Glamsterdam, a call that adds pays at most the state gas of six new slots.

- It pays state gas only for a slot whose word is zero now and was zero before the transaction.
- The queue never clears the slots of the requests it takes.
- So when its slots still hold nonzero words of earlier requests, a call pays for slot 3 at most. -/
theorem stateGas_le_validator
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
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.gas.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (validatorRequestWords message.caller message.calldata)
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      ended.val.gas.stateGasUsed ≤ 6 * STORAGE_SET_STATE_GAS := by
  -- The meter that a message starts with enters its frame and has used no state gas.
  have h := stateGas_le_validator_from (meter := GasMeter.start message.gas message.reservoir)
    (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) (substate := substate) hfork hcode
    hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt hmove ⟨rfl, rfl⟩
  simpa only [stateGasUsed_gasMeter_start, Int.sub_zero] using h

/-! ## With the meter of the fork -/

/-- Liveness for the meter that the fork runs: one counter before Glamsterdam, state gas from it. -/
theorem add_live_validator_fork
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage: a static call always fails.
    (hstatic : message.isStatic = false)
    -- The contract account exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier address holds the leanXMSS verifier code.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message)
    -- The call is at depth at most 1,023, so it can call the verifier one frame deeper.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The gas is at least 165,500 before Glamsterdam and 707,500 from it.
    -- From Glamsterdam this bound is on the execution gas, whatever the reservoir holds.
    -- The gas fits in a 256-bit word.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    -- If the call carries value, the transfer of that ether succeeds.
    (hmove : ValueMoves message state) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter =>
      -- The message, started with its gas, runs to a final frame and never aborts.
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        -- If the EIP accepts, the frame has no error and makes its writes and log.
        -- Otherwise it reverts with no output, and the state reads as before the call.
        AddLive (addV xmssVerdict message state) message state substate ended.val := by
  unfold withForkMeter
  split
  · exact add_live_validator_meter hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata
      hgas hlt hmove
  · exact add_live_validator hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas
      hlt hmove

/-- Under the meter of the fork, the call ends with no error exactly when the EIP accepts. -/
theorem ok_iff_accepts_validator_fork
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage: a static call always fails.
    (hstatic : message.isStatic = false)
    -- The contract account exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier address holds the leanXMSS verifier code.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message)
    -- The call is at depth at most 1,023, so it can call the verifier one frame deeper.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The gas is at least 165,500 before Glamsterdam and 707,500 from it.
    -- From Glamsterdam this bound is on the execution gas, whatever the reservoir holds.
    -- The gas fits in a 256-bit word.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    -- If the call carries value, the transfer of that ether succeeds.
    (hmove : ValueMoves message state) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter =>
      -- The message, started with its gas, runs to a final frame and never aborts.
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        -- The frame has no error exactly when the EIP accepts the call.
        (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  unfold withForkMeter
  split
  · exact ok_iff_accepts_validator_meter hfork hcode hself hcaller hstatic hacc hvcode hpre
      hdepth hdata hgas hlt hmove
  · exact ok_iff_accepts_validator hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth
      hdata hgas hlt hmove

/-- A consolidation is added whatever the verifier holds, under the meter of the fork. -/
theorem consolidation_live_fork
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage: a static call always fails.
    (hstatic : message.isStatic = false)
    -- The contract account exists.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input has 128 bytes, the size of a consolidation.
    (hsize : message.calldata.size = 128)
    -- The gas is at least 165,500 before Glamsterdam and 707,500 from it.
    -- From Glamsterdam this bound is on the execution gas, whatever the reservoir holds.
    -- The gas fits in a 256-bit word.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    -- If the call carries value, the transfer of that ether succeeds.
    (hmove : ValueMoves message state) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter =>
      -- The message, started with its gas, runs to a final frame and never aborts.
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        -- The outcome is that of the EIP with a verifier that refuses every signature.
        -- A consolidation needs no signature, so the verifier is never consulted.
        AddLive (addV (fun _ => false) message state) message state substate ended.val := by
  unfold withForkMeter
  split
  · exact consolidation_live_meter hfork hcode hself hcaller hstatic hacc hsize hgas hlt hmove
  · exact consolidation_live hfork hcode hself hcaller hstatic hacc hsize hgas hmove

end PqRegistrationsFv.Validator
