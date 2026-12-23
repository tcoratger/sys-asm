module

public import PqRegistrationsFv.LiveMeter
public import PqRegistrationsFv.Builder.Live

/-!
# Liveness of the builder contract under the state gas meter

- With enough execution gas and any reservoir, a call from another address never aborts.
- It ends with no error exactly when the EIP's add function accepts, with its writes and log.
- Otherwise it reverts with no output and leaves the state as it was.
- So liveness holds for the meter of every fork, the state gas meter from Glamsterdam included.
- From Glamsterdam, a call that adds pays exactly the state gas of its five writes, by EIP-8037.
- That holds of any call that ends with no error, whatever its gas.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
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
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame that covers a frame of the contract.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (start : Covered (At CODE message 0 [] .empty gas state substate returnData) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      match addBuilder xmssVerdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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

/-- **T2, builder, state gas meter.** With enough gas, a call never aborts and ends as the EIP
says.

The gas bound is on the execution gas of the message, and the reservoir is any.
It ends with no error exactly when the EIP accepts, with the EIP's writes and log.
Otherwise it reverts with no output, and the state reads as at the start.
The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem add_live_builder_meter
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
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
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addB xmssVerdict message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value_meter hfork hcode hcaller hv (by omega) hlt⟩
  · exact spec_add_xmss_live_meter hfork hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt
      (covered_startFrame hcode state substate hlt) _
  · simp only [addB, addBuilder, hv, false_and, ↓reduceIte]

/-- With enough gas, the call ends with no error exactly when the EIP accepts, under the state gas
meter. -/
theorem ok_iff_accepts_builder_meter
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addB xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_builder_meter hfork hcode hself hcaller hstatic hacc
    hvcode hpre hdepth hdata hgas hlt hmove
  exact ⟨ended, hrun, hlive.ok_iff⟩

/-! ## The state gas of a call -/

/-- Each opcode of the runtime code is one that the ledger of state gas follows.

Its one call is STATICCALL, and it has no creation and no SELFDESTRUCT. -/
theorem ledgerCode_CODE : LedgerCode CODE = true := by
  decide +kernel

/-- A call that the builder add function accepts stores the four words of its request.

The add function accepts only a call with no value. -/
theorem addBuilder_eq_some {verdict : ByteArray → Bool} {chainId : U256} {caller : Address}
    {value : U256} {input : ByteArray} {read store : U256 → U256} {data : ByteArray}
    (h : addBuilder verdict chainId caller value input read = some (store, data)) :
    value = 0 ∧
      store = insert (builderWords caller (input.extract 0 48) (input.extract 48 88)) read := by
  unfold addBuilder at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, rfl⟩
  · cases h

/-- **T1 with state gas, builder.** From Glamsterdam, a call that adds pays for its writes.

Any gas and reservoir: the call starts from the meter of its message and ends with no error.
It then pays the state gas of the five writes of its request, by EIP-8037.
The verifier address holds the verifier or no code.
The add function accepts only a call with no value, so no ether moves before the frame. -/
theorem add_stateGas_safe_builder_meter {verdict effective : ByteArray → Bool}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with the state gas meter.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier, of verdict `verdict`, or no code.
    (hver : VerifierAt state verdict effective)
    -- The verifier code answers its verdict when it ends with no error.
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message runs from the meter it starts with, to the frame `ended`.
    (hrun : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    -- The frame has no error.
    (hok : ended.val.error = none) :
    ended.val.gas.stateGasUsed = insertStateGas fork (originalOf state message.currentTarget)
      (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88))
      (storageOf state message.currentTarget) := by
  have shapella : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hsafe :=
    (add_safe_builder_meter shapella hcode hself hcaller hdata hver hV hpre hrun).1 hok
  have horig := original_builder_meter shapella hcode hself hcaller hdata hver hV hpre hrun hok
  revert hsafe
  rcases hadd : addB effective message state with _ | ⟨store, data⟩
  · exact False.elim
  rintro ⟨-, hw, -⟩
  obtain ⟨hv, rfl⟩ := addBuilder_eq_some hadd
  -- The call has no value, so the ledger needs nothing of its caller.
  have hused := stateGasUsed_processMessage_of_ledgerCode hfork
    (by rw [hcode]; exact ledgerCode_CODE) (fun _ hne => absurd hv hne) hrun hok
  exact stateGasUsed_eq_insertStateGas hfork hused hw horig

/-- From Glamsterdam, a call that adds pays at most the state gas of five new slots, for any gas.

It pays state gas only for a slot whose word is zero now and was zero before the transaction. -/
theorem stateGas_le_safe_builder {verdict effective : ByteArray → Bool}
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate
      (GasMeter.start message.gas message.reservoir) held = .ok ended)
    (hok : ended.val.error = none) :
    ended.val.gas.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88))
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      ended.val.gas.stateGasUsed ≤ 5 * STORAGE_SET_STATE_GAS := by
  rw [add_stateGas_safe_builder_meter hfork hcode hself hcaller hdata hver hV hpre hrun hok]
  have hlen := insertStateGas_le_length hfork (originalOf state message.currentTarget)
    (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)) (storageOf state message.currentTarget)
  rw [show (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)).length = 4 from rfl] at hlen
  refine ⟨insertStateGas_le hfork _ _ _, ?_⟩
  rw [storageSetStateGas_eq] at *
  omega

/-- **T2 with state gas, builder.** From Glamsterdam, a call pays the state gas of its writes.

With enough gas, it never aborts and ends as the EIP says, as in T2 under the meter.

A call that adds pays the state gas of the five writes of its request, by EIP-8037.

Each write charges the state gas of a new slot less a refill, from the word before the
transaction, the word now and the new word.

A call that reverts uses no state gas. -/
theorem add_stateGas_builder_meter
    -- A fork with the state gas meter.
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addB xmssVerdict message state) message state substate ended.val ∧
      ended.val.gas.stateGasUsed =
        match addB xmssVerdict message state with
        | some _ => insertStateGas fork (originalOf state message.currentTarget)
            (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88))
            (storageOf state message.currentTarget)
        | none => 0 := by
  have shapella : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨ended, hrun, hlive⟩ := add_live_builder_meter shapella hcode hself hcaller hstatic
    hacc hvcode hpre hdepth hdata hgas hlt hmove
  refine ⟨ended, hrun, hlive, ?_⟩
  revert hlive
  rcases hadd : addB xmssVerdict message state with _ | ⟨store, data⟩
  · -- A call that reverts rolls its state gas back.
    intro hlive
    exact stateGasUsed_processMessage_of_error hrun (by rw [hlive.1]; nofun)
  · -- A call that adds ends with no error, so the safety above gives its state gas.
    intro hlive
    exact add_stateGas_safe_builder_meter hfork hcode hself hcaller hdata (.inl ⟨hvcode, rfl⟩)
      (fun _ => verifierSound_xmss shapella) hpre hrun hlive.1

/-- From Glamsterdam, a call that adds pays at most the state gas of five new slots.

It pays state gas only for a slot whose word is zero now and was zero before the transaction.

The queue never clears the slots of the requests it takes.

So a call whose slots still hold words of earlier requests that are not zero pays for slot 3 at
most. -/
theorem stateGas_le_builder
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.gas.stateGasUsed ≤ STORAGE_SET_STATE_GAS *
        ((writtenSlots (insertWrites (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88))
          (storageOf state message.currentTarget))).filter fun slot =>
            originalOf state message.currentTarget slot = 0 ∧
              storageOf state message.currentTarget slot = 0).card ∧
      ended.val.gas.stateGasUsed ≤ 5 * STORAGE_SET_STATE_GAS := by
  obtain ⟨ended, hrun, -, hused⟩ := add_stateGas_builder_meter (substate := substate) hfork
    hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt hmove
  refine ⟨ended, hrun, ?_⟩
  have hle := insertStateGas_le hfork (originalOf state message.currentTarget)
    (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)) (storageOf state message.currentTarget)
  have hlen := insertStateGas_le_length hfork (originalOf state message.currentTarget)
    (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)) (storageOf state message.currentTarget)
  rw [show (builderWords message.caller (message.calldata.extract 0 48)
    (message.calldata.extract 48 88)).length = 4 from rfl] at hlen
  rw [hused]
  split
  · refine ⟨hle, ?_⟩
    rw [storageSetStateGas_eq] at *
    omega
  · exact ⟨Int.mul_nonneg (by decide) (Int.natCast_nonneg _), by decide⟩

/-! ## With the meter of the fork -/

/-- T2 for the meter that the fork runs: one counter before Glamsterdam, state gas from it. -/
theorem add_live_builder_fork
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        AddLive (addB xmssVerdict message state) message state substate ended.val := by
  unfold withForkMeter
  split
  · exact add_live_builder_meter hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata
      hgas hlt hmove
  · exact add_live_builder hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata hgas
      hlt hmove

/-- The call ends with no error exactly when the EIP accepts, under the meter that the fork runs.
-/
theorem ok_iff_accepts_builder_fork
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 113400 * storageGasScale fork + 30000 ≤ message.gas) (hlt : message.gas < 2 ^ 256)
    (hmove : ValueMoves message state) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        (ended.val.error = none ↔ (addB xmssVerdict message state).isSome) := by
  unfold withForkMeter
  split
  · exact ok_iff_accepts_builder_meter hfork hcode hself hcaller hstatic hacc hvcode hpre
      hdepth hdata hgas hlt hmove
  · exact ok_iff_accepts_builder hfork hcode hself hcaller hstatic hacc hvcode hpre hdepth
      hdata hgas hlt hmove

end PqRegistrationsFv.Builder
