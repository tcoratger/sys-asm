module

public import PqRegistrationsFv.Live

/-!
# Liveness of the validator contract

- With enough gas, a call from another address never aborts.
- It ends with no error exactly when the EIP's add function accepts, with its writes and log.
- Otherwise it reverts with no output and leaves the state as it was.
- The verifier is the vendored leanXMSS verifier, with no assumption on it.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer
  storageOf_recordStorageRead)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The frame -/

/-- A call from another address does what the EIP's add function says.

The runner may fail only on the message to the verifier. -/
theorem spec_addOn {verdict : ByteArray → Bool}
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
    -- Enough gas for the slowest path, a registration the verifier accepts.
    -- The six storage writes take 5 * 22,100 + 25,000 = 135,500 units, times the scale:
    -- each costs at most 22,100, and EthLib's rule for the last write asks 25,000 left.
    -- The rest is below 30,000: the head with its cold SLOAD 2,157,
    -- the checks of the size and the PQ data 44,
    -- the check 23,567 with the cold call and the verifier, the sweep 31,
    -- and the enqueue without its writes at most 4,000, with its SLOAD, memory and LOG0.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (Verifies verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
            message.caller message.value message.calldata
            (storageOf state message.currentTarget) with
        | some (store, data) =>
          evm.error = none ∧ evm.output = .empty ∧
            WritesStorage message.currentTarget store state evm.state ∧
            evm.substate.logs = substate.logs.push
              { address := message.currentTarget, topics := [], data := data }
        | none => Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  -- A call with some value reverts.
  by_cases hv : message.value = 0
  case neg =>
    have hadd : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_value hcaller hv hfork (by omega))
  -- A call while the queue is disabled reverts.
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · have hadd : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addValidator, ne_eq, hinh, or_true, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_inhibitor hcaller hv hinh hfork (by omega))
  -- The rest of the operation, once the value and the inhibitor pass.
  have hrest : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
      message.caller message.value message.calldata (storageOf state message.currentTarget) =
      if message.calldata.size = 2394 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then none
        else if verdict (verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
            (popMessage VALIDATOR_POP_DOMAIN (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
              (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
            (message.calldata.extract 130 2394)) then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
              (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
        else none
      else if message.calldata.size = 128 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2)) (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2))
        else none
      else none := by
    simp only [addValidator, ne_eq, hv, hinh, not_true_eq_false, or_false, ↓reduceIte]
  rw [hrest]
  -- The head: the caller, the value and the inhibitor.
  refine HoareOn.seq (HoareOn.of_hoare (head hcaller hv hinh hfork (by omega))) ?_
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate //
        p.1 ≤ gas ∧ gas ≤ p.1 + 2200 ∧ p.2.logs = substate.logs }) evm =>
      At CODE message 72 [] .empty x.1.1
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) x.1.2 returnData evm)
    (fun _ ⟨g, ss, hg, hg', hl, h⟩ => ⟨⟨(g, ss), hg, hg', hl⟩, h⟩) fun x => ?_
  obtain ⟨hg, hg', hl⟩ := x.2
  generalize x.1.1 = g at hg hg' ⊢
  generalize x.1.2 = ss at hl ⊢
  have hreads : TransactionState.ReadsAs
      (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) state :=
    (TransactionState.ReadsAs.refl _).recordStorageRead _ _
  by_cases h2394 : message.calldata.size = 2394
  · simp only [h2394, ↓reduceIte]
    by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A registration with a consolidation marker reverts.
      simp only [(consolidation_iff (by omega)).mpr hw, ↓reduceIte]
      exact SpecOn.of_spec (revert_registration hreads hfork h2394 hw (by omega))
    have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
      Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [← pop_calldata_validator (domain := VALIDATOR_POP_DOMAIN) h2394]
    -- The check of the proof of possession.
    refine HoareOn.seq (HoareOn.of_hoare (to_check h2394 hw (by omega))) ?_
    refine HoareOn.seq (HoareOn.consequence (pop_checkOn (o := 109) (sigAt := 130)
      (verdict := verdict) (gas := g - 44) (substate := ss) (returnData := returnData)
      (state := state.recordStorageRead message.currentTarget (U256.toBeBytes 0))
      relocated_validator
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, VALIDATOR_POP_DOMAIN])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) hfork hcode hpre hdepth
      (by unfold POP_GAS; omega) (by omega)) (fun _ h => known_of_at_empty h) fun _ h => h) ?_
    -- From each gas and substate after the check.
    refine HoareOn.of_exists
      (R := fun (y : { p : Nat × Substate //
          g - 44 ≤ p.1 + POP_COST ∧ p.2.logs = ss.logs }) evm =>
        Known CODE message (109 + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130)) 0#256]
          2624 [(0, wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130))] y.1.1
          (((state.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordAccountRead
            LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) y.1.2
          (wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130)) evm)
      (fun _ ⟨g', ss', hg, hl, h⟩ => ⟨⟨(g', ss'), hg, hl⟩, h⟩) fun y => ?_
    obtain ⟨hg2, hl2⟩ := y.2
    generalize y.1.1 = g2 at hg2 ⊢
    generalize y.1.2 = ss2 at hl2 ⊢
    unfold POP_COST CALL_COST VERIFIER_GAS at hg2
    by_cases hver : verdict (verifyCalldata (popKey message)
        (wordBytes (popHash VALIDATOR_POP_DOMAIN message) ++ zeros 8) (popSig message 130)) = true
    · -- The verifier accepts: the request is added.
      have herr := err_eq_zero.mpr hver
      simp only [hver, ↓reduceIte]
      refine SpecOn.of_spec fun evm hk => ?_
      refine (check_passes (memory := evm.memory) hfork herr (by omega) ?_) evm hk.1
      refine Spec.consequence (tail (g := g2 - 31) (S := ((state.recordStorageRead
        message.currentTarget (U256.toBeBytes 0)).recordAccountRead
        LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) hfork hstatic hacc
        (Or.inr hk.2.1) (by omega))
        (fun _ h => h) ?_
      rintro evm' ⟨h1, h2, h3, h4, -⟩
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [← words_registration h2394]
        exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ h3
      · rw [h4, hl2, hl, log_registration h2394]
    · -- The verifier rejects: the call reverts.
      have herr : bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130))
          0#256 ≠ 0 := fun h => hver (err_eq_zero.mp h)
      simp only [hver, Bool.false_eq_true, ↓reduceIte]
      exact SpecOn.of_spec fun evm hk => revert_check (memory := evm.memory)
        ((hreads.recordAccountRead _).recordAccountRead _) hfork herr (by omega) evm hk.1
  simp only [h2394, ↓reduceIte]
  by_cases h128 : message.calldata.size = 128
  · simp only [h128, ↓reduceIte]
    by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A consolidation is added with no sweep threshold.
      simp only [(consolidation_iff (by omega)).mpr hw, ↓reduceIte]
      refine SpecOn.of_spec (to_enqueue hfork h128 hw (by omega) ?_)
      refine Spec.consequence (tail (g := g - 74)
        (S := state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) hfork hstatic
        hacc (Or.inl rfl) (by omega)) (fun _ h => h) ?_
      rintro evm' ⟨h1, h2, h3, h4, -⟩
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [← words_consolidation h128]
        exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ h3
      · rw [h4, hl, log_consolidation h128]
    · -- A consolidation with some PQ data reverts.
      have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
        Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact SpecOn.of_spec (revert_consolidation hreads hfork h128 hw (by omega))
  · -- Any other size reverts.
    simp only [h128, ↓reduceIte]
    exact SpecOn.of_spec (revert_size hreads hfork hdata h2394 h128 (by omega))

/-- **A call from another address does what the EIP's add function says, and never aborts.**

The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem spec_add_xmss_live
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
    -- Enough gas for the slowest path.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame of the contract within it.
    {bound : Nat} {evm : Evm fork Nat}
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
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
      | none => Answer state none stopped := by
  rcases (spec_addOn hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt).runFrame
      (meets_verifies_xmss hfork bound).meetsOk start within with
    h | ⟨_, _, _, _, lt, e, -, -, -, hS, hfail, -⟩
  · exact h
  · exact absurd hfail (processRunner_ne_error hfork bound lt e hS)

/-- A consolidation does what the EIP's add function says, and sends no message.

So nothing is assumed of the verifier, whatever its address holds. -/
theorem spec_consolidation {verdict : ByteArray → Bool}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The input has the size of a consolidation.
    (hsize : message.calldata.size = 128)
    -- The gas of the slowest path of any call.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas) :
    SpecOn fork (fun _ _ _ => True) (fun _ _ => False)
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
            message.caller message.value message.calldata
            (storageOf state message.currentTarget) with
        | some (store, data) =>
          evm.error = none ∧ evm.output = .empty ∧
            WritesStorage message.currentTarget store state evm.state ∧
            evm.substate.logs = substate.logs.push
              { address := message.currentTarget, topics := [], data := data }
        | none => Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  -- A call with some value reverts.
  by_cases hv : message.value = 0
  case neg =>
    have hadd : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_value hcaller hv hfork (by omega))
  -- A call while the queue is disabled reverts.
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · have hadd : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addValidator, ne_eq, hinh, or_true, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_inhibitor hcaller hv hinh hfork (by omega))
  -- The rest of the operation, for an input of 128 bytes.
  have hrest : addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
      message.caller message.value message.calldata (storageOf state message.currentTarget) =
      if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then
        some (insert (validatorWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 128) (zeros 2)) (storageOf state message.currentTarget),
          validatorLog message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 128) (zeros 2))
      else none := by
    simp only [addValidator, ne_eq, hv, hinh, hsize, not_true_eq_false, or_false, ↓reduceIte,
      show (128 : Nat) ≠ 2394 by decide]
  rw [hrest]
  -- The head: the caller, the value and the inhibitor.
  refine HoareOn.seq (HoareOn.of_hoare (head hcaller hv hinh hfork (by omega))) ?_
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate //
        p.1 ≤ gas ∧ gas ≤ p.1 + 2200 ∧ p.2.logs = substate.logs }) evm =>
      At CODE message 72 [] .empty x.1.1
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) x.1.2 returnData evm)
    (fun _ ⟨g, ss, hg, hg', hl, h⟩ => ⟨⟨(g, ss), hg, hg', hl⟩, h⟩) fun x => ?_
  obtain ⟨hg, hg', hl⟩ := x.2
  generalize x.1.1 = g at hg hg' ⊢
  generalize x.1.2 = ss at hl ⊢
  have hreads : TransactionState.ReadsAs
      (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) state :=
    (TransactionState.ReadsAs.refl _).recordStorageRead _ _
  by_cases hw : loadWord message.calldata 48 32 = 0
  · -- A consolidation is added with no sweep threshold.
    simp only [(consolidation_iff (by omega)).mpr hw, ↓reduceIte]
    refine SpecOn.of_spec (to_enqueue hfork hsize hw (by omega) ?_)
    refine Spec.consequence (tail (g := g - 74)
      (S := state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) hfork hstatic
      hacc (Or.inl rfl) (by omega)) (fun _ h => h) ?_
    rintro evm' ⟨h1, h2, h3, h4, -⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [← words_consolidation hsize]
      exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ h3
    · rw [h4, hl, log_consolidation hsize]
  · -- A consolidation with some PQ data reverts.
    have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
      Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact SpecOn.of_spec (revert_consolidation hreads hfork hsize hw (by omega))

/-! ## The message -/

/-- A call with a value reverts with no output, from any state and substate. -/
theorem runFrame_revert_value (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hv : message.value ≠ 0)
    (hgas : 100 ≤ message.gas) (S : TransactionState) (ss : Substate) :
    ∃ stopped : Evm fork Nat,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty := by
  obtain ⟨stopped, hrun, hans⟩ :=
    (revert_value (returnData := .empty) hcaller hv hfork hgas).runFrame
      (at_startFrame hcode S ss) (Nat.le_refl _)
  exact ⟨stopped, hrun, hans.2.1, hans.2.2⟩

/-- **T2, validator.** With enough gas, a call never aborts and ends as the EIP says.

It ends with no error exactly when the EIP accepts, with the EIP's writes and log.
Otherwise it reverts with no output, and the state reads as at the start.
The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem add_live_validator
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
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value hfork hcode hcaller hv (by omega)⟩
  · exact spec_add_xmss_live hfork hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt
      (at_startFrame hcode state substate) (Nat.le_refl _)
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

/-- With enough gas, the call ends with no error exactly when the EIP accepts. -/
theorem ok_iff_accepts_validator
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
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator hfork hcode hself hcaller hstatic hacc hvcode
    hpre hdepth hdata hgas hlt hmove
  refine ⟨ended, hrun, ?_⟩
  unfold AddLive at hlive
  split at hlive <;> rename_i h <;> simp only [h, Option.isSome_some, Option.isSome_none]
  · exact iff_of_true hlive.1 trivial
  · exact iff_of_false (by rw [hlive.1]; nofun) (by simp)

/-- With enough gas, a consolidation is added whatever the verifier address holds.

The path of a consolidation sends no message, so nothing is assumed of the verifier. -/
theorem consolidation_live (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hsize : message.calldata.size = 128)
    (hgas : 135500 * storageGasScale fork + 30000 ≤ message.gas)
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      AddLive (addV (fun _ => false) message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value hfork hcode hcaller hv (by omega)⟩
  · rcases (spec_consolidation (verdict := fun _ => false) (returnData := .empty) hfork hcaller
        hstatic hacc hsize hgas).runFrame (fun _ _ _ _ _ => trivial)
        (at_startFrame hcode state substate) (Nat.le_refl _) with
      h | ⟨_, _, _, _, _, _, -, -, -, hS, -⟩
    · exact h
    · exact hS.elim
  · simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or, ↓reduceIte]

end PqRegistrationsFv.Validator
