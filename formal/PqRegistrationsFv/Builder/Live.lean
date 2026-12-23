module

public import PqRegistrationsFv.Live

/-!
# Liveness of the builder contract

- With enough gas, a call from another address never aborts.
- It ends with no error exactly when the EIP's add function accepts, with its writes and log.
- Otherwise it reverts with no output and leaves the state as it was.
- The verifier is the vendored leanXMSS verifier, with no assumption on it.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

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
    -- Enough gas for the slowest path, a request the verifier accepts.
    -- The five storage writes take 4 * 22,100 + 25,000 = 113,400 units, times the scale:
    -- each costs at most 22,100, and EthLib's rule for the last write asks 25,000 left.
    -- The rest is below 30,000: the head with its cold SLOAD 2,157, the size check 21,
    -- the check 23,567 with the cold call and the verifier, the jump 13,
    -- and the enqueue without its writes at most 4,000, with its SLOAD, memory and LOG0.
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (Verifies verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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
    have hadd : addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addBuilder, hv, false_and, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_value hcaller hv hfork (by omega))
  -- A call while the queue is disabled reverts.
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · have hadd : addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addBuilder, hinh, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_inhibitor hcaller hv hinh hfork (by omega))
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
  -- An input of another size reverts.
  by_cases h2352 : message.calldata.size = 2352
  case neg =>
    have hadd : addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addBuilder, h2352, false_and, and_false, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec (revert_size hreads hfork hdata h2352 (by omega))
  -- The check of the proof of possession.
  refine HoareOn.seq (HoareOn.of_hoare (to_check h2352 (by omega))) ?_
  refine HoareOn.seq (HoareOn.consequence (pop_checkOn (o := 81) (sigAt := 88)
    (verdict := verdict) (gas := g - 21) (substate := ss) (returnData := returnData)
    (state := state.recordStorageRead message.currentTarget (U256.toBeBytes 0))
    relocated_builder
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, BUILDER_POP_DOMAIN])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) hfork hcode hpre hdepth
    (by unfold POP_GAS; omega) (by omega)) (fun _ h => known_of_at_empty h) fun _ h => h) ?_
  -- From each gas and substate after the check.
  refine HoareOn.of_exists
    (R := fun (y : { p : Nat × Substate //
        g - 21 ≤ p.1 + POP_COST ∧ p.2.logs = ss.logs }) evm =>
      Known CODE message (81 + 153)
        [bitwiseOr (bitwiseXor 1#256 (popWord verdict BUILDER_POP_DOMAIN message 88)) 0#256]
        2624 [(0, wordBytes (popWord verdict BUILDER_POP_DOMAIN message 88))] y.1.1
        (((state.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordAccountRead
          LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) y.1.2
        (wordBytes (popWord verdict BUILDER_POP_DOMAIN message 88)) evm)
    (fun _ ⟨g', ss', hg, hl, h⟩ => ⟨⟨(g', ss'), hg, hl⟩, h⟩) fun y => ?_
  obtain ⟨hg2, hl2⟩ := y.2
  generalize y.1.1 = g2 at hg2 ⊢
  generalize y.1.2 = ss2 at hl2 ⊢
  unfold POP_COST CALL_COST VERIFIER_GAS at hg2
  have hcall := pop_calldata_builder (domain := BUILDER_POP_DOMAIN) h2352
  by_cases hver : verdict (verifyCalldata (popKey message)
      (wordBytes (popHash BUILDER_POP_DOMAIN message) ++ zeros 8) (popSig message 88)) = true
  · -- The verifier accepts: the request is added.
    have herr := err_eq_zero.mpr hver
    rw [hcall] at hver
    have hadd : addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) =
        some (insert (builderWords message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)) (storageOf state message.currentTarget),
          builderLog message.caller (message.calldata.extract 0 48)
            (message.calldata.extract 48 88)) := by
      simp only [addBuilder, hv, hinh, h2352, hver, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]
    simp only [hadd]
    refine SpecOn.of_spec fun evm hk => ?_
    refine (check_passes (memory := evm.memory) herr (by omega) ?_) evm hk.1
    refine Spec.consequence (tail (g := g2 - 13) (S := ((state.recordStorageRead
      message.currentTarget (U256.toBeBytes 0)).recordAccountRead
      LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) hfork hstatic hacc
      hk.2.1 (by omega))
      (fun _ h => h) ?_
    rintro evm' ⟨h1, h2, h3, h4, -⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [← words_builder h2352]
      exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ h3
    · rw [h4, hl2, hl, log_builder h2352]
  · -- The verifier rejects: the call reverts.
    have herr : bitwiseOr (bitwiseXor 1#256 (popWord verdict BUILDER_POP_DOMAIN message 88))
        0#256 ≠ 0 := fun h => hver (err_eq_zero.mp h)
    rw [hcall] at hver
    have hadd : addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
        message.caller message.value message.calldata
        (storageOf state message.currentTarget) = none := by
      simp only [addBuilder, hver, Bool.false_eq_true, and_false, ↓reduceIte]
    simp only [hadd]
    exact SpecOn.of_spec fun evm hk => revert_check (memory := evm.memory)
      ((hreads.recordAccountRead _).recordAccountRead _) hfork herr (by omega) evm hk.1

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
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame of the contract within it.
    {bound : Nat} {evm : Evm fork Nat}
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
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
      | none => Answer state none stopped := by
  rcases (spec_addOn hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt).runFrame
      (meets_verifies_xmss hfork bound).meetsOk start within with
    h | ⟨_, _, _, _, lt, e, -, -, -, hS, hfail, -⟩
  · exact h
  · exact absurd hfail (processRunner_ne_error hfork bound lt e hS)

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

/-- **T2, builder.** With enough gas, a call never aborts and ends as the EIP says.

It ends with no error exactly when the EIP accepts, with the EIP's writes and log.
Otherwise it reverts with no output, and the state reads as at the start.
The verifier is the vendored leanXMSS verifier, and the interpreter runs every message. -/
theorem add_live_builder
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
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      AddLive (addB xmssVerdict message state) message state substate ended.val := by
  have hscale := one_le_storageGasScale fork
  refine addLive_of_frame (Nat.le_trans (by decide) hfork) hself hmove (fun _ => ?_)
    fun hv => ⟨?_, runFrame_revert_value hfork hcode hcaller hv (by omega)⟩
  · exact spec_add_xmss_live hfork hcaller hstatic hacc hvcode hpre hdepth hdata hgas hlt
      (at_startFrame hcode state substate) (Nat.le_refl _)
  · simp only [addB, addBuilder, hv, false_and, ↓reduceIte]

/-- With enough gas, the call ends with no error exactly when the EIP accepts. -/
theorem ok_iff_accepts_builder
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
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addB xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_builder hfork hcode hself hcaller hstatic hacc hvcode
    hpre hdepth hdata hgas hlt hmove
  refine ⟨ended, hrun, ?_⟩
  unfold AddLive at hlive
  split at hlive <;> rename_i h <;> simp only [h, Option.isSome_some, Option.isSome_none]
  · exact iff_of_true hlive.1 trivial
  · exact iff_of_false (by rw [hlive.1]; nofun) (by simp)

end PqRegistrationsFv.Builder
