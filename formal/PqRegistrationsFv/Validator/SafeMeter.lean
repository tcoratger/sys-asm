module

public import PqRegistrationsFv.Validator.Safe
public import PqRegistrationsFv.Validator.SystemCall

/-!
# A call of the validator contract under any gas meter

- The segments of the add path, seen through large counters, carry to a run under the meter.
- A call that ends with no error is one that the EIP accepts, with its writes and its log.
- So it holds for the meter of every fork, the state gas meter from Glamsterdam included.
- Such a call also keeps the words of storage before the transaction.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open PqRegistrationsFv.Input (xor_size)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## The run of the frame under any meter -/

/-- The paths of a run that does not fail quietly, from a frame of the contract under any meter.

The run passes the value and the inhibitor.
It then reaches GAS before the call, with the calldata of the check in memory.
Or it is a consolidation, which the enqueue ends. -/
theorem frame_paths_meter {S : TransactionState} {ss : Substate} {meter : Meter} {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {s : Evm fork Meter}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message S ss meter) within = .ok s)
    (hok : ¬QuietFail s) :
    message.value = 0 ∧ storageOf S message.currentTarget 0 ≠ INHIBITOR ∧
      ∃ ss1 : Substate, ss1.logs = ss.logs ∧
        ((isReg message ≠ 0 ∧ loadWord message.calldata 48 32 ≠ 0 ∧
            ∃ m, KnownAny CODE message (109 + 139) preCallStack 2592
              [(0, callBytes (popKey message) (popHash VALIDATOR_POP_DOMAIN message)
                (popSig message 130))]
              (S.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss1 .empty m ∧
            ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
              runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s) ∨
          (isReg message = 0 ∧ isCons message = 0 ∧ loadWord message.calldata 48 32 = 0 ∧
            TailPost (message := message)
              (S.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss1 0
              (asCounter s 0))) := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨K, hK⟩ : ∃ K, K = 135500 * storageGasScale fork + 30000 := ⟨_, rfl⟩
  -- The head, from the start frame.
  obtain ⟨m1, hR1, w1, hs1⟩ := meter_next
    (Triple.exists_pre fun _ => Triple.pure_pre fun hg => headAnyG (returnData := .empty)
      hcaller hfork hg)
    (cofinal_at (k := 2200) (at_startFrame_any hcode S ss meter) supportedCode_CODE
      (by decide +kernel)) within hs hok
  obtain ⟨_, -, hv, hinh, _, ss1, hl1, hat1⟩ := hR1 0
  refine ⟨hv, hinh, ss1, hl1, ?_⟩
  -- The checks of the size and the PQ data.
  obtain ⟨m2, hR2, w2, hs2⟩ := meter_next
    (Triple.exists_pre fun _ => Triple.pure_pre fun hg => dispatchG hfork hg)
    (cofinal_at (k := 100) (At.counter hat1) supportedCode_CODE (by decide +kernel)) w1 hs1 hok
  obtain ⟨_, -, hR⟩ := hR2 0
  rcases hR with ⟨h1, hw, _, hat2⟩ | ⟨h1, h2, hw, _, hat2⟩
  · -- A registration: the check, up to GAS.
    obtain ⟨m3, hR3, w3, hs3⟩ := meter_next
      (R := fun z => ∃ g, Known CODE message (109 + 139) preCallStack 2592
        [(0, callBytes (popKey message) (popHash VALIDATOR_POP_DOMAIN message)
          (popSig message 130))] g
        (S.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss1 .empty z)
      (Triple.exists_pre fun _ => Triple.pure_pre fun hg =>
        Triple.consequence (to_callG hfork hg) (fun _ h => h) fun _ h => .inr (.inr ⟨_, h⟩))
      (cofinal_at (k := 700) (At.counter hat2) supportedCode_CODE (by decide +kernel)) w2 hs2 hok
    obtain ⟨_, -, _, hk3⟩ := hR3 0
    exact .inl ⟨h1, hw, m3, KnownAny.of_counter hk3, w3, hs3⟩
  · -- A consolidation: the enqueue.
    rcases meter_step (R := fun _ => False)
      (Triple.exists_pre fun _ => Triple.pure_pre fun hg =>
        Triple.consequence (tailG hfork (Or.inl rfl) (by omega)) (fun _ h => h)
          fun _ h => h.imp id .inl)
      (cofinal_at (k := K) (At.counter hat2) supportedCode_CODE (by decide +kernel)) w2 hs2 hok
      with hq | ⟨_, hf, _⟩
    · obtain ⟨_, -, hq⟩ := hq 0
      exact .inr ⟨h1, h2, hw, hq⟩
    · obtain ⟨_, -, hf⟩ := hf 0
      exact hf.elim

/-- After the call, the error word and the enqueue: a run that does not fail quietly meets them. -/
theorem suffix_meter {S : TransactionState} {ss : Substate} {rd : ByteArray} {f w : U256}
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {m s : Evm fork Meter}
    (hfork : .shapella ≤ fork)
    (hk : KnownAny CODE message (109 + 141) [f] 2624 [(0, wordBytes w)] S ss rd m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : ¬QuietFail s) :
    errWord f rd w = 0 ∧
      TailPost (message := message) S ss (sweepWord message) (asCounter s 0) := by
  have hscale := one_le_storageGasScale fork
  rcases meter_step (R := fun _ => False)
    (Triple.exists_pre fun _ => Triple.pure_pre fun hg =>
      Triple.consequence (suffixG hfork hg) (fun _ h => h) fun _ h => h.imp id .inl)
    (hk.cofinal (k := 135500 * storageGasScale fork + 4100) supportedCode_CODE
      (by decide +kernel)) within hs hok with hq | ⟨_, hf, _⟩
  · obtain ⟨_, -, hq⟩ := hq 0
    rcases hq with quiet | hq
    · exact absurd quiet hok
    · exact hq
  · obtain ⟨_, -, hf⟩ := hf 0
    exact hf.elim

/-- Under any meter, a run with no error from a frame of the contract is in a writable frame. -/
theorem frame_static_meter {S : TransactionState} {ss : Substate} {meter : Meter} {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {s : Evm fork Meter}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message S ss meter) within = .ok s)
    (hok : s.error = none) :
    message.isStatic = false := by
  obtain ⟨-, -, _, -, ⟨-, -, m, hk, w', hs'⟩ | ⟨-, -, -, ht⟩⟩ :=
    frame_paths_meter hfork hcode hcaller hs (not_quietFail hok)
  · obtain ⟨m2, ⟨_, _, _, _, _, hk2⟩, w2, hs2⟩ :=
      pop_call_any_meter relocated_validator hfork hk w' hs' (not_quietFail hok)
    exact (suffix_meter hfork hk2 w2 hs2 (not_quietFail hok)).2.1
  · exact ht.1

/-- Unless it fails quietly, a run from a frame of the contract, under any meter, follows the EIP.

The verifier address holds the verifier, assumed to answer its verdict, or no code.
No precompile answers in its place. -/
theorem frame_safe_meter {verdict effective : ByteArray → Bool} {S : TransactionState}
    {ss : Substate} {meter : Meter} {bound : Nat} {s : Evm fork Meter}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt S verdict effective)
    (hV : S.getCode (S.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok Verifier.CODE →
      VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hs : runFrame (step fork) (step_decreases fork) bound (processRunner fork bound)
      (startFrame message S ss meter) within = .ok s)
    (hok : ¬QuietFail s) :
    match addV effective message S with
    | some (store, data) =>
      s.output = .empty ∧ WritesStorage message.currentTarget store S s.state ∧
        s.substate.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := data } ∧
        s.state.getStorageOriginal = S.getStorageOriginal
    | none => False := by
  obtain ⟨hv, hinh, ss1, hl1, hpath⟩ := frame_paths_meter hfork hcode hcaller hs hok
  have hrest : addV effective message S =
      if message.calldata.size = 2394 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then none
        else if effective (verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
            (popMessage VALIDATOR_POP_DOMAIN (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
              (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
            (message.calldata.extract 130 2394)) then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
              (storageOf S message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
        else none
      else if message.calldata.size = 128 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2)) (storageOf S message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2))
        else none
      else none := by
    simp only [addV, addValidator, ne_eq, hv, hinh, not_true_eq_false, or_false, ↓reduceIte]
  rw [hrest]
  rcases hpath with ⟨h1, hw, m, hk, w', hs'⟩ | ⟨h1, h2, hw, ht⟩
  · -- A registration: the call, then the enqueue when the verifier accepts.
    have h2394 : message.calldata.size = 2394 :=
      Classical.byContradiction fun h => h1 ((equal_size (by decide) hdata).mpr h)
    obtain ⟨m2, f, w, S2, ss2, rd2, hk2, hgood, w2, hs2⟩ :=
      pop_call_verifier_meter
        (state := S.recordStorageRead message.currentTarget (U256.toBeBytes 0))
        relocated_validator hfork (size_bufferRead _ _ _) (size_bufferRead _ _ _) hver hV hpre hk w'
        hs' hok
    obtain ⟨herr, -, -, hout, hwr, hlogs, horig⟩ := suffix_meter hfork hk2 w2 hs2 hok
    obtain ⟨hacc, rfl, hl2⟩ := hgood herr
    have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
      Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
    simp only [h2394, ↓reduceIte, hc, Bool.false_eq_true]
    rw [← pop_calldata_validator (domain := VALIDATOR_POP_DOMAIN) h2394]
    simp only [hacc, ↓reduceIte]
    refine ⟨hout, ?_, ?_, horig⟩
    · rw [← words_registration h2394]
      exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ hwr
    · refine hlogs.trans ?_
      rw [hl2, hl1, log_registration h2394]
  · -- A consolidation: the enqueue with no sweep threshold.
    have h128 : message.calldata.size = 128 := (xor_size (by decide) hdata).mp h2
    obtain ⟨-, -, hout, hwr, hlogs, horig⟩ := ht
    simp only [h128, ↓reduceIte, (consolidation_iff (by omega)).mpr hw]
    refine ⟨hout, ?_, ?_, horig⟩
    · rw [← words_consolidation h128]
      exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ hwr
    · exact hlogs.trans (by rw [hl1, log_consolidation h128])

/-! ## Safety under any meter -/

/-- **Under any meter, a call that ends with no error is one the EIP accepts.**

Any lawful meter and start meter, any static flag, depth and value.
The verifier address holds the verifier, assumed to answer its verdict, or no code. -/
theorem add_safe_validator_meter {verdict effective : ByteArray → Bool} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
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
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addV effective message state) message state substate ended.val := by
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  -- A run that does not fail quietly returns nothing either, so every run returns nothing.
  have quiet : stopped.output = .empty := Classical.byContradiction fun hout => by
    have loud : ¬QuietFail stopped := fun h => hout h.2
    obtain ⟨rfl, rfl⟩ := hval (frame_paths_meter hfork hcode hcaller hs loud).1
    have h := frame_safe_meter hfork hcode hcaller hdata hver hV hpre hs loud
    split at h <;> first | exact h.elim | exact hout h.1
  refine addSafe_of_frame hrun hend (fun hok => ?_) fun _ => quiet
  obtain ⟨rfl, rfl⟩ := hval (frame_paths_meter hfork hcode hcaller hs (not_quietFail hok)).1
  have h := frame_safe_meter hfork hcode hcaller hdata hver hV hpre hs (not_quietFail hok)
  generalize addV effective message S = add at h ⊢
  rcases add with _ | ⟨store, data⟩
  · exact h
  · exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A call that ends with no error keeps the words of storage before the transaction.

That holds under any meter, with the verifier or no code at the verifier address. -/
theorem original_validator_meter {verdict effective : ByteArray → Bool} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    ended.val.state.getStorageOriginal = state.getStorageOriginal := by
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  rw [hend] at hok ⊢
  -- With no error, the rollback keeps the frame.
  have hok' : stopped.error = none := by
    unfold rollbackOnError at hok
    split at hok <;> exact hok
  simp only [rollbackOnError, hok', Option.isSome_none, Bool.false_eq_true, ite_false]
  obtain ⟨rfl, rfl⟩ := hval (frame_paths_meter hfork hcode hcaller hs (not_quietFail hok')).1
  have h := frame_safe_meter hfork hcode hcaller hdata hver hV hpre hs (not_quietFail hok')
  generalize addV effective message S = add at h
  rcases add with _ | ⟨store, data⟩
  · exact h.elim
  · exact h.2.2.2

/-- A static call of the validator contract that ends has an error, under any meter.

It assumes nothing of the verifier. -/
theorem static_validator_meter {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = true)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error ≠ none := by
  intro hok
  obtain ⟨S, ss, stopped, within, hs, hend, -⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  rw [hend] at hok
  -- A rollback keeps the error of the frame.
  have hok' : stopped.error = none := by
    unfold rollbackOnError at hok
    split at hok <;> exact hok
  have h := frame_static_meter hfork hcode hcaller hs hok'
  rw [hstatic] at h
  cases h

/-- With no code at the verifier, a validator call that ends with no error is a consolidation.

That holds under any meter. -/
theorem noCode_validator_meter {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hnone : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    message.calldata.size = 128 ∧ (message.calldata.extract 48 128).extract 0 32 = zeros 32 := by
  have hne : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash ≠
      .ok Verifier.CODE := by
    rw [hnone]
    intro h
    have := congrArg ByteArray.size (Except.ok.inj h)
    simp [Verifier.CODE, Verifier.CODE_SIZE, NatCode.size_ofNat] at this
  have h := (add_safe_validator_meter (verdict := fun _ => false) hfork hcode hself hcaller hdata
    (Or.inr ⟨hnone, rfl⟩) (fun h => absurd h hne) hpre hrun).1 hok
  -- With a verdict that rejects every proof, the add function accepts only a consolidation.
  refine ⟨Classical.byContradiction fun h128 => ?_, Classical.byContradiction fun hzero => ?_⟩
  · simp only [addV, addValidator, h128, ↓reduceIte, Bool.false_eq_true, ite_self] at h
  · simp only [addV, addValidator, beq_iff_eq, hzero, ↓reduceIte, Bool.false_eq_true,
      ite_self] at h

/-! ## With one counter of gas -/

/-- **A call that ends with no error is one the EIP accepts, with its writes.**

Any start gas, static flag, depth and value.
The verifier address holds the verifier, assumed to answer its verdict, or no code. -/
theorem add_safe_validator {verdict effective : ByteArray → Bool} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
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
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addV effective message state) message state substate ended.val :=
  add_safe_validator_meter hfork hcode hself hcaller hdata hver hV hpre hrun

/-- A static call of the contract that ends has an error, whatever the verifier. -/
theorem static_validator {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = true)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error ≠ none :=
  static_validator_meter hfork hcode hself hcaller hstatic hrun

/-- With no code at the verifier, a validator call that ends with no error is a consolidation. -/
theorem noCode_validator {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hnone : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hok : ended.val.error = none) :
    message.calldata.size = 128 ∧ (message.calldata.extract 48 128).extract 0 32 = zeros 32 :=
  noCode_validator_meter hfork hcode hself hcaller hdata hnone hpre hrun hok

/-! ## With the meter of the fork -/

/-- Safety for the meter that the fork runs: one counter before Glamsterdam, state gas from it. -/
theorem add_safe_validator_fork {verdict effective : ByteArray → Bool}
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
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
    (hpre : NoPrecompileAtVerifier message) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    -- Take any meter that holds at most the gas of the message.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        -- With no error, the EIP accepts the call, and the frame made its writes and log.
        -- With an error, the state reads as before the call, and the output is empty.
        AddSafe (addV effective message state) message state substate ended.val :=
  withForkMeter_of fun _ _ _ _ _ _ hrun =>
    add_safe_validator_meter hfork hcode hself hcaller hdata hver hV hpre hrun

/-- A static call that ends has an error, under the meter that the fork runs. -/
theorem static_validator_fork
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call is static, so it may not write storage.
    (hstatic : message.isStatic = true) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    -- Take any meter that holds at most the gas of the message.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        -- That frame has an error.
        ended.val.error ≠ none :=
  withForkMeter_of fun _ _ _ _ _ _ hrun =>
    static_validator_meter hfork hcode hself hcaller hstatic hrun

/-- With no code at the verifier, a call with no error is a consolidation, under the fork meter. -/
theorem noCode_validator_fork
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds no code.
    (hnone : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    -- Take any meter that holds at most the gas of the message.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        -- Suppose that frame has no error.
        ended.val.error = none →
          -- Then the input is a consolidation: 128 bytes, with bytes 48 to 80 zero.
          message.calldata.size = 128 ∧ (message.calldata.extract 48 128).extract 0 32 = zeros 32 :=
  withForkMeter_of fun _ _ _ _ _ _ hrun hok =>
    noCode_validator_meter hfork hcode hself hcaller hdata hnone hpre hrun hok

end PqRegistrationsFv.Validator
