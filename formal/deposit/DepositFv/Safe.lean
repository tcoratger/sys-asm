module

public import DepositFv.Entry
public import DepositFv.HandlerSafety

/-!
# Safety of the deposit contract, at any gas and under any gas meter

- A call that ends with no error fulfils the request of its input.
- A call that ends with an error returns nothing and changes nothing.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {state entry : TransactionState} {substate entrySubstate : Substate} {verifierCode : ByteArray}
  {s : Evm fork M}

/-! ## The frame -/

/-- A run from the start with a tag of the code reaches the handler of the tag. -/
theorem Running.dispatched {storages : Storages} (hfork : .shapella ≤ fork)
    (hdata : message.calldata.size < 2 ^ 256) (hsome : message.calldata.size ≠ 0)
    (running : Running message entry entrySubstate s 0 [] 0 [] storages)
    (hok : ¬QuietFail s) :
    ∃ label, (byteAtOrZero message.calldata 0, label) ∈ handlers ∧
      Running message entry entrySubstate s label
        [BitVec.ofNat 256 (byteAtOrZero message.calldata 0).toNat] 0 [] storages := by
  by_cases known : ∃ label, (byteAtOrZero message.calldata 0, label) ∈ handlers
  · obtain ⟨label, known⟩ := known
    refine ⟨label, known, running.run (k := 400) (spent := 400) (mem_opcodePositions _ (by simp))
      (fun _ _ _ _ enough => ?_) hok⟩
    refine Triple.seq (tag_run hfork hdata hsome enough) (Triple.exists_pre fun g =>
      Triple.pure_pre fun left => ?_)
    exact Triple.consequence (tagged_run known (by omega)) (fun _ h => h)
      fun _ ⟨g', left', h⟩ => ⟨g', by omega, h⟩
  · -- Any other byte reverts.
    refine (running.check (k := 400) (spent := 0) (passed := False) (pc' := 0) (stack' := [])
      (size' := 0) (facts' := []) (mem_opcodePositions _ (by simp))
      (fun _ _ _ _ enough => ?_) hok).1.elim
    refine Triple.seq (tag_run hfork hdata hsome enough) (Triple.exists_pre fun g =>
      Triple.pure_pre fun left => ?_)
    refine Triple.seq (untagged_run (fun handler listed same => known ⟨handler.2, by
      rw [same]; exact listed⟩) (by omega)) (Triple.exists_pre fun g' =>
        Triple.pure_pre fun left' => ?_)
    exact Triple.consequence (reject_run rejects_code hfork (by decide) (by omega)) (fun _ h => h)
      fun _ h => .inr ⟨id, h⟩

/-- **A frame of the code that does not fail quietly fulfils the request of its input.** -/
private theorem frame_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (running : Running message entry entrySubstate s 0 [] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  by_cases hempty : message.calldata.size = 0
  · exact resetCounts_fulfils hfork installed hempty (running.run (k := 400)
      (mem_opcodePositions _ (by simp))
      (fun _ _ _ _ enough => dispatch_empty_run hempty enough) hok) hok
  obtain ⟨label, known, running⟩ := running.dispatched hfork hdata hempty hok
  simp only [handlers, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩ |
    ⟨tag, rfl⟩ | ⟨tag, rfl⟩ | ⟨tag, rfl⟩
  · exact setInhibited_fulfils hfork hdata installed tag running hok
  · exact capacity_fulfils (role := .validator) hfork hdata tag running hok
  · exact capacity_fulfils (role := .builder) hfork hdata tag running hok
  · exact deposit_fulfils (role := .validator) hfork hdata installed tag running hok
  · exact deposit_fulfils (role := .builder) hfork hdata installed tag running hok
  · exact topUp_fulfils (role := .validator) hfork hdata installed tag running hok
  · exact topUp_fulfils (role := .builder) hfork hdata installed tag running hok
  · exact preregister_fulfils hfork hdata installed tag running hok
  · exact finalize_fulfils hfork hdata installed tag running hok

/-! ## The message -/

/-- A message is clean on an error, and otherwise ends as its frame, quiet or `done`. -/
private theorem safe_of_frame {meter : M} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork M // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {done : TransactionState → Substate → Evm fork M → Prop}
    (hself : precompileAddress fork message = none)
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (frame : ∀ entry entrySubstate stopped,
      Entered fork message state substate entry entrySubstate →
      RunsTo message.gas (startFrame message entry entrySubstate meter) stopped →
      ¬QuietFail stopped → stopped.error = none ∧ done entry entrySubstate stopped) :
    (ended.val.error = none → ∃ entry entrySubstate,
      Entered fork message state substate entry entrySubstate ∧
        done entry entrySubstate ended.val) ∧ FailsClean state ended.val := by
  obtain ⟨entry, entrySubstate, stopped, entered, runs, hend⟩ := processMessage_entered hself hrun
  have frame := frame entry entrySubstate stopped entered runs
  have hblock := blockState_processMessage hrun
  rw [hend] at hblock ⊢
  by_cases herr : stopped.error = none
  · simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ⟨fun _ => ⟨entry, entrySubstate, entered, (frame (not_quietFail herr)).2⟩,
      fun failed => absurd herr failed⟩
  · have quiet : QuietFail stopped := by
      by_contra loud
      exact herr (frame loud).1
    have hsome : stopped.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
    simp only [rollbackOnError, hsome, ite_true] at hblock ⊢
    exact ⟨fun h => absurd h herr,
      fun _ => ⟨quiet.2, TransactionState.readsAs_restoreTxState hblock⟩⟩

/-- **A call of the contract is safe, at any gas and under any lawful gas meter.** -/
theorem call_safe_meter {meter : M} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork M // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0.
    (hfork : .shapella ≤ fork)
    -- The message runs the code of the contract, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    Safe message state substate verifierCode ended.val := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  refine (safe_of_frame (done := fun entry entrySubstate z => ∃ request,
      Fulfilled message entry entrySubstate verifierCode request z) hself hrun ?_).imp_left
    fun done ok => (done ok).imp fun _ ⟨logs, entered, request, h⟩ => ⟨logs, request, entered, h⟩
  intro entry entrySubstate stopped entered runs hok
  have at0 := SystemRegistryFv.at_startFrame_any hcode entry entrySubstate meter
  obtain ⟨request, error, fulfilled⟩ := frame_fulfils hfork hdata
    { installed with
      verifier := getCode_entered paris entered installed.verifier
      registry := getCode_entered paris entered installed.registry }
    ⟨_, entry, entrySubstate, _, fun g => known_of_at_empty (at0 g), runs, .refl _ _, rfl⟩ hok
  exact ⟨error, request, fulfilled⟩

/-- **At any gas and at every fork, a call of the contract is safe.** -/
theorem call_safe (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hself : precompileAddress fork message = none) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message state verifierCode) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      ended, processMessage fork message state substate meter held = .ok ended →
        Safe message state substate verifierCode ended.val :=
  SystemRegistryFv.withForkMeter_of fun _ _ _ _ _ _ hrun =>
    call_safe_meter hfork hcode hself hdata installed hrun

end DepositFv
