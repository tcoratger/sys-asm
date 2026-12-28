module

public import SystemRegistryFv.Messages
public import SystemRegistryFv.Run

/-!
# A call of the registry, at any gas and under any gas meter

- A call that ends with no error is one that the specification accepts, with its effect.
- A call that ends with an error changes nothing and returns nothing.
- So it holds for the meter of every fork, the state gas meter from Glamsterdam included.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## The frame -/

/-- A run of the runtime code ends as the specification says, or halts with an empty output. -/
theorem frame_safe {S : TransactionState} {ss : Substate} {meter : Meter} {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {stopped : Evm fork Meter}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hdata : message.calldata.size < 2 ^ 256)
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message S ss meter) within = .ok stopped) :
    (stopped.error ≠ none ∧ stopped.output = .empty) ∨
      (¬Blocked message S ∧ EndsAs (callOf message S) message S ss stopped) := by
  have hstart := at_startFrame_any hcode S ss meter
  rcases runFrame_of_hoareG_stops
      (P := fun z => ∃ g, GasSuffices message S g ∧ At CODE message 0 [] .empty g S ss .empty z)
      (Q := fun z => ¬Blocked message S ∧ EndsAs (callOf message S) message S ss z)
      (R := fun _ => False)
      (fun b => ⟨b + (25000 * storageGasScale fork + 3000), Nat.le_add_right _ _,
        meterReady_of_at (hstart _) supportedCode_CODE (.inr (by decide +kernel)), _,
        ⟨by omega, fun _ => by omega⟩, hstart _⟩)
      (Triple.exists_pre fun _ => Triple.pure_pre fun hgas =>
        Triple.consequence (runtime_run hfork hdata hgas) (fun _ h => h)
          fun _ h => h.imp id fun h => .inl h.1)
      hrun with ⟨-, quiet | hends⟩ | ⟨_, -, hfalse, -⟩
  · exact .inl quiet
  · obtain ⟨_, -, hfree, hends⟩ := hends 0
    refine .inr ⟨hfree, ?_⟩
    revert hends
    unfold EndsAs
    split <;> exact id
  · obtain ⟨_, -, hfalse⟩ := hfalse 0
    exact hfalse.elim

/-! ## The message -/

/-- What the frame that ends a call satisfies, whatever its gas. -/
def Safe (message : Message fork) (state : TransactionState) (substate : Substate)
    {Meter : Type} [GasMeter Meter] (ended : Evm fork Meter) : Prop :=
  -- With no error, the specification accepts the call, and the frame ends as it says.
  (ended.error = none → ∃ outcome, callOf message state = some outcome ∧
    EndsAs (some outcome) message state substate ended ∧
    -- A write needs a frame that may write.
    (outcome.write.isSome → message.isStatic = false)) ∧
  -- With an error, nothing is returned, and the state reads as before the call.
  (ended.error ≠ none → ended.output = .empty ∧ TransactionState.ReadsAs ended.state state)

/-- **At any gas and under any meter, a call ends as the specification says, or has no effect.** -/
theorem call_safe_meter {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    Safe message state substate ended.val := by
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  have hsafe := frame_safe hfork hcode hdata hs
  have hblock := blockState_processMessage hrun
  rw [hend] at hblock ⊢
  by_cases herr : stopped.error = none
  · -- With no error, the specification accepts, so the call has no value.
    obtain ⟨hfree, hends⟩ := hsafe.resolve_left fun h => h.1 herr
    simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
    refine ⟨fun _ => ?_, fun h => absurd herr h⟩
    rcases hcall : callOf message S with _ | outcome
    · rw [hcall] at hends
      rw [hends.1] at herr
      cases herr
    have hvalue : message.value = 0 := by
      by_contra hv
      rw [callOf, call, ite_eq_left hv] at hcall
      cases hcall
    obtain ⟨rfl, rfl⟩ := hval hvalue
    rw [hcall] at hends
    refine ⟨outcome, hcall, hends, fun hwrite => ?_⟩
    cases hstatic : message.isStatic
    · rfl
    · exact absurd ⟨.inl hstatic, outcome, hcall, hwrite⟩ hfree
  · -- With an error, the rollback restores the state, and the output is empty either way.
    have hout : stopped.output = .empty := by
      rcases hsafe with quiet | ⟨-, hends⟩
      · exact quiet.2
      · unfold EndsAs at hends
        split at hends
        · exact absurd hends.1 herr
        · exact hends.2.1
    have hsome : stopped.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
    simp only [rollbackOnError, hsome, ite_true] at hblock ⊢
    exact ⟨fun h => absurd h herr,
      fun _ => ⟨hout, TransactionState.readsAs_restoreTxState hblock⟩⟩

/-- **At any gas, a call ends as the specification says, or has no effect, on every fork.** -/
theorem call_safe
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        Safe message state substate ended.val :=
  withForkMeter_of fun _ _ _ _ _ _ hrun => call_safe_meter hfork hcode hself hdata hrun

end SystemRegistryFv
