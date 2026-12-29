module

public import DepositFv.Entry
public import DepositFv.LiveCalls

/-!
# From a run under one counter to a message, under one counter and under the state gas meter

- A specification under one counter runs a frame of the message to its end, under either meter.
- The message then ends with no error, as its frame does.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork}
  {state entry : TransactionState} {substate entrySubstate : Substate}

/-- **A code whose run stops with no error ends its message so**, under one counter. -/
theorem live_of_spec {held : message.gas ≤ message.gas} (hcode : message.code = code)
    (hself : precompileAddress fork message = none)
    (entered : Entered fork message state substate entry entrySubstate)
    (hlt : message.gas < 2 ^ 256)
    (spec : SpecOn fork (Answering Nat) (Asked Nat)
      (At code message 0 [] .empty message.gas entry entrySubstate .empty)
      fun z => z.error = none) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate message.gas held =
      .ok ended ∧ ended.val.error = none := by
  rcases spec.runFrame (meetsOk_answering message.gas) (at_startFrame hcode entry entrySubstate)
      (Nat.le_refl _) with
    ⟨stopped, run, ok⟩ | ⟨_, _, _, _, lt, e, -, -, -, asked, failed, -⟩
  · obtain ⟨ended, ran, rfl⟩ := processMessage_of_entered hself entered run ok
    exact ⟨ended, ran, ok⟩
  · exact absurd failed (processRunner_ne_error_of_asked _ lt (Nat.lt_trans lt hlt) e asked)

/-- A frame that ends a covering message well ends the message well, under one counter. -/
theorem answering_lowerMeter {caller : Evm fork Nat} {caller' child : Evm fork StateGasMeter}
    {msg more : Message fork} (follows : FollowsMeter caller caller')
    (covers : MessageCovers msg more) (fits : more.gas < 2 ^ 256)
    (answering : Answering StateGasMeter caller' more child) :
    Answering StateGasMeter caller msg (lowerMeter child msg) := by
  obtain ⟨meter, -, rfl⟩ := follows
  intro target _ need output effect serves
  obtain ⟨ok, out, eff, logs, left⟩ := answering (by rw [covers.2]; exact target) fits need output
    effect fun further covers' => serves further (messageCovers_trans covers covers')
  refine ⟨ok, out, eff, logs, ?_⟩
  have left : more.gas ≤ child.gas.gasLeft + need := left
  have less := covers.1
  show msg.gas ≤ min child.gas.gasLeft msg.gas + need
  omega

/-- **A code whose run stops with no error ends its message so**, under the state gas meter. -/
theorem live_of_spec_meter {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hcode : message.code = code) (hself : precompileAddress fork message = none)
    (entered : Entered fork message state substate entry entrySubstate)
    (hlt : message.gas < 2 ^ 256) (supported : SupportedCode code = true)
    -- The run is under one counter, from the gas left in the meter.
    (spec : SpecOn fork (Answering StateGasMeter) (Asked StateGasMeter)
      (At code message 0 [] .empty meter.gasLeft entry entrySubstate .empty)
      fun z => z.error = none) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      ended.val.error = none := by
  have covered := spec.covered (calleeH := Answering StateGasMeter)
    (fun _ hat => hat.ready supported (zero_boundary _)) (fun _ ok => .inl ok)
    fun _ _ _ _ _ follows covers fits answering =>
      answering_lowerMeter follows covers fits answering
  rcases covered.runFrame (meetsOk_answering message.gas)
      (SystemRegistryFv.covered_startFrame_from hcode entry entrySubstate
        (Nat.lt_of_le_of_lt held hlt)) held with
    ⟨stopped, run, low, ok, ⟨_, -, rfl⟩, -⟩ |
      ⟨_, caller', msg', _, lt, e, -, -, -, ⟨caller, msg, follows, covers, asked⟩, failed, -⟩
  · obtain ⟨ended, ran, ends⟩ := processMessage_of_entered hself entered run ok
    exact ⟨ended, ran, by rw [ends]; exact ok⟩
  · -- The message that covers an asked message is asked too, so the interpreter runs it.
    obtain ⟨_, -, rfl⟩ := follows
    obtain ⟨target, need, output, effect, serves⟩ := asked
    exact absurd failed (processRunner_ne_error_of_asked _ lt (Nat.lt_trans lt hlt) e
      ⟨by rw [covers.2]; exact target, need, output, effect,
        fun further covers' => serves further (messageCovers_trans covers covers')⟩)

end DepositFv
