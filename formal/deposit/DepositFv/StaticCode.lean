module

public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.Evm.Call.LoggedMoves

/-!
# A static message changes nothing that a later call reads

- EthLib proves that a static message keeps each account, its storage and its transient storage.
- It also keeps the codes that the state finds, as only a creation writes a code.
- So a state after a static message reads as the state before it.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step of a static frame that touches no account, writes no code and adds no log. -/
private def Quiet (a b : Evm fork Meter) : Prop :=
  StaticTouchStep [] a b ∧ b.state.codeWrites = a.state.codeWrites ∧
    b.substate.logs = a.substate.logs

omit [GasMeter Meter] in
/-- A static step is quiet. -/
private theorem Quiet.of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) : Quiet a b :=
  ⟨.of_staticStep h, by rw [h.tracker.rest]; rfl, h.logs⟩

/-- What a static message keeps of the state and of the logs that it starts from. -/
private def KeptByMessage (message : Message fork) (state : TransactionState)
    (substate : Substate) (_ : Meter) (ended : Evm fork Meter) : Prop :=
  StaticMessage state message →
    (TransactionState.SameOutside [] state ended.state ∧
      ended.state.blockState = state.blockState) ∧
    ended.state.codeWrites = state.codeWrites ∧ ended.substate.logs = substate.logs

/-- A step of a static frame is quiet, when the message that it sends keeps the state. -/
private theorem quiet_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (hf : StaticFrame evm) (h : step fork evm = .ok result) :
    result.Keeps Quiet (ChildRelByKind KeptByMessage fun _ _ _ _ _ => True) evm := by
  have hr := staticTouchResult_step hf.1 hf.2.1 hf.2.2 h
  cases result with
  | next after => exact .of_staticStep hr
  | child caller message resume =>
    obtain ⟨sent, hmsg, resumes⟩ := hr
    refine ⟨.of_staticStep sent, fun child after resumed kept => ?_⟩
    obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp hmsg.2.1
    simp only [ChildRelByKind, ht] at kept
    obtain ⟨⟨same, block⟩, codes, logs⟩ := kept hmsg
    have ctx := sameContext_of_step_eq_child h resumed
    refine ⟨resumes [] child after resumed (.of_sameOutside same) block (by simp), ?_, ?_⟩
    · rw [ctx.state, state_incorporateChild, codes, sent.tracker.rest]; rfl
    · -- The logs of the child start empty, so the caller takes in none.
      have empty : passedLogs child = #[] := by
        unfold passedLogs
        split
        · rfl
        · exact logs
      rw [ctx.substate, logs_incorporateChild, empty, Array.append_empty, sent.logs]

/-- From Paris, a static message enters a state with the same accounts, codes and logs. -/
private theorem kept_entered (hfork : .paris ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (hmsg : StaticMessage state message)
    (h : Entered fork message state substate entry entrySubstate) :
    (TransactionState.SameOutside [] state entry ∧ entry.blockState = state.blockState) ∧
      entry.codeWrites = state.codeWrites ∧ entrySubstate.logs = substate.logs := by
  have start : startState fork message state = state :=
    (startState_cases message state).elim (fun h => absurd h.1 (Nat.not_lt.mpr hfork)) (·.2)
  rw [Entered, start] at h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨moves, moved, rfl⟩
  · exact ⟨⟨.refl _ _, rfl⟩, rfl, rfl⟩
  · -- A value goes back to its own sender, so the move changes nothing and adds no log.
    obtain ⟨self, code⟩ := hmsg.2.2.2 moves.1 moves.2
    refine ⟨⟨?_, TransactionState.blockState_moveEther moved⟩, codeWrites_moveEther moved,
      by simp [pushTransferLog, self]⟩
    rw [self] at moved
    exact TransactionState.sameOutside_moveEther_self code moved

/-- From Paris, a static message keeps the codes that the transaction wrote, and adds no log. -/
private theorem keeps_processMessage_static [LawfulGasMeter Meter] (hfork : .paris ≤ fork) :
    ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas),
      StaticMessage state message →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        ended.val.state.codeWrites = state.codeWrites ∧
          ended.val.substate.logs = substate.logs := by
  intro message state substate meter held hmsg ended h
  refine (((processMessage_rel_byKind (R := Quiet) (Inv := StaticFrame) (Mcall := KeptByMessage)
    (Mcreate := fun _ _ _ _ _ => True) (fun _ => .of_staticStep (.refl _))
    (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩)
    (fun hf hab => .of_touchStep hab.1 hf)
    (fun _ _ _ => .of_staticStep (staticStep_exceptionalHalt _ _)) quiet_step
    (fun _ _ => .of_staticStep ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl⟩)
    (fun h _ => .of_staticStep (staticStep_runPrecompile h)) ?_ (fun _ _ _ => trivial) _).1
    message state substate meter held rfl ended h) hmsg).2
  intro message state entry substate entrySubstate meter ended entered ran hmsg
  obtain ⟨⟨same, block⟩, codes, logs⟩ := kept_entered hfork hmsg entered
  obtain ⟨touch, codes', logs'⟩ := ran (.start (.of_sameOutside same hmsg) _ _)
  have block' := touch.blockState.trans block
  rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  · exact ⟨⟨TransactionState.sameOutside_restoreTxState block', block'⟩,
      (sameWrites_restoreTxState _ _).codeWrites, logs'.trans logs⟩
  · exact ⟨⟨same.trans touch.state.1, block'⟩, codes'.trans codes, logs'.trans logs⟩

/-- From Paris, the state after a static message reads as the state before it. -/
theorem readsAs_processMessage_static [LawfulGasMeter Meter] (hfork : .paris ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hmsg : StaticMessage state message) {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    TransactionState.ReadsAs ended.val.state state := by
  obtain ⟨same, block⟩ := processMessage_static hfork _ _ _ _ _ held rfl hmsg _ h
  refine ⟨same, fun codeHash => ?_⟩
  simp only [TransactionState.getCode, block,
    (keeps_processMessage_static hfork _ _ _ _ held hmsg _ h).1]

/-- From Paris, a static message adds no log. -/
theorem logs_processMessage_static [LawfulGasMeter Meter] (hfork : .paris ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hmsg : StaticMessage state message) {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    ended.val.substate.logs = substate.logs :=
  (keeps_processMessage_static hfork _ _ _ _ held hmsg _ h).2

end DepositFv
