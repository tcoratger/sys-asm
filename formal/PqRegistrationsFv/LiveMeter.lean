module

public import PqRegistrationsFv.Live
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger
public import PqRegistrationsFv.StateGas

/-!
# Liveness under the state gas meter: the parts both contracts share

- The verifier assumption under the state gas meter holds of the interpreter.
- The interpreter never fails on a message that covers a message to the verifier.
- A specification under one counter runs a covering frame under that meter to its end.
- From Glamsterdam, that run keeps the ledger of state gas, so a call that adds pays its writes.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)

variable {fork : Fork}

/-! ## The verifier under the state gas meter -/

/-- The assumption on the calls to the verifier code, under the state gas meter.

Each one ends with a stopped frame of the answer under one counter, with a meter. -/
abbrev VerifiesMeter (verdict : ByteArray → Bool) :
    Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop :=
  RunsAsMeter Verifier.CODE VerifierCall (VerifierAnswers verdict)

/-- A call of the contracts stays one when the message gains gas or reservoir. -/
theorem verifierCall_covers {message message' : Message fork} {state : TransactionState}
    {substate : Substate} (covers : MessageCovers message message')
    (h : VerifierCall message state substate) : VerifierCall message' state substate := by
  obtain ⟨hv, hgas, rest⟩ := h
  rw [covers.2]
  exact ⟨hv, Nat.le_trans hgas covers.1, rest⟩

/-- A frame that ends a covering message as assumed ends the message up to gas, under one counter.
-/
theorem verifiesUpToGas_lowerMeter {verdict : ByteArray → Bool} {caller : Evm fork Nat}
    {caller' : Evm fork StateGasMeter} {message message' : Message fork}
    {child : Evm fork StateGasMeter} (follows : FollowsMeter caller caller')
    (covers : MessageCovers message message') (fits : message'.gas < 2 ^ 256)
    (h : VerifiesMeter verdict caller' message' child) :
    VerifiesUpToGas verdict caller message (lowerMeter child message) :=
  h.lowerMeter (fun _ _ st ss c hg => verifierCall_covers (state := st) (substate := ss) c hg)
    follows covers fits

/-- **The verifier assumption under the state gas meter holds of the interpreter.**

The runner of that meter meets it, with the verdict of leanXMSS, for each bound on the gas of
messages. -/
theorem meets_verifiesMeter_xmss (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (VerifiesMeter xmssVerdict) (processRunner (Meter := StateGasMeter) fork bound) := by
  have h := LeanXmssFv.meets_answers_meter hfork bound
  refine ⟨fun caller message lt child ran hcode htarget noValue noPrecompile hcall fits => ?_,
    h.aborts⟩
  obtain ⟨hv, hgas, pk, signed, sig, hpk, hsigned, hsig, hdata⟩ := hcall
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  obtain ⟨stopped, meter, ⟨⟨-, hres⟩, hstate, hsub, hleft⟩, below, hchild⟩ :=
    h.ok caller message lt child ran (hcode.trans verifier_code_eq) htarget noValue noPrecompile
      ⟨hsize, verifier_gas_eq ▸ hgas⟩ fits
  rw [answer_of_call (state := caller.state) (substate := caller.substate.child)
    ⟨hv, pk, signed, sig, hpk, hsigned, hsig, hdata⟩] at hres
  have hstart := startState_of_paris (Nat.le_trans (by decide) hfork) message caller.state
  exact ⟨stopped, meter, ⟨hres.1, hres.2, hstate.trans hstart, hsub, verifier_gas_eq ▸ hleft⟩,
    below, hchild⟩

/-- The interpreter never fails on a message that covers a message to the verifier.

That holds under the state gas meter, for a message whose gas fits a word. -/
theorem processRunner_ne_error_meter (hfork : .shapella ≤ fork) (bound : Nat)
    {caller : Evm fork StateGasMeter} {message : Message fork} (lt : message.gas < bound)
    (fits : message.gas < 2 ^ 256) (e : EvmError)
    (h : CoversMessage VerifierMessage caller message) :
    processRunner (Meter := StateGasMeter) fork bound caller message lt ≠ .error e := by
  obtain ⟨low, m, -, covers, hcode, htarget, noValue, noPrecompile, -, hgas, pk, signed, sig, hpk,
    hsigned, hsig, hdata⟩ := h
  have same := covers.2
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  have ht' : message.target = some target := by rw [same]; exact ht
  simp only [processRunner, ht']
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [same]
    show m.calldata.size < 2 ^ 64
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  have hcode' : message.code = LeanXmssFv.CODE := by
    rw [same]; exact hcode.trans verifier_code_eq
  have covered := (LeanXmssFv.answers (message := message)
    (state := startState fork message caller.state) (substate := caller.substate.child)
    (returnData := .empty) hfork hsize
    (verifier_gas_eq ▸ Nat.le_trans hgas covers.1)).covered
    (fun _ hat => hat.ready LeanXmssFv.supportedCode_CODE (zero_boundary _))
    (fun _ hq => by
      obtain ⟨⟨-, hres⟩, -⟩ := hq
      unfold Carried
      split at hres
      · exact Or.inl hres.1
      · exact Or.inr hres.1)
  have start : Covered (At LeanXmssFv.CODE message 0 [] .empty message.gas
      (startState fork message caller.state) caller.substate.child .empty)
      (startFrame message (startState fork message caller.state) caller.substate.child
        (GasMeter.start message.gas message.reservoir)) :=
    ⟨_, at_startFrame hcode' _ _, ⟨_, Nat.le_refl _, rfl⟩, by
      simpa [startFrame, GasMeter.gasHeld, GasMeter.start, StateGasMeter.gasHeld,
        StateGasMeter.start] using fits⟩
  obtain ⟨stopped, hrun, -⟩ := covered.runFrame (bound := message.gas)
    (runChild := processRunner fork message.gas) start
    (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  have noValue' : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) := by
    rw [same]; exact noValue
  have noPrecompile' : precompileAddress fork message = none := by
    rw [same]; exact noPrecompile
  have hmap := processMessage_map_val (state := caller.state) noValue' noPrecompile' hrun
  intro herr
  rw [herr] at hmap
  cases hmap

/-! ## Runs under the state gas meter -/

/-- The start frame of a message under the state gas meter covers the start frame under one counter.
-/
theorem covered_startFrame {code : ByteArray} {message : Message fork} (hcode : message.code = code)
    (state : TransactionState) (substate : Substate) (fits : message.gas < 2 ^ 256) :
    Covered (At code message 0 [] .empty message.gas state substate .empty)
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)) :=
  ⟨_, at_startFrame hcode _ _, ⟨_, Nat.le_refl _, rfl⟩, by
    simpa [startFrame, GasMeter.gasHeld, GasMeter.start, StateGasMeter.gasHeld,
      StateGasMeter.start] using fits⟩

/-- A specification over checked code under one counter runs a covering frame to its end.

The run is under the state gas meter, and it stops in a frame that follows a frame of `Q`.

The runner meets the assumption under that meter, and never fails on a covering message of `S`.
-/
theorem runFrame_covered {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    {S : Evm fork Nat → Message fork → Prop} {P Q : Evm fork Nat → Prop}
    -- The specification under one counter, whose runner may fail on the messages of `S`.
    (h : SpecOn fork callee S P Q)
    -- Each frame of the precondition has checked code, its flags, an opcode position and no error.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- Any bound on the gas of messages, and a runner that meets the assumption under the meter.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    (meets : MeetsOk calleeH runChild)
    -- The runner never fails on a message that covers one of `S`, with gas that fits a word.
    (never : ∀ caller message lt e, message.gas < 2 ^ 256 → CoversMessage S caller message →
      runChild caller message lt ≠ .error e)
    -- A frame that covers a frame of `P`, within the bound.
    {evm : Evm fork StateGasMeter} (start : Covered P evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped ∧
      ∃ low, Q low ∧ FollowsMeter low stopped := by
  rcases (h.covered (calleeH := calleeH) ready ends compat).runFrame meets start within with
    ⟨stopped, hrun, low, hq, follows, -⟩ |
      ⟨after, caller, message, _, lt, e, reach, -, sent, hS, hfail, -⟩
  · exact ⟨stopped, hrun, low, hq, follows⟩
  · -- The message holds less gas than the frame that sends it, which fits a word.
    have fits : message.gas < 2 ^ 256 := by
      have := (step_child_lt sent).1
      have := reach.gasHeld_le StepBy.gasHeld_le
      obtain ⟨-, -, -, held⟩ := start
      omega
    exact absurd hfail (never caller message lt e fits hS)

/-- A specification over checked code with no message runs a covering frame to its end.

The run is under the state gas meter, under any runner of messages. -/
theorem runFrame_covered_noMessage {P Q : Evm fork Nat → Prop}
    (h : SpecOn fork (fun _ _ _ => True) (fun _ _ => False) P Q)
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    (ends : ∀ low, Q low → Carried low.error) {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {evm : Evm fork StateGasMeter}
    (start : Covered P evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped ∧
      ∃ low, Q low ∧ FollowsMeter low stopped :=
  runFrame_covered (calleeH := fun _ _ _ => True) h ready ends (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ ⟨_, _, _, _, hS⟩ => hS.elim) start within

/-- A specification of the add path over checked code runs a covering frame to its end.

The run is under the state gas meter and its interpreter, with the vendored leanXMSS verifier. -/
theorem runFrame_covered_xmss (hfork : .shapella ≤ fork) {P Q : Evm fork Nat → Prop}
    (h : SpecOn fork (VerifiesUpToGas xmssVerdict) VerifierMessage P Q)
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    (ends : ∀ low, Q low → Carried low.error) {bound : Nat} {evm : Evm fork StateGasMeter}
    (start : Covered P evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      ∃ low, Q low ∧ FollowsMeter low stopped :=
  runFrame_covered h ready ends
    (fun _ _ _ _ _ follows covers fits h => verifiesUpToGas_lowerMeter follows covers fits h)
    (meets_verifiesMeter_xmss hfork bound).meetsOk
    (fun _ _ lt e fits hS => processRunner_ne_error_meter hfork bound lt fits e hS) start within

/-! ## Runs that keep the ledger of state gas -/

/-- From Glamsterdam, a specification over code that the ledger follows runs a covering frame.

The run is under the state gas meter, and it stops in a frame that follows a frame of `Q`.

That frame has the ledger of the start, if it has no error.

Each child of a static message must keep the ledger. -/
theorem runFrame_coveredLedger (hfork : .glamsterdam ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    {S : Evm fork Nat → Message fork → Prop} {P Q : Evm fork Nat → Prop}
    -- The specification under one counter, whose runner may fail on the messages of `S`.
    (h : SpecOn fork callee S P Q)
    -- Each frame of the precondition has checked code, its flags, an opcode position and no error.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- A frame that ends a static message under the assumption keeps the ledger.
    (child : ∀ caller message child, calleeH caller message child →
      StaticMessage caller.state message → ChildLedger caller message child)
    -- Any bound on the gas of messages, and a runner that meets the assumption under the meter.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    (meets : MeetsOk calleeH runChild)
    -- The runner never fails on a message that covers one of `S`, with gas that fits a word.
    (never : ∀ caller message lt e, message.gas < 2 ^ 256 → CoversMessage S caller message →
      runChild caller message lt ≠ .error e)
    -- A frame that covers a frame of `P` with the ledger `k`, within the bound.
    {k : Int} {evm : Evm fork StateGasMeter} (start : Covered P evm) (ledger : LedgerAt k evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped ∧
      (∃ low, Q low ∧ FollowsMeter low stopped) ∧ LedgerAt k stopped := by
  rcases (h.coveredLedger hfork ready ends compat child k).runFrame meets ⟨start, ledger⟩
      within with
    ⟨stopped, hrun, ⟨low, hq, follows, -⟩, hl⟩ |
      ⟨after, caller, message, _, lt, e, reach, -, sent, hS, hfail, -⟩
  · exact ⟨stopped, hrun, ⟨low, hq, follows⟩, hl⟩
  · -- The message holds less gas than the frame that sends it, which fits a word.
    have fits : message.gas < 2 ^ 256 := by
      have := (step_child_lt sent).1
      have := reach.gasHeld_le StepBy.gasHeld_le
      obtain ⟨-, -, -, held⟩ := start
      omega
    exact absurd hfail (never caller message lt e fits hS)

/-- The assumption on the calls to the verifier code, with the ledger of a static message. -/
abbrev VerifiesLedger (verdict : ByteArray → Bool) (caller : Evm fork StateGasMeter)
    (message : Message fork) (child : Evm fork StateGasMeter) : Prop :=
  VerifiesMeter verdict caller message child ∧
    (StaticMessage caller.state message → ChildLedger caller message child)

/-- From Glamsterdam, a specification of the add path over code that the ledger follows runs.

The run is under the state gas meter and its interpreter, with the vendored leanXMSS verifier.

It stops in a frame that follows a frame of `Q`, and that has the ledger of the start. -/
theorem runFrame_coveredLedger_xmss (hfork : .glamsterdam ≤ fork) {P Q : Evm fork Nat → Prop}
    (h : SpecOn fork (VerifiesUpToGas xmssVerdict) VerifierMessage P Q)
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    (ends : ∀ low, Q low → Carried low.error) {bound : Nat} {k : Int}
    {evm : Evm fork StateGasMeter} (start : Covered P evm) (ledger : LedgerAt k evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      (∃ low, Q low ∧ FollowsMeter low stopped) ∧ LedgerAt k stopped := by
  have shapella : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  exact runFrame_coveredLedger (calleeH := VerifiesLedger xmssVerdict) hfork h ready ends
    (fun _ _ _ _ _ follows covers fits h => verifiesUpToGas_lowerMeter follows covers fits h.1)
    (fun _ _ _ h => h.2)
    (fun caller message lt child hr =>
      ⟨(meets_verifiesMeter_xmss shapella bound).meetsOk caller message lt child hr,
        processRunner_childLedger hfork bound caller message lt child hr⟩)
    (fun _ _ lt e fits hS => processRunner_ne_error_meter shapella bound lt fits e hS) start ledger
    within

/-- The start frame of a message keeps the ledger of state gas of its state.

It has used no state gas, so its ledger is less the state gas of the fresh slots of the state. -/
theorem ledgerAt_startFrame {message : Message fork} (hcode : LedgerCode message.code = true)
    (state : TransactionState) (substate : Substate) :
    LedgerAt (-(STORAGE_SET_STATE_GAS * state.freshSlots.card : Int))
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)) :=
  ⟨hcode, fun _ => by
    simp [slotLedger, startFrame, GasMeter.start, StateGasMeter.stateGasUsed_start]⟩

/-- **From Glamsterdam, a call that adds pays the state gas of the writes of its request.**

Its frame stops with no error and keeps the ledger of state gas.

It holds the writes of an insertion into the queue, and the words before the transaction. -/
theorem stateGasUsed_insert (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hself : precompileAddress fork message = none)
    (hv : message.value = 0) {words : List U256}
    {stopped : Evm fork StateGasMeter}
    (hrun : runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
      (startFrame message state substate (GasMeter.start message.gas message.reservoir))
      (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped)
    (herr : stopped.error = none)
    (hw : WritesStorage message.currentTarget
      (insert words (storageOf state message.currentTarget)) state stopped.state)
    (horig : stopped.state.getStorageOriginal = state.getStorageOriginal)
    (ledger : LedgerAt (-(STORAGE_SET_STATE_GAS * state.freshSlots.card : Int)) stopped) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.gas.stateGasUsed = insertStateGas fork (originalOf state message.currentTarget)
        words (storageOf state message.currentTarget) := by
  have hstart := startState_of_paris (Nat.le_trans (by decide) hfork) message state
  have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) := fun h => h.2 hv
  rw [← hstart] at hrun
  obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
    (fun h => processMessage_map_val noValue hself h) hrun
  refine ⟨ended, hpm, ?_⟩
  rw [hend]
  simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
  -- The ledger gives the state gas of the fresh slots that the frame adds.
  have hl := ledger.2 herr
  simp only [slotLedger] at hl
  have hcard := card_freshSlots_of_writesStorage (writtenSlots (insertWrites words
    (storageOf state message.currentTarget))) hw horig fun k hk => by
      rw [← applyWrites_insertWrites]
      exact applyWrites_of_notMem hk
  rw [insertStateGas_eq hfork, ← hcard]
  rw [storageSetStateGas_eq] at *
  omega

/-! ## The ends of the add path -/

section Add

variable {add : Option ((U256 → U256) × ByteArray)} {message : Message fork}
  {state : TransactionState} {substate : Substate}

/-- A frame that stops the add path as the EIP's add function `add` says has no error, or a revert.
-/
theorem carried_of_addStops {low : Evm fork Nat}
    (h : match add with
      | some (store, data) =>
        low.error = none ∧ low.output = .empty ∧
          WritesStorage message.currentTarget store state low.state ∧
          low.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none low) :
    Carried low.error := by
  rcases add with _ | ⟨store, data⟩
  · exact .inr h.2.1
  · exact .inl h.1

/-- A frame under the state gas meter stops the add path as the frame under one counter it follows.
-/
theorem addStops_followsMeter {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : match add with
      | some (store, data) =>
        low.error = none ∧ low.output = .empty ∧
          WritesStorage message.currentTarget store state low.state ∧
          low.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none low)
    (follows : FollowsMeter low high) :
    match (generalizing := false) add with
    | some (store, data) =>
      high.error = none ∧ high.output = .empty ∧
        WritesStorage message.currentTarget store state high.state ∧
        high.substate.logs = substate.logs.push
          { address := message.currentTarget, topics := [], data := data }
    | none =>
      TransactionState.ReadsAs high.state state ∧ high.error = some .revert ∧
        high.output = .empty := by
  obtain ⟨_, -, rfl⟩ := follows
  rcases add with _ | ⟨store, data⟩ <;> exact h

end Add

end PqRegistrationsFv
