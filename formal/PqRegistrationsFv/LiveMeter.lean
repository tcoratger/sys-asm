module

public import PqRegistrationsFv.Live
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger
public import PqRegistrationsFv.StateGas
public import PqRegistrationsFv.AnyMeter

/-!
# Liveness under the state gas meter: the parts both contracts share

- The verifier assumption under the state gas meter holds of the interpreter.
- The interpreter never fails on a message that covers a message to the verifier.
- A specification under one counter runs a covering frame under that meter to its end.
- From Glamsterdam, the fresh slots that an insertion adds give the state gas of its writes.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address)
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

/-- A frame that ends a covering message as assumed ends it up to gas, under one counter. -/
theorem verifiesUpToGas_lowerMeter {verdict : ByteArray → Bool} {caller : Evm fork Nat}
    {caller' : Evm fork StateGasMeter} {message message' : Message fork}
    {child : Evm fork StateGasMeter} (follows : FollowsMeter caller caller')
    (covers : MessageCovers message message') (fits : message'.gas < 2 ^ 256)
    (h : VerifiesMeter verdict caller' message' child) :
    VerifiesUpToGas verdict caller message (lowerMeter child message) :=
  h.lowerMeter (fun _ _ st ss c hg => verifierCall_covers (state := st) (substate := ss) c hg)
    follows covers fits

/-- **The verifier assumption under the state gas meter holds of the interpreter.**

The runner meets it, with the verdict of leanXMSS, for each bound on the gas of messages. -/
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

/-- The start frame of a message under any state gas meter covers a frame under one counter.

That frame holds the execution gas left in the meter.
The gas that the meter holds must fit a word. -/
theorem covered_startFrame_from {code : ByteArray} {message : Message fork}
    (hcode : message.code = code) (state : TransactionState) (substate : Substate)
    {meter : StateGasMeter} (fits : GasMeter.gasHeld meter < 2 ^ 256) :
    Covered (At code message 0 [] .empty meter.gasLeft state substate .empty)
      (startFrame message state substate meter) :=
  ⟨_, at_startFrame_any hcode state substate meter meter.gasLeft, ⟨meter, Nat.le_refl _, rfl⟩,
    fits⟩

/-- The start frame of a message under the state gas meter covers the one under one counter. -/
theorem covered_startFrame {code : ByteArray} {message : Message fork} (hcode : message.code = code)
    (state : TransactionState) (substate : Substate) (fits : message.gas < 2 ^ 256) :
    Covered (At code message 0 [] .empty message.gas state substate .empty)
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)) :=
  covered_startFrame_from (meter := GasMeter.start message.gas message.reservoir) hcode state
    substate (by
      simpa [GasMeter.gasHeld, GasMeter.start, StateGasMeter.gasHeld, StateGasMeter.start]
        using fits)

/-- A specification over checked code under one counter runs a covering frame to its end.

- The run is under the state gas meter.
- It stops in a frame that follows a frame of the postcondition.
- The runner meets the assumption under that meter.
- It never fails on a message that covers one of the messages it may fail on. -/
theorem runFrame_covered {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    {S : Evm fork Nat → Message fork → Prop} {P Q : Evm fork Nat → Prop}
    -- The specification under one counter, with the messages its runner may fail on.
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
    -- The runner never fails on a message that covers one of those, with gas that fits a word.
    (never : ∀ caller message lt e, message.gas < 2 ^ 256 → CoversMessage S caller message →
      runChild caller message lt ≠ .error e)
    -- A frame that covers a frame of the precondition, within the bound.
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

/-! ## The state gas of an insertion -/

/-- From Glamsterdam, a message of code that the ledger follows uses the state gas of its slots.

- It starts from any state gas meter, carries no value, and ends with no error.
- The state gas it uses is that of a new slot per fresh slot, over the net change.
- A fresh slot holds a nonzero word that was zero before the transaction. -/
theorem stateGasUsed_sub_of_ledgerCode (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The code of the message is one that the ledger follows.
    (code : LedgerCode message.code = true)
    -- The code address of the message is no precompile.
    (hself : precompileAddress fork message = none)
    -- The message carries no value.
    (hv : message.value = 0)
    -- The message runs from the meter, to the frame that ends it.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- That frame has no error.
    (ok : ended.val.error = none) :
    ended.val.gas.stateGasUsed - meter.stateGasUsed = STORAGE_SET_STATE_GAS *
      ((ended.val.state.freshSlots.card : Int) - state.freshSlots.card) := by
  -- With no value, the frame of the code starts from the state and the meter of the message.
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself h
  obtain ⟨rfl, rfl⟩ := hval hv
  -- With no error, the rollback keeps the frame.
  have hok : stopped.error = none := by
    rw [hend] at ok
    unfold rollbackOnError at ok
    split at ok <;> exact ok
  rw [hend]
  simp only [rollbackOnError, hok, Option.isSome_none, Bool.false_eq_true, ite_false]
  -- The run of the frame keeps the slot ledger: state gas used less a new slot per fresh slot.
  have hl := (ledgerKept_runFrame hfork (processRunner_childLedger hfork message.gas) code rfl
    (fun _ => zero_boundary _) hs hok).2
  simp only [slotLedger, startFrame] at hl
  rw [Int.mul_sub]
  omega

/-- The meter that a message starts with has used no state gas. -/
theorem stateGasUsed_gasMeter_start (gas reservoir : Nat) :
    (GasMeter.start (Meter := StateGasMeter) gas reservoir).stateGasUsed = 0 :=
  StateGasMeter.stateGasUsed_start gas reservoir

/-- A message that fails uses the state gas its meter had used, from a meter that enters a frame.

Such a meter has drawn no state gas from the gas left, and its baseline is its reservoir. -/
theorem stateGasUsed_processMessage_of_error_from {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The meter has no state gas from the gas left, and its baseline is its reservoir.
    (entry : meter.spill = 0 ∧ meter.baseline = meter.reservoir)
    -- The message runs from the meter, to the frame that ends it.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- That frame has an error.
    (failed : ended.val.error ≠ none) :
    ended.val.gas.stateGasUsed = meter.stateGasUsed := by
  -- A failure restores the reservoir to the baseline and drops the state gas from the gas left.
  obtain ⟨hspill, hres⟩ := StateGasMeter.processMessage_of_error h failed
  -- The message keeps the starting reservoir and the committed state gas of its meter.
  have hg := StateGasMeter.processMessage_grant h
  have hc := StateGasMeter.processMessage_committed h
  simp only [StateGasMeter.stateGasUsed, hspill, hres, hg, hc, entry.1, entry.2]

/-- From Glamsterdam, the state gas of the fresh slots of an insertion is that of its writes.

- The state after the call holds the writes of an insertion and the words before the transaction.
- The state gas used is that of a new slot per fresh slot, over the net change. -/
theorem stateGasUsed_eq_insertStateGas (hfork : .glamsterdam ≤ fork) {target : Address}
    {words : List U256} {state post : TransactionState} {used : Int}
    (hused : used = STORAGE_SET_STATE_GAS * ((post.freshSlots.card : Int) - state.freshSlots.card))
    (hw : WritesStorage target (insert words (storageOf state target)) state post)
    (horig : post.getStorageOriginal = state.getStorageOriginal) :
    used = insertStateGas fork (originalOf state target) words (storageOf state target) := by
  have hcard := card_freshSlots_of_writesStorage (writtenSlots (insertWrites words
    (storageOf state target))) hw horig fun k hk => by
      rw [← applyWrites_insertWrites]
      exact applyWrites_of_notMem hk
  rw [insertStateGas_eq hfork, ← hcard, hused]

/-! ## The ends of the add path -/

section Add

variable {add : Option ((U256 → U256) × ByteArray)} {message : Message fork}
  {state : TransactionState} {substate : Substate}

/-- A frame that stops the add path as the EIP says has no error, or a revert. -/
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

/-- A frame under the state gas meter stops the add path as the frame it follows does. -/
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
