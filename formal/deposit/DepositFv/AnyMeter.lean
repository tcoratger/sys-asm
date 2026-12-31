module

public import DepositFv.Memory
public import SystemRegistryFv.Messages
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.CallStepMeter

/-!
# Runs under any gas meter

- A frame under a meter is seen through counters of arbitrarily large gas.
- A counter triple monotone in gas carries to a run under the meter, up to a frame that it names.
- Or the run fails quietly: it ends with an error and an empty output.
- CALL and STATICCALL fail, skip their message, or resume from it, whatever the meter.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open SystemRegistryFv (meterReady_of_at at_startFrame_any)

variable {fork : Fork} {M : Type} [GasMeter M] {code : ByteArray} {message : Message fork}
  {pc : Nat} {stack : List U256} {memory : ByteArray} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)}

/-! ## Frames under a meter, seen through counters -/

/-- Under counters of arbitrarily large gas, the frame moved to a counter meets `P`. -/
def Cofinal (P : Evm fork Nat → Prop) (m : Evm fork M) : Prop :=
  ∀ b, ∃ g ≥ b, P (asCounter m g)

/-- A frame under a meter that knows ranges of memory, moved to a counter of any gas. -/
def KnownAny (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (size : Nat) (facts : List (Nat × ByteArray)) (state : TransactionState) (substate : Substate)
    (returnData : ByteArray) (m : Evm fork M) : Prop :=
  ∀ g, Known code message pc stack size facts g state substate returnData (asCounter m g)

omit [GasMeter M] in
/-- A frame that knows ranges of memory under one counter does so under every counter. -/
theorem KnownAny.of_counter {m : Evm fork M} {gas g : Nat}
    (h : Known code message pc stack size facts gas state substate returnData (asCounter m g)) :
    KnownAny code message pc stack size facts state substate returnData m := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10, a11, a12, a13⟩, b⟩ := h
  exact fun _ => ⟨⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩, b⟩

omit [GasMeter M] in
/-- A frame of a code under one counter is a frame of it under every counter. -/
theorem At.counter {m : Evm fork M} {gas g : Nat}
    (h : At code message pc stack memory gas state substate returnData (asCounter m g)) (g' : Nat) :
    At code message pc stack memory g' state substate returnData (asCounter m g') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩

omit [GasMeter M] in
/-- A frame of checked code at an opcode that knows ranges of memory is ready for the meter.

That holds under every counter, and it has a given amount of gas or more under large counters. -/
theorem KnownAny.cofinal {k : Nat} {m : Evm fork M}
    (hk : KnownAny code message pc stack size facts state substate returnData m)
    (supported : SupportedCode code = true) (hpos : pc ∈ opcodePositions code) :
    Cofinal (fun z => MeterReady z ∧
      ∃ g, k ≤ g ∧ Known code message pc stack size facts g state substate returnData z) m :=
  fun b => ⟨b + k, Nat.le_add_right b k, meterReady_of_at (hk _).1 supported (.inr hpos), _,
    Nat.le_add_left k b, hk _⟩

omit [GasMeter M] in
/-- A frame that failed quietly: it ended with an error and an empty output. -/
def QuietFail (s : Evm fork M) : Prop :=
  s.error ≠ none ∧ s.output = .empty

omit [GasMeter M] in
/-- A frame with no error did not end with an error and an empty output. -/
theorem not_quietFail {s : Evm fork M} (hok : s.error = none) : ¬QuietFail s :=
  fun h => h.1 hok

/-! ## A run through a triple over steps monotone in gas -/

section Loop

variable [LawfulGasMeter M] {bound : Nat} {runChild : MessageRunner fork M bound}

/-- A run under a meter, through a counter triple over steps monotone in gas.

The triple ends in a stopped frame of `Q`, a stuck frame, or a frame of `R`.

Unless the run fails quietly, it ends as `Q` says, or goes on from a frame of `R`.

Both are under large counters. -/
theorem meter_step {P Q R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ Q z) ∨ Stuck z ∨ R z)
    {evm s : Evm fork M} (hp : Cofinal (fun z => MeterReady z ∧ P z) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : ¬QuietFail s) :
    Cofinal Q s ∨ ∃ m, Cofinal R m ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  rcases runFrame_of_hoareG_stops (Q := Q) (R := R) hp h hs with
    ⟨-, quiet | hq⟩ | ⟨m, -, hR, w, hm⟩
  · exact absurd quiet hok
  · exact .inl hq
  · exact .inr ⟨m, hR, w, hm⟩

/-- A run under a meter, through a triple that ends with an error and an empty output, or in `R`.

Unless the run ends that way too, it goes on from a frame of `R` under large counters. -/
theorem meter_next {P R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ QuietFail z) ∨ Stuck z ∨ R z)
    {evm s : Evm fork M} (hp : Cofinal (fun z => MeterReady z ∧ P z) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : ¬QuietFail s) :
    ∃ m, Cofinal R m ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  rcases meter_step h hp within hs hok with hq | hm
  · obtain ⟨g, -, hq⟩ := hq 0
    -- The counter frame keeps the error and the output of `s`.
    exact absurd hq hok
  · exact hm

/-! ## A step that sends a message -/

/-- A run through a step that sends a message goes on from the resumed frame.

That holds unless the run ends with an error and an empty output. -/
theorem run_of_child {evm s caller : Evm fork M} {msg : Message fork}
    {resume : Evm fork M → Except EvmError (Evm fork M)} (running : evm.running = true)
    (sent : step fork evm = .ok (.child caller msg resume))
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : ¬QuietFail s) :
    ∃ lt child after, runChild caller msg lt = .ok child ∧ resume child.1 = .ok after ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  have lt : msg.gas < bound := Nat.lt_of_lt_of_le (step_decreases fork running sent).1 within
  cases hc : runChild caller msg lt with
  | error e =>
    rw [runFrame_of_runChild_eq_error running sent lt hc] at hs
    cases hs
  | ok child =>
    cases hr : resume child.1 with
    | error e =>
      cases ha : e.aborts with
      | false =>
        rw [runFrame_of_step_eq_child_error running sent lt hc hr ha] at hs
        cases hs
        exact absurd ⟨by simp [exceptionalHalt], rfl⟩ hok
      | true =>
        rw [runFrame_of_step_eq_child_abort running sent lt hc hr ha] at hs
        cases hs
    | ok after =>
      exact ⟨lt, child, after, hc, hr, _,
        (runFrame_of_step_eq_child running sent lt hc hr).symm.trans hs⟩

/-! ## CALL and STATICCALL under any meter -/

/-- A call with no value to an address, under any meter, in a run that does not fail quietly.

The address holds a code that is no delegation, and the run goes on from the frame after the call.

With too deep a frame, the call sends no message.

Otherwise the runner ends the message with a frame that meets `callee`, and the caller resumes. -/
theorem call_run_meter {callee : Evm fork M → Message fork → Evm fork M → Prop}
    (meets : MeetsOk callee runChild) (hfork : .berlin ≤ fork) {kind : CallKind} {op : Op}
    {asked dest i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {evm s : Evm fork M} (running : evm.running = true)
    -- The program counter is at the opcode of the call.
    (hlt : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op)
    (hkind : callKindOf op = some kind)
    -- CALL pops a value, here 0.
    (hst : evm.stack.val =
      asked :: dest :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The address holds a code that is no delegation.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked dest)).codeHash =
      .ok calleeCode)
    (hplain : delegatedAddress calleeCode = none)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : ¬QuietFail s) :
    ∃ after, ((STACK_DEPTH_LIMIT < evm.message.depth + 1 ∧
        CallSkipped evm dest i isz o osz rest none after) ∨
      ∃ caller msg child,
        CallSendsAny kind evm asked dest i isz o osz calleeCode none caller msg ∧
          callee caller msg child ∧ CallResumed evm i isz o osz rest caller child after) ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  have hstep : step fork evm = callStep kind evm := step_of_callKindOf hlt hop hkind
  rcases callStep_cases_of_routes (kind := kind) (route := none) hfork hst hcode
      (fun _ => hplain) (fun h => by cases h) with
    fails | ⟨deep, after, hcall, hskip⟩ | ⟨-, caller, msg, resume, hcall, hsend, hres⟩
  · -- The step fails, so the run ends with an error.
    rw [← hstep] at fails
    exact absurd (failed_of_stepFails running fails hs) hok
  · -- One more frame is too deep, and the frame goes on with no message.
    rw [runFrame_of_step_eq_next running (hstep.trans hcall)] at hs
    exact ⟨after, .inl ⟨deep, hskip⟩, _, hs⟩
  · -- The message runs, and the caller resumes from the frame that ends it.
    obtain ⟨lt, child, after, hc, hr, w, hrun⟩ :=
      run_of_child running (hstep.trans hcall) within hs hok
    obtain ⟨after', hr', hresumed⟩ := hres child.1
    rw [hr] at hr'
    cases hr'
    exact ⟨after, .inr ⟨caller, msg, child.1, hsend, meets caller msg lt child hc, hresumed⟩,
      w, hrun⟩

end Loop

end DepositFv
