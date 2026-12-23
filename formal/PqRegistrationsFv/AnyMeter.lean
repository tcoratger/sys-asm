module

public import PqRegistrationsFv.AnyGas
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
public import EthLib.Execution.Proofs.Evm.Logic.CallStepMeter

/-!
# Runs under any gas meter

- A frame under a meter is seen through counters of arbitrarily large gas.
- A counter triple monotone in gas carries to a run under the meter, up to a frame that it names.
- STATICCALL fails, skips its message, or resumes from it, whatever the meter.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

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

/-- A counter frame that knows ranges of memory does so with any gas. -/
theorem Known.any {m : Evm fork Nat} {g : Nat}
    (h : Known code message pc stack size facts g state substate returnData m) :
    KnownAny code message pc stack size facts state substate returnData m := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10, a11, a12, a13⟩, b⟩ := h
  exact fun _ => ⟨⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩, b⟩

/-- A counter frame that knows ranges of memory with any gas does so with its own gas. -/
theorem KnownAny.nat {m : Evm fork Nat}
    (h : KnownAny code message pc stack size facts state substate returnData m) :
    Known code message pc stack size facts m.gas state substate returnData m :=
  h m.gas

omit [GasMeter M] in
/-- A frame of a code under one counter is a frame of it under every counter. -/
theorem At.counter {m : Evm fork M} {gas g : Nat}
    (h : At code message pc stack memory gas state substate returnData (asCounter m g)) (g' : Nat) :
    At code message pc stack memory g' state substate returnData (asCounter m g') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩

/-- A running frame of checked code at an opcode position is ready for a meter. -/
theorem meterReady_of_at {gas : Nat} {low : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData low)
    (supported : SupportedCode code = true)
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code) :
    MeterReady low :=
  let ⟨a, b, c, _⟩ := hat.ready supported boundary
  ⟨a, b, fun _ => c⟩

omit [GasMeter M] in
/-- The frame that a message starts under a meter, moved to any counter, is a frame of its code. -/
theorem at_startFrame_any (hcode : message.code = code) (state : TransactionState)
    (substate : Substate) (meter : M) (g : Nat) :
    At code message 0 [] .empty g state substate .empty
      (asCounter (startFrame message state substate meter) g) := by
  subst hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [GasMeter M] in
/-- A frame of checked code at an opcode, under every counter, has `k` gas or more under large
counters, and is ready for the meter there. -/
theorem cofinal_at {k : Nat} {m : Evm fork M}
    (hat : ∀ g, At code message pc stack memory g state substate returnData (asCounter m g))
    (supported : SupportedCode code = true) (hpos : pc ∈ opcodePositions code) :
    Cofinal (fun z => MeterReady z ∧
      ∃ g, k ≤ g ∧ At code message pc stack memory g state substate returnData z) m :=
  fun b => ⟨b + k, Nat.le_add_right b k, meterReady_of_at (hat _) supported (.inr hpos), _,
    Nat.le_add_left k b, hat _⟩

omit [GasMeter M] in
/-- A frame of checked code at an opcode that knows ranges of memory, under every counter, has
`k` gas or more under large counters, and is ready for the meter there. -/
theorem KnownAny.cofinal {k : Nat} {m : Evm fork M}
    (hk : KnownAny code message pc stack size facts state substate returnData m)
    (supported : SupportedCode code = true) (hpos : pc ∈ opcodePositions code) :
    Cofinal (fun z => MeterReady z ∧
      ∃ g, k ≤ g ∧ Known code message pc stack size facts g state substate returnData z) m :=
  fun b => ⟨b + k, Nat.le_add_right b k, meterReady_of_at (hk _).1 supported (.inr hpos), _,
    Nat.le_add_left k b, hk _⟩

/-- A claim for every lawful meter holds for the meter that the fork runs. -/
theorem withForkMeter_of {fork : Fork}
    {P : (Meter : Type) → [GasMeter Meter] → [LawfulGasMeter Meter] → Prop}
    (h : ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter], P Meter) :
    withForkMeter fork P := by
  unfold withForkMeter
  split <;> exact h _

/-! ## A run through a triple over steps monotone in gas -/

section Loop

variable [LawfulGasMeter M] {bound : Nat} {runChild : MessageRunner fork M bound}

/-- A run with no error, under a meter, through a counter triple over steps monotone in gas.

The triple ends in a stopped frame of `Q`, a stuck frame, or a frame of `R`.
The run ends as `Q` says, or it goes on from a frame of `R`, both under large counters. -/
theorem meter_step {P Q R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ Q z) ∨ Stuck z ∨ R z)
    {evm s : Evm fork M} (hp : Cofinal (fun z => MeterReady z ∧ P z) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    Cofinal Q s ∨ ∃ m, Cofinal R m ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  rcases runFrame_of_hoareG_until (Q := Q) (R := R) hp
      (h.consequence (fun _ h => h) fun _ hz => hz.imp (fun hq => ⟨hq.1, fun _ => hq.2⟩) id)
      hs with ⟨-, hq⟩ | ⟨m, -, hR, w, hm⟩
  · exact .inl (hq hok)
  · exact .inr ⟨m, hR, w, hm⟩

/-- A run with no error, under a meter, through a triple that ends with an error or in `R`.

The run goes on from a frame of `R` under large counters. -/
theorem meter_next {P R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ z.error ≠ none) ∨ Stuck z ∨ R z)
    {evm s : Evm fork M} (hp : Cofinal (fun z => MeterReady z ∧ P z) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ m, Cofinal R m ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  rcases meter_step h hp within hs hok with hq | hm
  · obtain ⟨g, -, hq⟩ := hq 0
    -- The counter frame keeps the error of `s`, which is none.
    exact absurd hok hq
  · exact hm

/-- A run under a meter through a triple that ends with an error or a stuck frame has an error. -/
theorem meter_fails {P : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ z.error ≠ none) ∨ Stuck z)
    {evm s : Evm fork M} (hp : Cofinal (fun z => MeterReady z ∧ P z) evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    s.error ≠ none := fun hok => by
  obtain ⟨_, hR, _⟩ := meter_next (R := fun _ => False)
    (h.consequence (fun _ h => h) fun _ h => h.elim .inl fun h => .inr (.inl h)) hp within hs hok
  obtain ⟨_, _, f⟩ := hR 0
  exact f

/-! ## A step that sends a message -/

/-- A run with no error through a step that sends a message goes on from the resumed frame. -/
theorem run_of_child {evm s caller : Evm fork M} {msg : Message fork}
    {resume : Evm fork M → Except EvmError (Evm fork M)} (running : evm.running = true)
    (sent : step fork evm = .ok (.child caller msg resume))
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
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
        simp [exceptionalHalt] at hok
      | true =>
        rw [runFrame_of_step_eq_child_abort running sent lt hc hr ha] at hs
        cases hs
    | ok after =>
      exact ⟨lt, child, after, hc, hr, _,
        (runFrame_of_step_eq_child running sent lt hc hr).symm.trans hs⟩

/-! ## STATICCALL under any meter -/

/-- STATICCALL along a route, under any meter, in a run that ends with no error.

The run goes on from the frame after the call.
With too deep a frame, the call sends no message.
Otherwise the runner ends the message with a frame that meets `callee`, and the caller resumes. -/
theorem staticcall_run_meter {callee : Evm fork M → Message fork → Evm fork M → Prop}
    (meets : MeetsOk callee runChild) (hfork : .berlin ≤ fork)
    {asked to i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray} {route : Route}
    {evm s : Evm fork M} (running : evm.running = true)
    (hlt : evm.pc < evm.code.size) (hbyte : evm.code[evm.pc] = 0xfa)
    (hst : evm.stack.val = asked :: to :: i :: isz :: o :: osz :: rest)
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash =
      .ok calleeCode)
    (hroute : Routes fork evm.state calleeCode route)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ after, ((STACK_DEPTH_LIMIT < evm.message.depth + 1 ∧
        CallSkipped evm to i isz o osz rest route after) ∨
      ∃ caller msg child,
        CallSendsAny .staticcall evm asked to i isz o osz calleeCode route caller msg ∧
          callee caller msg child ∧ CallResumed evm i isz o osz rest caller child after) ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hstep : step fork evm = callStep .staticcall evm :=
    step_of_callKindOf hlt (by rw [hbyte]; exact ofByte_of_decode rfl hbyz) rfl
  rcases callStep_cases_of_routes (kind := .staticcall) hfork hst hcode hroute with
    fails | ⟨deep, after, hcall, hskip⟩ | ⟨-, caller, msg, resume, hcall, hsend, hres⟩
  · -- The step fails, so the run ends with an error.
    rw [← hstep] at fails
    exact absurd hok (error_ne_none_of_stepFails running fails hs)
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

/-- The frame `after` of a call from `evm`, whether it sent its message or not.

It goes on at the next byte, with a flag in place of the operands.
Memory has grown for both ranges, and may hold the start of an output at the output range. -/
def Lands (evm : Evm fork M) (i isz o osz : U256) (rest : List U256) (after : Evm fork M) :
    Prop :=
  -- The code, its jump destinations and the message stay.
  after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
    after.message = evm.message ∧ after.pc = evm.pc + 1 ∧
    -- The running flag, the error and the output stay.
    after.running = evm.running ∧ after.error = evm.error ∧ after.output = evm.output ∧
    -- A flag replaces the operands.
    (∃ f, after.stack.val = f :: rest) ∧
    -- Memory grows for both ranges, and may then hold the start of an output.
    (after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy ∨
      ∃ out : ByteArray, after.memory = memoryWrite (memoryExtend evm.memory
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy) o.toNat
        (out.extract 0 (min osz.toNat out.size)))

/-- STATICCALL to an address of any code, under any meter, in a run that ends with no error.

The run goes on from a frame where the call lands. -/
theorem staticcall_run_any_meter (hfork : .berlin ≤ fork)
    {asked to i isz o osz : U256} {rest : List U256}
    {evm s : Evm fork M} (running : evm.running = true)
    (hlt : evm.pc < evm.code.size) (hbyte : evm.code[evm.pc] = 0xfa)
    (hst : evm.stack.val = asked :: to :: i :: isz :: o :: osz :: rest)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ after, Lands evm i isz o osz rest after ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hstep : step fork evm = callStep .staticcall evm :=
    step_of_callKindOf hlt (by rw [hbyte]; exact ofByte_of_decode rfl hbyz) rfl
  -- Along a route, the call fails, skips its message, or resumes from it.
  have along : ∀ {calleeCode : ByteArray} {route : Route},
      evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode →
      Routes fork evm.state calleeCode route → ∃ after, Lands evm i isz o osz rest after ∧
        ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
          runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s :=
      fun hcode hroute => by
    obtain ⟨after, hcase, w, hrun⟩ := staticcall_run_meter (callee := fun _ _ _ => True)
      (fun _ _ _ _ _ => trivial) hfork running hlt hbyte hst hcode hroute within hs hok
    rcases hcase with ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ |
      ⟨-, -, child, -, -, a1, a2, a3, a4, a5, a6, -, a7, a8, a9, -⟩
    · exact ⟨after, ⟨a1, a2, a3, a4, a7, a8, a9, ⟨0, a5⟩, .inl a6⟩, w, hrun⟩
    · exact ⟨after, ⟨a1, a2, a3, a4, a7, a8, a9, ⟨_, a5⟩, .inr ⟨_, a6⟩⟩, w, hrun⟩
  have hst' : evm.stack.val = asked :: to ::
      ((if CallKind.staticcall.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest) := hst
  cases hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash with
  | error e =>
    -- The state lacks the code: the step fails.
    have fails := callStep_fails_of_getCode_error hfork hst' hcode
    rw [← hstep] at fails
    exact absurd hok (error_ne_none_of_stepFails running fails hs)
  | ok calleeCode =>
    by_cases hdel : Fork.pectra ≤ fork ∧ ∃ d, delegatedAddress calleeCode = some d
    · obtain ⟨hp, d, hd⟩ := hdel
      cases hcd : evm.state.getCode (evm.state.getAccount d).codeHash with
      | error e =>
        -- The state lacks the code of the delegate: the step fails.
        have fails := callStep_fails_of_missing hst' hcode hp hd hcd
        rw [← hstep] at fails
        exact absurd hok (error_ne_none_of_stepFails running fails hs)
      | ok c' => exact along (route := some (d, c')) hcode ⟨hp, hd, hcd⟩
    · refine along (route := none) hcode fun hp => ?_
      cases hd : delegatedAddress calleeCode with
      | none => rfl
      | some d => exact absurd ⟨hp, d, hd⟩ hdel

end Loop

end PqRegistrationsFv
