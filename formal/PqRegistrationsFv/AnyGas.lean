module

public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.VerifierAnyGas
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.CallSteps
public import EthLib.Execution.Proofs.Evm.Logic.FaultTables
public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Logic.Call
public import EthLib.Execution.Proofs.Evm.Call.BlockState

/-!
# Runs with any gas, one counter of gas

- A run with no error from a frame goes on as a run with more gas, step by step.
- STATICCALL runs on the frame itself: it fails, pushes 0, or resumes from its message.
- A message to a contract ends as the run of its code, rolled back on an error.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)}

/-! ## Frames with more gas -/

/-- A frame with `k` more gas than `evm` is a frame of the code with `k` less gas for `evm`. -/
theorem At.of_addGas {evm : Evm fork Nat} {k : Nat}
    (h : At code message pc stack memory gas state substate returnData (addGas k evm)) :
    At code message pc stack memory (gas - k) state substate returnData evm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, h12, h13⟩
  simp only [gas_addGas] at h7
  omega

/-- A frame that knows ranges of memory, with `k` more gas, is one with `k` less for `evm`. -/
theorem Known.of_addGas {evm : Evm fork Nat} {k : Nat}
    (h : Known code message pc stack size facts gas state substate returnData (addGas k evm)) :
    Known code message pc stack size facts (gas - k) state substate returnData evm :=
  ⟨At.of_addGas h.1, h.2⟩

/-- A frame that knows ranges of memory, with `k` more gas. -/
theorem Known.addGas {evm : Evm fork Nat}
    (h : Known code message pc stack size facts gas state substate returnData evm) (k : Nat) :
    Known code message pc stack size facts (gas + k) state substate returnData (addGas k evm) :=
  ⟨h.1.addGas k, h.2⟩

/-- The frame that a message starts with `gas` is a frame of its code at 0. -/
theorem at_startFrame_nat (hcode : message.code = code) (state : TransactionState)
    (substate : Substate) (gas : Nat) :
    At code message 0 [] .empty gas state substate .empty
      (startFrame message state substate gas) := by
  subst hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## A run through a triple over steps monotone in gas -/

section Loop

variable {bound : Nat} {runChild : MessageRunner fork Nat bound}

/-- A run with no error through a triple over steps monotone in gas, from `k` less gas.

The triple ends in a stopped frame of `Q`, a stuck frame, or a frame of `R`.
The run ends as `Q` says, or it goes on from a frame of `R` with `k` less gas. -/
theorem low_step {P Q R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ Q z) ∨ Stuck z ∨ R z)
    {k : Nat} {evm s : Evm fork Nat} (hp : P (addGas k evm))
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    Q (addGas k s) ∨ ∃ m, R (addGas k m) ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  obtain ⟨z, hr, hz⟩ := h _ hp
  rcases hz with ⟨hzr, hq⟩ | hst | hR
  · rw [← low_of_reaches hr hzr k evm rfl within hs hok]
    exact .inl hq
  · exact absurd hok (not_ok_of_reaches hr hst k evm rfl within hs)
  · obtain ⟨m, within', rfl, hm⟩ := reaches_low hr k evm rfl within hs hok
    exact .inr ⟨m, hR, within', hm⟩

/-- A run with no error through a triple that ends with an error, a stuck frame or a frame of `R`.

The run goes on from a frame of `R`, with `k` less gas. -/
theorem low_next {P R : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ z.error ≠ none) ∨ Stuck z ∨ R z)
    {k : Nat} {evm s : Evm fork Nat} (hp : P (addGas k evm))
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ m, R (addGas k m) ∧ ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
      runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  rcases low_step h hp within hs hok with hq | hm
  · exact absurd hok (by simpa using hq)
  · exact hm

/-- A run with no error through a triple that ends with an error or a stuck frame is impossible. -/
theorem low_fails {P : Evm fork Nat → Prop}
    (h : HoareG fork P fun z => (z.running = false ∧ z.error ≠ none) ∨ Stuck z)
    {k : Nat} {evm s : Evm fork Nat} (hp : P (addGas k evm))
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    s.error ≠ none := fun hok => by
  obtain ⟨_, hR, _⟩ := low_next (R := fun _ => False)
    (h.consequence (fun _ h => h) fun _ h => h.elim .inl fun h => .inr (.inl h)) hp within hs hok
  exact hR

/-- A run that reaches a frame whose step fails ends with an error. -/
theorem error_of_stepFails {evm s : Evm fork Nat} (running : evm.running = true)
    (fails : StepFails (step fork evm)) {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    s.error ≠ none :=
  error_ne_none_of_stepFails running fails hs

/-! ## STATICCALL with any gas -/

/-- STATICCALL fails, or halts with an error, when the state lacks the code of the address. -/
theorem staticcall_fails_of_getCode_error (hfork : .berlin ≤ fork) {evm : Evm fork Nat}
    {g a i isz o osz : U256} {rest : List U256} {e : EthLib.Execution.State.StateError}
    (hst : evm.stack.val = g :: a :: i :: isz :: o :: osz :: rest)
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .error e) :
    StepFails (callStep .staticcall evm) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode ⊢
  have hab : (EvmError.state e).aborts = true := rfl
  by_cases hG : fork ≥ .glamsterdam
  · by_cases hk1 : gas <
        callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
        callValueCost fork 0#256 + (extendMemory memory.size [(i, isz), (o, osz)]).cost
    · refine .inl ⟨.outOfGas, ?_⟩
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG,
        hk1, GasMeter.gasLeft, throw, throwThe, MonadExceptOf.throw]
    · refine .inl ⟨.state e, ?_⟩
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord,
        Stack.pop, bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG,
        accessDelegation, bindDelegation, TransactionState.getAccountCode,
        recordAccountRead, hcode, Except.mapError, keepReads, hk1, GasMeter.gasLeft, hab]
  · refine .inl ⟨.state e, ?_⟩
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG, accessDelegation,
      bindDelegation, TransactionState.getAccountCode, recordAccountRead, hcode,
      Except.mapError, keepReads, hab]

/-- STATICCALL along a route, run on the frame itself, in a run that ends with no error.

The run goes on from the frame after the call.
With too deep a frame, that frame pushes 0.
Otherwise the runner ends the message with a frame that meets `callee`, and the caller resumes. -/
theorem staticcall_run {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    (meets : MeetsOk callee runChild) (hfork : .berlin ≤ fork)
    {asked to i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray} {route : Route}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xfa)
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hroute : Routes fork state calleeCode route)
    {evm s : Evm fork Nat}
    (hat : At code message pc (asked :: to :: i :: isz :: o :: osz :: rest) memory gas state
      substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ after, ((STACK_DEPTH_LIMIT < message.depth + 1 ∧ ∃ g',
        At code message (pc + 1) (0 :: rest)
          (memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy) g'
          after.state after.substate .empty after) ∨
      ∃ caller msg child, CallSends .staticcall message memory gas state substate asked to i isz
          o osz calleeCode route caller msg ∧ callee caller msg child ∧ ∃ g',
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size [(i, isz), (o, osz)]).expandBy)
            o.toNat (child.output.extract 0 (min osz.toNat child.output.size))) g'
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          child.output after) ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  have hat' := hat
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hS, hss, -⟩ := hat'
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hstep : step fork evm = callStep .staticcall evm :=
    step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
      (by simp only [hc, hpc, hbyte]; exact ofByte_of_decode rfl hbyz) instruction_staticcall
      (messageInstruction_staticcall hbyz)
  have hst' : evm.stack.val = asked :: to ::
      ((if CallKind.staticcall.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest) := hst
  have hcode' : evm.state.getCode (evm.state.getAccount (toAddressMasked to)).codeHash =
      .ok calleeCode := by rw [hS]; exact hcode
  have hroute' : Routes fork evm.state calleeCode route := by rw [hS]; exact hroute
  by_cases hgas :
      callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
      routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route +
      (extendMemory memory.size [(i, isz), (o, osz)]).cost ≤ gas
  · by_cases hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT
    · -- The message runs, and the caller resumes from the frame that ends it.
      have h := callKindRoute (kind := .staticcall) (callee := callee) (rest := rest)
        (asked := asked) (returnData := returnData) hfork hlt hbyte (ofByte_of_decode rfl hbyz)
        instruction_staticcall (messageInstruction_staticcall hbyz) hcode hroute hdepth hgas
      obtain ⟨after, ⟨caller, msg, child, hsend, hcallee, -, hafter⟩, within', hrun'⟩ :=
        HoareOn.runFrame_of_ok h meets hat within hs
      exact ⟨after, .inr ⟨caller, msg, child, hsend, hcallee, _, hafter⟩, within', hrun'⟩
    · -- One more frame is too deep, and the frame pushes 0.
      have hdeep : STACK_DEPTH_LIMIT < evm.message.depth + 1 := by rw [hm]; omega
      obtain ⟨after, hcall, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ :=
        callStep_deep_of_routes hfork hst' hcode' hroute' hdeep
          (by rw [hss, hmem, hg]; exact hgas)
      have hnext : step fork evm = .ok (.next after) := hstep.trans hcall
      rw [runFrame_of_step_eq_next hrun hnext] at hs
      refine ⟨after, .inl ⟨by omega, after.gas, a1.trans hc, a2.trans hj, a3.trans hm,
        by rw [a4, hpc], a5, by rw [a10, hmem], rfl, a6.trans hrun, a7.trans herr,
        a8.trans hout, rfl, rfl, a9⟩, _, hs⟩
  · -- The frame cannot pay the access, the route and memory.
    have fails := callStep_fails_of_routes (kind := .staticcall) hfork hst' hcode' hroute'
      (by rw [hss, hmem, hg]; omega)
    rw [← hstep] at fails
    exact absurd hok (error_of_stepFails hrun fails hs)

/-- STATICCALL to an address of any code, in a run that ends with no error.

The run goes on from the frame after the call, which pushes a flag.
Its memory has grown for both ranges, and may hold the start of an output at the output range. -/
theorem staticcall_run_any (hfork : .berlin ≤ fork)
    {asked to i isz o osz : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xfa)
    {evm s : Evm fork Nat}
    (hat : At code message pc (asked :: to :: i :: isz :: o :: osz :: rest) memory gas state
      substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    (hok : s.error = none) :
    ∃ after f M g' S' ss' rd',
      At code message (pc + 1) (f :: rest) M g' S' ss' rd' after ∧
      (M = memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy ∨
        ∃ out : ByteArray, M = memoryWrite (memoryExtend memory
          (extendMemory memory.size [(i, isz), (o, osz)]).expandBy) o.toNat
          (out.extract 0 (min osz.toNat out.size))) ∧
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s := by
  -- Along a route, the call runs as `staticcall_run` says.
  have along : ∀ {calleeCode : ByteArray} {route : Route},
      state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode →
      Routes fork state calleeCode route → ∃ after f M g' S' ss' rd',
        At code message (pc + 1) (f :: rest) M g' S' ss' rd' after ∧
        (M = memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy ∨
          ∃ out : ByteArray, M = memoryWrite (memoryExtend memory
            (extendMemory memory.size [(i, isz), (o, osz)]).expandBy) o.toNat
            (out.extract 0 (min osz.toNat out.size))) ∧
        ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
          runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok s :=
      fun hcode hroute => by
    obtain ⟨after, hcase, within', hrun⟩ := staticcall_run (callee := fun _ _ _ => True)
      (fun _ _ _ _ _ => trivial) hfork hlt hbyte hcode hroute hat within hs hok
    rcases hcase with ⟨-, g', hafter⟩ | ⟨caller, msg, child, -, -, g', hafter⟩
    · exact ⟨after, _, _, _, _, _, _, hafter, .inl rfl, within', hrun⟩
    · exact ⟨after, _, _, _, _, _, _, hafter, .inr ⟨_, rfl⟩, within', hrun⟩
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hS, hss, -⟩ := hat
  have hbyz : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hstep : step fork evm = callStep .staticcall evm :=
    step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
      (by simp only [hc, hpc, hbyte]; exact ofByte_of_decode rfl hbyz) instruction_staticcall
      (messageInstruction_staticcall hbyz)
  cases hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash with
  | error e =>
    -- The state lacks the code: the step fails.
    have fails := staticcall_fails_of_getCode_error hfork hst (by rw [hS]; exact hcode)
    rw [← hstep] at fails
    exact absurd hok (error_of_stepFails hrun fails hs)
  | ok calleeCode =>
    by_cases hdel : Fork.pectra ≤ fork ∧ ∃ d, delegatedAddress calleeCode = some d
    · obtain ⟨hp, d, hd⟩ := hdel
      cases hcd : state.getCode (state.getAccount d).codeHash with
      | error e =>
        -- The state lacks the code of the delegate: the step fails.
        have hst' : evm.stack.val = asked :: to ::
            ((if CallKind.staticcall.sendsValue then [0] else []) ++
              i :: isz :: o :: osz :: rest) := hst
        have fails := callStep_fails_of_missing hst' (by rw [hS]; exact hcode) hp hd
          (by rw [hS]; exact hcd)
        rw [← hstep] at fails
        exact absurd hok (error_of_stepFails hrun fails hs)
      | ok c' => exact along (route := some (d, c')) hcode ⟨hp, hd, hcd⟩
    · refine along (route := none) hcode fun hp => ?_
      cases hd : delegatedAddress calleeCode with
      | none => rfl
      | some d => exact absurd ⟨hp, d, hd⟩ hdel

end Loop

/-! ## The ends of a call -/

/-- What the EIP's add function `add` asks of the frame `ended` that ends a call, any gas.

- With no error: the EIP accepts, and the frame returns nothing, writes the queue and logs.
- With an error: the state reads as at the start; the consumers of the frame drop its logs. -/
def AddSafe (add : Option ((U256 → U256) × ByteArray)) (message : Message fork)
    (state : TransactionState) (substate : Substate) {Meter : Type} [GasMeter Meter]
    (ended : Evm fork Meter) : Prop :=
  (ended.error = none →
    match add with
    | some (store, data) =>
      ended.output = .empty ∧ WritesStorage message.currentTarget store state ended.state ∧
        ended.substate.logs = substate.logs.push
          { address := message.currentTarget, topics := [], data := data }
    | none => False) ∧
  (ended.error ≠ none → TransactionState.ReadsAs ended.state state)

/-- The add function of the validator contract on a message. -/
abbrev addV (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- The add function of the builder contract on a message. -/
abbrev addB (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- From Paris, a message to code ends as the run of its frame, rolled back on an error.

With no value, the frame starts from the state and the substate of the message.

That holds for any lawful meter of gas. -/
theorem processMessage_frame {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .paris ≤ fork) (hself : precompileAddress fork message = none)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ∃ S ss stopped, ∃ within : GasMeter.gasHeld meter ≤ message.gas,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss meter) within = .ok stopped ∧
      ended.val = rollbackOnError state stopped ∧
        (message.value = 0 → S = state ∧ ss = substate) := by
  -- The run of the frame gives the end of the message.
  have ended_of : ∀ {S ss}, (processMessage fork message state substate meter held).map
      Subtype.val = (runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message S ss meter) held).map
          (rollbackOnError state) → (message.value = 0 → S = state ∧ ss = substate) →
      ∃ S ss stopped, ∃ within : GasMeter.gasHeld meter ≤ message.gas,
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message S ss meter) within = .ok stopped ∧
        ended.val = rollbackOnError state stopped ∧
          (message.value = 0 → S = state ∧ ss = substate) := by
    intro S ss hmap hval
    rw [hrun] at hmap
    revert hmap
    cases hr : runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message S ss meter) held with
    | error e => intro hmap; cases hmap
    | ok stopped =>
      intro hmap
      exact ⟨S, ss, stopped, held, hr, Except.ok.inj hmap, hval⟩
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · cases hmove : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value with
    | error e =>
      have hv : ¬message.value = 0#256 := transfers.2
      rw [processMessage_unfold] at hrun
      simp [Except.map, transfers, hv, bind, Except.bind, Except.mapError, hmove] at hrun
    | ok movedState =>
      exact ended_of (processMessage_map_val_value transfers hmove hself rfl)
        fun hv => absurd hv transfers.2
  · refine ended_of (processMessage_map_val transfers hself rfl) fun _ => ⟨?_, rfl⟩
    exact startState_of_paris hfork message state

/-- The frame that ends a message meets the safety of an add function, from its stopped frame.

With no error, the stopped frame does what the add function says.
With an error, the rollback gives back the state of the message.

That holds for any lawful meter of gas. -/
theorem addSafe_of_frame {add : Option ((U256 → U256) × ByteArray)} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {stopped : Evm fork Meter}
    (hrun : processMessage fork message state substate meter held = .ok ended)
    (hend : ended.val = rollbackOnError state stopped)
    (hgood : stopped.error = none →
      match add with
      | some (store, data) =>
        stopped.output = .empty ∧ WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => False) :
    AddSafe add message state substate ended.val := by
  have hb := blockState_processMessage hrun
  rw [hend] at hb ⊢
  by_cases herr : stopped.error = none
  · simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ⟨fun _ => hgood herr, fun h => absurd herr h⟩
  · have hsome : stopped.error.isSome = true := Option.isSome_iff_ne_none.mpr herr
    simp only [rollbackOnError, hsome, ite_true] at hb ⊢
    refine ⟨fun h => absurd h herr, fun _ => ?_⟩
    exact TransactionState.readsAs_restoreTxState hb

end PqRegistrationsFv
