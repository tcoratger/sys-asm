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
