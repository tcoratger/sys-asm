module

public import PqRegistrationsFv.Verifier
public import PqRegistrationsFv.CodeScan
public import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# What the contracts assume of the leanXMSS verifier, with any gas

- The assumption of `Verifier.lean` bounds the gas of the call; this one leaves it open.
- A frame of the verifier code that ends with no error answers the verdict and writes nothing.
- The assumption on the code gives the assumption on the frames that end its messages.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## The verifier -/

/-- The word that the verifier answers to `calldata`: 1 when the verdict accepts, 0 otherwise. -/
abbrev answerWord (verdict : ByteArray → Bool) (calldata : ByteArray) : U256 :=
  if verdict calldata then 1 else 0

/-- A call that the contracts make to the verifier, with any gas.

It carries no value, and the ABI calldata of `verify`. -/
def VerifierCallAnyGas (message : Message fork) (_ : TransactionState) (_ : Substate) : Prop :=
  message.value = 0 ∧ ∃ pk signed sig : ByteArray,
    pk.size = 40 ∧ signed.size = 40 ∧ sig.size = 2264 ∧
      message.calldata = verifyCalldata pk signed sig

/-- The assumption on the frame that ends a message of the verifier code, for any meter.

With no error, the frame returns the answer and keeps the state and the substate. -/
def VerifiesAny (verdict : ByteArray → Bool) {Meter : Type} [GasMeter Meter]
    (caller : Evm fork Meter) (message : Message fork) (child : Evm fork Meter) : Prop :=
  message.code = Verifier.CODE → message.target.isSome →
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
    precompileAddress fork message = none →
    VerifierCallAnyGas message caller.state caller.substate.child →
    child.error = none →
      child.output = wordBytes (answerWord verdict message.calldata) ∧
        child.state = caller.state ∧ child.substate = caller.substate.child

/-- The assumption on the verifier code alone: a run that ends with no error answers.

It holds for any lawful meter, any gas, any bound and any runner of messages.
The verifier sends no message, so the runner plays no part. -/
def VerifierSound (fork : Fork) (verdict : ByteArray → Bool) : Prop :=
  ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter) (bound : Nat)
    (runChild : MessageRunner fork Meter bound) (within : GasMeter.gasHeld meter ≤ bound)
    (stopped : Evm fork Meter),
    message.code = Verifier.CODE → VerifierCallAnyGas message state substate →
    runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message state substate meter) within = .ok stopped →
    stopped.error = none →
      stopped.output = wordBytes (answerWord verdict message.calldata) ∧
        stopped.state = state ∧ stopped.substate = substate

/-- The run of the verifier code never aborts, for any lawful meter and any gas. -/
def VerifierNoAbort (fork : Fork) : Prop :=
  ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter) (bound : Nat)
    (runChild : MessageRunner fork Meter bound) (within : GasMeter.gasHeld meter ≤ bound)
    (e : EvmError),
    message.code = Verifier.CODE → VerifierCallAnyGas message state substate →
    runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message state substate meter) within ≠ .error e

/-! ## The assumption from the code of the verifier -/

/-- The obligation on the proof of the verifier, over steps monotone in gas, from some gas `B` on.

The steps reach a stopped frame that answers when it has no error, or a stuck frame. -/
def VerifierSpecG (fork : Fork) (verdict : ByteArray → Bool) (B : Nat) : Prop :=
  ∀ (message : Message fork) (state : TransactionState) (substate : Substate),
    message.code = Verifier.CODE → VerifierCallAnyGas message state substate → ∀ g, B ≤ g →
      HoareG fork (At Verifier.CODE message 0 [] .empty g state substate .empty)
        fun z => (z.running = false ∧ (z.error = none →
          z.output = wordBytes (answerWord verdict message.calldata) ∧
            z.state = state ∧ z.substate = substate)) ∨ Stuck z

/-- The code of the verifier passes the check of the state gas meter. -/
theorem supportedCode_verifier : SupportedCode Verifier.CODE = true := by
  -- The check reads the opcodes on the number of the code.
  simp only [SupportedCode, Verifier.CODE, CodeScan.opcodePositions_ofNat,
    NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- From the obligation over steps monotone in gas, the assumption on the code holds. -/
theorem verifierSound_of_specG {verdict : ByteArray → Bool} {B : Nat}
    (hspec : VerifierSpecG fork verdict B) : VerifierSound fork verdict := by
  intro Meter _ _ message state substate meter bound runChild within stopped hcode hcall hrun hok
  obtain ⟨-, h⟩ := runFrame_of_hoareG (B := B)
    (Q := fun st out ss => out = wordBytes (answerWord verdict message.calldata) ∧
      st = state ∧ ss = substate)
    within supportedCode_verifier hcode
    (fun g hg => (hspec message state substate hcode hcall g hg).consequence (fun _ h => h)
      fun z hz => hz.imp (fun ⟨hs, hq⟩ => ⟨hs, hq⟩) id) hrun hok
  exact h

/-- From Paris, a message starts from the state of its caller. -/
theorem startState_of_paris (hfork : .paris ≤ fork) (message : Message fork)
    (state : TransactionState) : startState fork message state = state := by
  exact ite_eq_right fun h => absurd hfork (Nat.not_le.mpr h)

/-- The assumption on the verifier code gives the assumption on the frames that end its messages.

It holds for every lawful meter and every bound. -/
theorem meets_verifiesAny {verdict : ByteArray → Bool} (hfork : .shapella ≤ fork)
    (hV : VerifierSound fork verdict) {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (bound : Nat) :
    Meets (VerifiesAny verdict) (processRunner (Meter := Meter) fork bound) := by
  refine ⟨fun caller message _ ended ran hcode htarget noValue noPrecompile hcall hok => ?_,
    (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  have hstart := startState_of_paris (Nat.le_trans (by decide) hfork) message caller.state
  cases hrun : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas)
      (startFrame message (startState fork message caller.state) caller.substate.child
        (GasMeter.start (Meter := Meter) message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) with
  | error e =>
    have h := processMessage_map_val (state := caller.state) noValue noPrecompile hrun
    rw [ran] at h
    cases h
  | ok stopped =>
    have h := processMessage_map_val (state := caller.state) noValue noPrecompile hrun
    rw [ran] at h
    have he : ended.val = rollbackOnError caller.state stopped := Except.ok.inj h
    have hok' : stopped.error = none := by
      rw [he] at hok
      unfold rollbackOnError at hok
      split at hok
      · rename_i hs
        simp only at hok
        rw [hok] at hs
        cases hs
      · exact hok
    rw [hstart] at hrun
    obtain ⟨ho, hs, hss⟩ := hV message caller.state caller.substate.child _ _ _ _ stopped hcode
      hcall hrun hok'
    rw [he]
    unfold rollbackOnError
    simp only [hok', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ho, hs, hss⟩

/-! ## The environment -/

/-- The code at the verifier address: the verifier with its verdict, or no code.

No code accepts no proof. -/
def VerifierAt (state : TransactionState) (verdict effective : ByteArray → Bool) : Prop :=
  (state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok Verifier.CODE ∧
      effective = verdict) ∨
    (state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty ∧
      effective = fun _ => false)

/-- The transaction maps the verifier address to no precompile of the fork. -/
def NoPrecompileAtVerifier (message : Message fork) : Prop :=
  ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
    Precompiles.isPrecompile fork address.toU256.toNat = false

/-- A real block keeps each address its own precompile, and the verifier address is none. -/
theorem noPrecompileAtVerifier_of_some {message : Message fork}
    (h : message.txEnv.precompiles = some) : NoPrecompileAtVerifier message := by
  intro address ha
  rw [h] at ha
  cases ha
  have hnone : Precompiles.addedAt LEANXMSS_VERIFIER_ADDRESS.toU256.toNat = none := by
    decide +kernel
  simp [Precompiles.isPrecompile, hnone]

end PqRegistrationsFv
