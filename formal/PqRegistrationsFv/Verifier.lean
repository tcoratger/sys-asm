module

public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.Code
public import EthLib.Execution.Proofs.Evm.Logic.Callee

/-!
# What the contracts assume of the leanXMSS verifier

- Both contracts call the verifier at `LEANXMSS_VERIFIER_ADDRESS` with `STATICCALL`.
- The proofs take, as an assumption on that call, what the verifier answers.
- The proof of lean-xmss shows that the vendored verifier meets this assumption.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork)
open EthLib.Execution.Evm (Message Evm Substate wordBytes precompileAddress)
open EthLib.Execution.Evm.Logic (RunsAs RunsAsUpToGas)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The gas that the verifier needs at most: 19,847.

It is the bound that the proof of the verifier in lean-xmss proves. -/
def VERIFIER_GAS : Nat := 19847

/-- A call that the contracts make to the verifier.

It carries no value, has at least the gas of the verifier, and the ABI calldata of `verify`.

The verifier reverts on a value, so the calls that the assumption covers carry none.

The key and the message have 40 bytes, and the signature 2,264. -/
def VerifierCall (message : Message fork) (_ : TransactionState) (_ : Substate) : Prop :=
  message.value = 0 ∧ VERIFIER_GAS ≤ message.gas ∧ ∃ pk signed sig : ByteArray,
    pk.size = 40 ∧ signed.size = 40 ∧ sig.size = 2264 ∧
      message.calldata = verifyCalldata pk signed sig

/-- How the verifier ends such a call, given its answer `verdict` to the calldata.

It returns the word 1 when the verdict holds, and the word 0 otherwise.

It keeps the state and the substate, and uses at most the gas of the verifier. -/
def VerifierAnswers (verdict : ByteArray → Bool) (message : Message fork)
    (state : TransactionState) (substate : Substate) (stopped : Evm fork Nat) : Prop :=
  stopped.error = none ∧ stopped.output = wordBytes (if verdict message.calldata then 1 else 0) ∧
    stopped.state = state ∧ stopped.substate = substate ∧ message.gas - VERIFIER_GAS ≤ stopped.gas

/-- The assumption on the calls to the verifier code: each one ends as `verdict` says. -/
abbrev Verifies (verdict : ByteArray → Bool) :
    Evm fork Nat → Message fork → Evm fork Nat → Prop :=
  RunsAs Verifier.CODE VerifierCall (VerifierAnswers verdict)

/-- The assumption on the calls to the verifier code, up to gas.

Each one ends as `verdict` says, for a message that differs at most in its gas.

The frame that ends it holds at least the gas of the stopped frame, up to the gas of the call. -/
abbrev VerifiesUpToGas (verdict : ByteArray → Bool) :
    Evm fork Nat → Message fork → Evm fork Nat → Prop :=
  RunsAsUpToGas Verifier.CODE VerifierCall (VerifierAnswers verdict)

/-- A call that ends as the assumption on the verifier says ends so up to gas. -/
theorem Verifies.upToGas {verdict : ByteArray → Bool} {caller : Evm fork Nat}
    {message : Message fork} {child : Evm fork Nat} (h : Verifies verdict caller message child) :
    VerifiesUpToGas verdict caller message child :=
  EthLib.Execution.Evm.Logic.RunsAs.upToGas h

/-- A message of the verifier code that the assumption on the verifier covers.

It has a target, moves no value, runs no precompile, and is a call of the contracts. -/
def VerifierMessage (caller : Evm fork Nat) (message : Message fork) : Prop :=
  message.code = Verifier.CODE ∧ message.target.isSome = true ∧
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
    precompileAddress fork message = none ∧
    VerifierCall message caller.state caller.substate.child

end PqRegistrationsFv
