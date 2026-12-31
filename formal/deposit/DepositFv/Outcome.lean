module

public import DepositFv.Spec
public import EthLib.Execution.Proofs.Evm.Call.Run
public import SystemRegistryFv.Code

/-!
# What a call of the contract is, and what it leaves

- A call that ends with no error did what the specification says of its request.
- A call that ends with an error returns nothing and changes no state.
- The verifier is a parameter, in one form for safety and in a stronger one for liveness.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork}

/-! ## The verifier -/

/-- The storages of a deposit contract at an address, and of the System Registry. -/
def storagesOf (state : TransactionState) (self : Address) : Storages where
  own := storageOf state self
  registry := storageOf state REGISTRY_ADDRESS

/-- The message of a call with no value from a frame to a code, with its input. -/
structure Sent (message : Message fork) (kind : CallKind) (dest : Address)
    (calleeCode input : ByteArray) (msg : Message fork) : Prop where
  /-- The sender is the account that runs the code. -/
  caller : msg.caller = message.currentTarget
  /-- The message runs at the account called. -/
  currentTarget : msg.currentTarget = dest
  /-- It is a call, no creation. -/
  target : msg.target = some dest
  /-- The code is at the account called. -/
  codeAddress : msg.codeAddress = some dest
  /-- The message runs the code of that account. -/
  code : msg.code = calleeCode
  /-- The input comes from memory. -/
  calldata : msg.calldata = input
  /-- The message has no value. -/
  value : msg.value = 0
  /-- The message is one call deeper than the frame. -/
  depth : msg.depth = message.depth + 1
  /-- It is static for STATICCALL, or when the frame is. -/
  isStatic : msg.isStatic = (kind == .staticcall || message.isStatic)
  /-- The block stays. -/
  blockEnv : msg.blockEnv = message.blockEnv
  /-- The transaction stays. -/
  txEnv : msg.txEnv = message.txEnv

/-- No precompile answers at an address, even one that a simulation moved there. -/
def NoPrecompileAt (message : Message fork) (address : Address) : Prop :=
  ∀ moved, message.txEnv.precompiles address = some moved →
    Precompiles.isPrecompile fork moved.toU256.toNat = false

/-- **The verifier accepts a calldata, in a static call from the deposit contract.**

The call runs the code of the verifier with some gas, less than the contract was given.

No precompile answers in its place.

It starts from the storages, accounts and codes of `state`, or from those after one more count.

The role of that count is left open, and so is transient storage.

It ends with no error, and its output is the word 1. -/
def VerifierAccepts (M : Type) [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (state : TransactionState) (verifierCode input : ByteArray) : Prop :=
  ∃ (call : Message fork) (before : TransactionState) (substate : Substate) (meter : M)
    (held : GasMeter.gasHeld meter ≤ call.gas) (ended : _),
    Sent message .staticcall VERIFIER_ADDRESS verifierCode input call ∧
      -- The contract has paid some gas before this call.
      call.gas < message.gas ∧
      precompileAddress fork call = none ∧
      -- A payment is counted before this call, and a reservation has no count.
      (∃ stored : Storages, (stored = storagesOf state message.currentTarget ∨
          ∃ role, stored = (storagesOf state message.currentTarget).count role) ∧
        WritesStorage message.currentTarget stored.own state before) ∧
      processMessage fork call before substate meter held = .ok ended ∧ ended.val.error = none ∧
      -- RETURNDATASIZE counts the output as a word, so 32 is modulo `2^256`.
      BitVec.ofNat 256 ended.val.output.size = 32 ∧ ended.val.output.extract 0 32 = wordBytes 1

/-- **The verifier accepts a calldata within `limit` gas**, in any static call that has that gas.

It is an assumption on the code of the verifier, which this package does not prove.

It holds at any depth and from any state, so it suits a verifier that makes no call. -/
def VerifierAnswers (M : Type) [GasMeter M] [LawfulGasMeter M] (fork : Fork)
    (verifierCode : ByteArray) (limit : Nat) (input : ByteArray) : Prop :=
  ∀ (call : Message fork) (before : TransactionState) (substate : Substate) (meter : M)
    (held : GasMeter.gasHeld meter ≤ call.gas),
    call.code = verifierCode → call.target.isSome = true → call.calldata = input →
    call.value = 0 → call.isStatic = true → precompileAddress fork call = none →
    call.gas < 2 ^ 256 → limit ≤ GasMeter.gasLeft meter →
    ∃ ended, processMessage fork call before substate meter held = .ok ended ∧
      ended.val.error = none ∧ ended.val.output = wordBytes 1 ∧
      -- It uses at most `limit` gas.
      GasMeter.gasLeft meter ≤ GasMeter.gasLeft ended.val.gas + limit

/-! ## A call -/

/-- The chain ID as the word that CHAINID pushes. -/
def chainIdWord (message : Message fork) : U256 :=
  BitVec.ofNat 256 message.blockEnv.chainId.toNat

/-- What the specification reads of a message, for given answers of the verifier. -/
def contextOf (message : Message fork) (verified : ByteArray → Prop) : CallContext where
  verified := verified
  chainId := chainIdWord message
  value := message.value
  caller := message.caller
  self := message.currentTarget

/-- The state after holds two storages, and keeps every other storage, account and code. -/
structure Leaves (contract : Address) (storages : Storages) (before after : TransactionState) :
    Prop where
  /-- The storage of the deposit contract. -/
  own : storageOf after contract = storages.own
  /-- The storage of the System Registry. -/
  registry : storageOf after REGISTRY_ADDRESS = storages.registry
  /-- Every other storage stays. -/
  others : ∀ other key, other ≠ contract → other ≠ REGISTRY_ADDRESS →
    after.getStorage other key = before.getStorage other key
  /-- Every account stays, with its balance. -/
  accounts : ∀ other, after.getAccountOptional other = before.getAccountOptional other
  /-- Every code stays. -/
  codes : ∀ codeHash, after.getCode codeHash = before.getCode codeHash

/-- **What an accepted request is, and what it leaves.**

The state `entry` and the substate `entrySubstate` are those after the value reached the contract.

In a DELEGATECALL or a CALLCODE no ether moves, and the storage and the log are the caller's. -/
structure Fulfilled {M : Type} [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (entry : TransactionState) (entrySubstate : Substate) (verifierCode : ByteArray)
    (request : Request) (ended : Evm fork M) : Prop where
  /-- The input encodes the request. -/
  decoded : decode message.calldata = some request
  /-- The contract accepts it. -/
  accepted : request.Accepted (contextOf message (VerifierAccepts M message entry verifierCode))
    (storagesOf entry message.currentTarget)
  /-- A static call can only read the capacity. -/
  writable : request.writes = true → message.isStatic = false
  /-- It returns the output of the request. -/
  output : ended.output = request.output (storagesOf entry message.currentTarget)
  /-- After the payment, it adds the log of the request, with no topic, or no log. -/
  logs : ended.substate.logs = entrySubstate.logs ++ (request.log.toArray.map fun data =>
    { address := message.currentTarget, topics := [], data := data })
  /-- It writes the two storages. Transient storage, refunds, accesses and deletions are open. -/
  state : Leaves message.currentTarget
    (request.after (chainIdWord message) (storagesOf entry message.currentTarget)) entry ended.state

/-- What a call with an error leaves: no output, and the state that it was sent from.

It says nothing of the logs, which the caller of a failed frame drops. -/
def FailsClean {M : Type} [GasMeter M] (state : TransactionState) (ended : Evm fork M) : Prop :=
  ended.error ≠ none → ended.output = .empty ∧ TransactionState.ReadsAs ended.state state

/-- **A call is safe**: it fulfils the request of its input, or it changes nothing. -/
def Safe {M : Type} [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (state : TransactionState) (substate : Substate) (verifierCode : ByteArray)
    (ended : Evm fork M) : Prop :=
  (ended.error = none → ∃ entry entrySubstate request,
    Entered fork message state substate entry entrySubstate ∧
      Fulfilled message entry entrySubstate verifierCode request ended) ∧
    FailsClean state ended

/-- **The verifier and the registry are where the contract calls them.** -/
structure Installed (message : Message fork) (state : TransactionState)
    (verifierCode : ByteArray) : Prop where
  /-- The code at the verifier, which is empty for an account with none. -/
  verifier : state.getCode (state.getAccount VERIFIER_ADDRESS).codeHash = .ok verifierCode
  /-- That code is no delegation. -/
  plain : delegatedAddress verifierCode = none
  /-- No precompile answers at the verifier. -/
  verifierFree : NoPrecompileAt message VERIFIER_ADDRESS
  /-- The registry holds the code of the System Registry. -/
  registry : state.getCode (state.getAccount REGISTRY_ADDRESS).codeHash = .ok SystemRegistryFv.CODE
  /-- No precompile answers at the registry. -/
  registryFree : NoPrecompileAt message REGISTRY_ADDRESS
  /-- The registry is not the deposit contract. -/
  apart : REGISTRY_ADDRESS ≠ message.currentTarget

end DepositFv
