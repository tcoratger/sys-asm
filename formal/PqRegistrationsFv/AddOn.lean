module

public import PqRegistrationsFv.Spec

/-!
# The add functions of the EIP on a message

- Each reads the chain id, the caller, the value and the input of the message.
- Each reads the storage of the contract in the state.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf)

variable {fork : Fork}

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

end PqRegistrationsFv
