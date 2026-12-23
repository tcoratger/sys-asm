module

public import PqRegistrationsFv.Constructor
public import PqRegistrationsFv.Spec
public import EthLib.Execution.Proofs.Evm.Logic.Deposit
public import EthLib.Execution.Evm.Call.ContractAddress
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
import EthLib.Execution.Proofs.State.Tracker

/-!
# The deployment of the two registration contracts

- A creation that runs either initcode with no value and enough gas deploys the runtime code.
- The forks are Shapella up to Glamsterdam, where the deposit pays 200 gas a byte.
- With the salt of EIP-8483, the CREATE2 address of the factory of EIP-7997 is the EIP-8483 address.
- The factory's own run up to its CREATE2 is not covered.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open GasCosts (CODE_DEPOSIT_PER_BYTE)

/-- The address of the deterministic CREATE2 factory, `0x4e59b44847b379578588920cA78FbF26c0B4956C`.

It is the address of the factory in [EIP-7997][eip-7997].

[eip-7997]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7997.md#specification -/
def FACTORY_ADDRESS : Address :=
  Address.ofNat 0x4e59b44847b379578588920cA78FbF26c0B4956C

variable {fork : Fork}

/-- A creation always prepares the account at its address. -/
theorem prepareCreation_isOk (state : TransactionState) (address : Address) :
    ∃ prepared, prepareCreation fork state address = .ok prepared := by
  unfold prepareCreation
  split
  · obtain ⟨prepared, h⟩ := TransactionState.modifyState_isOk (fork := fork)
      (tx := (state.destroyStorage address).markAccountCreated address) (address := address)
      (f := fun account => .ok { account with nonce := account.nonce + 1 }) rfl
    exact ⟨prepared, by unfold TransactionState.incrementNonce; dsimp only; rw [h]; rfl⟩
  · exact ⟨_, rfl⟩

namespace Validator

/-- The salt of the validator contract in EIP-8483: 79058036. -/
def SALT : U256 := 79058036

/-- The gas of the creation: 139 for the initcode, then 200 for each of the 547 bytes deposited.

So 109539 in all.
The CREATE2 that sends the creation pays its own costs in its own frame.
They are 32000, 8 a word of initcode and the memory, and it keeps a 64th of the rest. -/
def DEPLOY_GAS : Nat := INITCODE_GAS + CODE_SIZE * CODE_DEPOSIT_PER_BYTE

/-- **The validator contract sits at its EIP-8483 address.**

It is the CREATE2 address of the factory, with the salt of EIP-8483 and the initcode. -/
theorem create2Address_eq :
    create2Address FACTORY_ADDRESS SALT INITCODE =
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
  decide +kernel

/-- The runtime code is not the empty code, as its hash is not the hash of no bytes. -/
theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  decide +kernel

/-- **A creation of the validator contract.**

From Shapella to before Glamsterdam, a creation that runs the initcode with no value and enough gas
ends with no error.
The new account then holds the runtime code, and the creation keeps the substate. -/
theorem processCreateMessage_eq (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0)
    -- It has the gas of the initcode and of the deposit.
    (hgas : DEPLOY_GAS ≤ message.gas) :
    -- The creation prepares the account, and sets the runtime code as its code.
    ∃ prepared deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      prepared.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      -- It ends with no error, the gas left past the creation, that state and the same substate.
      ended.val.error = none ∧ ended.val.gas = message.gas - DEPLOY_GAS ∧
      ended.val.state = deployed ∧ ended.val.substate = substate := by
  simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE] at hgas
  -- From Paris, the creation starts from the prepared state, with no touch.
  have hparis : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have hstart : startState fork message prepared = prepared := by
    simp only [startState, hparis, ite_false]
  -- No value moves, and a creation calls no precompile.
  have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) := fun h => h.2 hv
  have noPrecompile : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  -- The initcode returns the runtime code.
  obtain ⟨stopped, hrun, hr, herr, hout, hg, hs, hss⟩ :=
    (initcode_returns_code hfork hv (gas := message.gas)
      (state := startState fork message prepared) (substate := substate) (returnData := .empty)
      (by unfold INITCODE_GAS; omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  rw [hstart] at hs
  have hmsg : stopped.message = message := message_runFrame hrun
  -- The message ends with that frame, which has no error, so no rollback.
  have hran := processMessage_map_val noValue noPrecompile hrun
  have hkeep : rollbackOnError prepared stopped = stopped := by
    simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
  change _ = Except.ok (rollbackOnError prepared stopped) at hran
  rw [hkeep] at hran
  obtain ⟨ran, hran, hval⟩ : ∃ ran,
      processMessage (Meter := Nat) fork message prepared substate = .ok ran ∧
        ran.val = stopped := by
    revert hran
    cases processMessage (Meter := Nat) fork message prepared substate with
    | error e => intro h; cases h
    | ok ran => intro h; exact ⟨ran, rfl, Except.ok.inj h⟩
  -- The runtime code has 547 bytes, and does not start with `0xEF`.
  have hsize : CODE.size = 547 := NatCode.size_ofNat _ _
  have hfirst : CODE[0]? ≠ some 0xef := by decide +kernel
  -- So the deposit sets it as the code of the new account.
  obtain ⟨deployed, hset, hdep⟩ := depositCode_of_ok (snapshot := state)
    (Nat.le_trans (by decide) hfork) hglam herr (fun _ => by rw [hout]; exact hfirst)
    (by rw [hout, hsize]; decide)
    (by rw [hout, hsize, hg]; simp only [INITCODE_GAS, CODE_DEPOSIT_PER_BYTE]; omega)
  rw [hmsg, hout, hs] at hset
  rw [← hval] at hdep
  -- The creation ends with the frame of the deposit.
  refine ⟨prepared, deployed, ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩, hprep,
    hset, processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, ?_, ?_, ?_, ?_⟩
  · show ran.val.error = none
    rw [hval]; exact herr
  · simp only [hval, hout, hsize, hg, INITCODE_GAS, DEPLOY_GAS, CODE_SIZE]
    omega
  · rfl
  · show ran.val.substate = substate
    rw [hval]; exact hss

/-- **The validator contract is deployed.**

From Shapella to before Glamsterdam, a creation that runs the initcode with no value and enough gas
ends with no error, and its new account holds exactly the runtime code. -/
theorem processCreateMessage_getAccountCode (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE := by
  obtain ⟨_, deployed, ended, _, hset, hrun, herr, _, hstate, _⟩ :=
    processCreateMessage_eq hfork hglam hcode hcodeAddress hv hgas
  refine ⟨ended, hrun, herr, ?_⟩
  rw [hstate, TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The validator contract is deployed at its EIP-8483 address.**

A creation as above, at the CREATE2 address of the factory with the salt of EIP-8483, deploys the
runtime code there. -/
theorem processCreateMessage_predeploy (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hgas : DEPLOY_GAS ≤ message.gas)
    -- Its address is the CREATE2 address of the factory, with the salt and the initcode.
    (htarget : message.currentTarget = create2Address FACTORY_ADDRESS SALT INITCODE) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  rw [← create2Address_eq, ← htarget]
  exact processCreateMessage_getAccountCode hfork hglam hcode hcodeAddress hv hgas

end Validator

namespace Builder

/-- The salt of the builder contract in EIP-8483: 58387999. -/
def SALT : U256 := 58387999

/-- The gas of the creation: 121 for the initcode, then 200 for each of the 477 bytes deposited.

So 95521 in all.
The CREATE2 that sends the creation pays its own costs in its own frame.
They are 32000, 8 a word of initcode and the memory, and it keeps a 64th of the rest. -/
def DEPLOY_GAS : Nat := INITCODE_GAS + CODE_SIZE * CODE_DEPOSIT_PER_BYTE

/-- **The builder contract sits at its EIP-8483 address.**

It is the CREATE2 address of the factory, with the salt of EIP-8483 and the initcode. -/
theorem create2Address_eq :
    create2Address FACTORY_ADDRESS SALT INITCODE =
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
  decide +kernel

/-- The runtime code is not the empty code, as its hash is not the hash of no bytes. -/
theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  decide +kernel

/-- **A creation of the builder contract.**

From Shapella to before Glamsterdam, a creation that runs the initcode with no value and enough gas
ends with no error.
The new account then holds the runtime code, and the creation keeps the substate. -/
theorem processCreateMessage_eq (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0)
    -- It has the gas of the initcode and of the deposit.
    (hgas : DEPLOY_GAS ≤ message.gas) :
    -- The creation prepares the account, and sets the runtime code as its code.
    ∃ prepared deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      prepared.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      -- It ends with no error, the gas left past the creation, that state and the same substate.
      ended.val.error = none ∧ ended.val.gas = message.gas - DEPLOY_GAS ∧
      ended.val.state = deployed ∧ ended.val.substate = substate := by
  simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE] at hgas
  -- From Paris, the creation starts from the prepared state, with no touch.
  have hparis : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have hstart : startState fork message prepared = prepared := by
    simp only [startState, hparis, ite_false]
  -- No value moves, and a creation calls no precompile.
  have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) := fun h => h.2 hv
  have noPrecompile : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  -- The initcode returns the runtime code.
  obtain ⟨stopped, hrun, hr, herr, hout, hg, hs, hss⟩ :=
    (initcode_returns_code hfork hv (gas := message.gas)
      (state := startState fork message prepared) (substate := substate) (returnData := .empty)
      (by unfold INITCODE_GAS; omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  rw [hstart] at hs
  have hmsg : stopped.message = message := message_runFrame hrun
  -- The message ends with that frame, which has no error, so no rollback.
  have hran := processMessage_map_val noValue noPrecompile hrun
  have hkeep : rollbackOnError prepared stopped = stopped := by
    simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false]
  change _ = Except.ok (rollbackOnError prepared stopped) at hran
  rw [hkeep] at hran
  obtain ⟨ran, hran, hval⟩ : ∃ ran,
      processMessage (Meter := Nat) fork message prepared substate = .ok ran ∧
        ran.val = stopped := by
    revert hran
    cases processMessage (Meter := Nat) fork message prepared substate with
    | error e => intro h; cases h
    | ok ran => intro h; exact ⟨ran, rfl, Except.ok.inj h⟩
  -- The runtime code has 477 bytes, and does not start with `0xEF`.
  have hsize : CODE.size = 477 := NatCode.size_ofNat _ _
  have hfirst : CODE[0]? ≠ some 0xef := by decide +kernel
  -- So the deposit sets it as the code of the new account.
  obtain ⟨deployed, hset, hdep⟩ := depositCode_of_ok (snapshot := state)
    (Nat.le_trans (by decide) hfork) hglam herr (fun _ => by rw [hout]; exact hfirst)
    (by rw [hout, hsize]; decide)
    (by rw [hout, hsize, hg]; simp only [INITCODE_GAS, CODE_DEPOSIT_PER_BYTE]; omega)
  rw [hmsg, hout, hs] at hset
  rw [← hval] at hdep
  -- The creation ends with the frame of the deposit.
  refine ⟨prepared, deployed, ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩, hprep,
    hset, processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, ?_, ?_, ?_, ?_⟩
  · show ran.val.error = none
    rw [hval]; exact herr
  · simp only [hval, hout, hsize, hg, INITCODE_GAS, DEPLOY_GAS, CODE_SIZE]
    omega
  · rfl
  · show ran.val.substate = substate
    rw [hval]; exact hss

/-- **The builder contract is deployed.**

From Shapella to before Glamsterdam, a creation that runs the initcode with no value and enough gas
ends with no error, and its new account holds exactly the runtime code. -/
theorem processCreateMessage_getAccountCode (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE := by
  obtain ⟨_, deployed, ended, _, hset, hrun, herr, _, hstate, _⟩ :=
    processCreateMessage_eq hfork hglam hcode hcodeAddress hv hgas
  refine ⟨ended, hrun, herr, ?_⟩
  rw [hstate, TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The builder contract is deployed at its EIP-8483 address.**

A creation as above, at the CREATE2 address of the factory with the salt of EIP-8483, deploys the
runtime code there. -/
theorem processCreateMessage_predeploy (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hgas : DEPLOY_GAS ≤ message.gas)
    -- Its address is the CREATE2 address of the factory, with the salt and the initcode.
    (htarget : message.currentTarget = create2Address FACTORY_ADDRESS SALT INITCODE) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  rw [← create2Address_eq, ← htarget]
  exact processCreateMessage_getAccountCode hfork hglam hcode hcodeAddress hv hgas

end Builder

end PqRegistrationsFv
