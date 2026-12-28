module

public import PqRegistrationsFv.Constructor
public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.CodeScan
public import EthLib.Execution.Proofs.Evm.Logic.Deposit
public import EthLib.Execution.Proofs.Evm.Call.Run
public import EthLib.Execution.Evm.Call.ContractAddress
public import EthLib.Execution.Proofs.Evm.Eip7997Factory
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
import EthLib.Execution.Proofs.State.Tracker

/-!
# The deployment of the two registration contracts

- A creation that runs either initcode with enough gas deploys the runtime code.
- The initcode checks no value, so that holds for any value that can move.
- The forks are Shapella to before Glamsterdam, where the deposit pays 200 gas a byte.
- With the salt of EIP-8483, the CREATE2 address of the factory of EIP-7997 is the EIP-8483 address.
- A call to that factory with the salt and either initcode deploys the runtime code there.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH MAX_NONCE)
open EthLib.Execution.Evm.DeterministicFactory
  (FACTORY_ADDRESS runFrame_deploys gasBeforeCreate2 create2Price gasToReturn)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open GasCosts (CODE_DEPOSIT_PER_BYTE)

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

/-- The assumption that the value of a creation, if it transfers one, can move to the new account.

A real creation meets it: its sender checks the balance, and an overflow needs `2^256` wei. -/
def CreationValueMoves (message : Message fork) (state : TransactionState) : Prop :=
  ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
    message.shouldTransferValue = true ∧ message.value ≠ 0 →
    ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
      .ok moved

/-- A creation with no value has none to move. -/
theorem creationValueMoves_of_value_eq_zero {message : Message fork} (hv : message.value = 0)
    (state : TransactionState) : CreationValueMoves message state :=
  fun _ _ transfers => absurd hv transfers.2

/-- **The message of a creation ends as its frame does.**

From Paris, that holds under any lawful meter, when the frame ends with no error.
The frame starts once the value, if any, has moved and has its log. -/
theorem processMessage_of_creation_runFrame {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .paris ≤ fork) {message : Message fork} {state prepared : TransactionState}
    {substate : Substate} (hcodeAddress : message.codeAddress = none)
    -- The creation prepares its account, and its value can move there.
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared)
    (hmove : CreationValueMoves message state) :
    -- The frame enters the state `funded` with the substate `started`.
    ∃ funded started, Entered fork message prepared substate funded started ∧
      -- A frame that runs from there and ends with no error ends the message.
      ∀ stopped : Evm fork Meter, runFrame (step fork) (step_decreases fork) message.gas
          (processRunner fork message.gas)
          (startFrame message funded started (GasMeter.start message.gas message.reservoir))
          (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped →
        stopped.error = none →
        ∃ ran, processMessage (Meter := Meter) fork message prepared substate = .ok ran ∧
          ran.val = stopped := by
  -- From Paris, the creation starts from the prepared state, with no touch.
  have hparis : ¬fork < .paris := Nat.not_lt.mpr hfork
  have hstart : startState fork message prepared = prepared := by
    simp only [startState, hparis, ite_false]
  -- A creation calls no precompile.
  have noPrecompile : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  -- A frame with no error needs no rollback, so the message ends with it.
  have finish : ∀ stopped : Evm fork Meter, stopped.error = none →
      (processMessage (Meter := Meter) fork message prepared substate).map Subtype.val =
        .ok (rollbackOnError prepared stopped) →
      ∃ ran, processMessage (Meter := Meter) fork message prepared substate = .ok ran ∧
        ran.val = stopped := by
    intro stopped herr hran
    simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false] at hran
    revert hran
    cases processMessage (Meter := Meter) fork message prepared substate with
    | error e => intro h; cases h
    | ok ran => intro h; exact ⟨ran, rfl, Except.ok.inj h⟩
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨moved, hm⟩ := hmove prepared hprep transfers
    have hm' := hstart.symm ▸ hm
    exact ⟨moved, _, .inr ⟨transfers, hm', rfl⟩, fun stopped hrun herr => finish stopped herr
      (processMessage_map_val_value transfers hm' noPrecompile hrun)⟩
  · exact ⟨prepared, substate, .inl ⟨transfers, hstart.symm, rfl⟩,
      fun stopped hrun herr => finish stopped herr
        (processMessage_map_val (result := .ok stopped) transfers noPrecompile
          (by rw [hstart]; exact hrun))⟩

namespace Validator

/-- The salt of the validator contract in EIP-8483: 2027595. -/
def SALT : U256 := 2027595

/-- The gas of the creation: 124 for the initcode, then 200 for each of the 547 bytes deposited.

So 109524 in all.
The CREATE2 that sends the creation pays its own costs in its own frame.
They are 32000, 8 a word of initcode and the memory, and it keeps a 64th of the rest. -/
def DEPLOY_GAS : Nat := INITCODE_GAS + CODE_SIZE * CODE_DEPOSIT_PER_BYTE

/-- **The validator contract sits at its EIP-8483 address.**

It is the CREATE2 address of the factory, with the salt of EIP-8483 and the initcode. -/
theorem create2Address_eq :
    create2Address FACTORY_ADDRESS SALT INITCODE =
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
  -- The hash of the initcode reads its bytes on its number.
  rw [create2Address, INITCODE, CodeScan.keccak256_ofNat]
  decide +kernel

/-- The initcode passes the opcode check, which the state gas meter needs from Glamsterdam. -/
theorem supportedCode_INITCODE : SupportedCode INITCODE = true := by
  -- The check reads the opcodes on the number of the initcode.
  simp only [SupportedCode, INITCODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The runtime code is not the empty code, as its hash is not the hash of no bytes. -/
theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  -- The hash of the code reads its bytes on its number, and the two hashes differ as arrays.
  rw [CODE, CodeScan.keccak256_ofNat]
  intro h
  exact absurd (congrArg Vector.toArray h) (by decide +kernel)

/-- **A creation of the validator contract.**

From Shapella to before Glamsterdam, a creation runs the initcode, with or without value.
With enough gas, it ends with no error, and the new account holds the runtime code.
If it transfers a value, that value has moved to the new account.
Otherwise the creation keeps the substate. -/
theorem processCreateMessage_eq (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, and its value can move.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state)
    -- It has the gas of the initcode and of the deposit.
    (hgas : DEPLOY_GAS ≤ message.gas) :
    -- The creation prepares the account, moves and logs its value, and sets the runtime code.
    ∃ prepared funded started deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      Entered fork message prepared substate funded started ∧
      funded.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      -- It ends with no error, the gas left past the creation, that state and that substate.
      ended.val.error = none ∧ ended.val.gas = message.gas - DEPLOY_GAS ∧
      ended.val.state = deployed ∧ ended.val.substate = started := by
  simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE] at hgas
  -- The frame starts from the prepared state, once the value has moved.
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  obtain ⟨funded, started, hentered, hends⟩ :=
    processMessage_of_creation_runFrame (Meter := Nat) (substate := substate)
      (Nat.le_trans (by decide) hfork) hcodeAddress hprep hmove
  -- The initcode returns the runtime code.
  obtain ⟨stopped, hrun, hr, herr, hout, hg, hs, hss⟩ :=
    (initcode_returns_code hfork (gas := message.gas) (state := funded) (substate := started)
      (returnData := .empty) (by unfold INITCODE_GAS; omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  have hmsg : stopped.message = message := message_runFrame hrun
  -- The message ends with that frame.
  obtain ⟨ran, hran, hval⟩ := hends stopped hrun herr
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
  refine ⟨prepared, funded, started, deployed,
    ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩, hprep, hentered, hset,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, ?_, ?_, ?_, ?_⟩
  · show ran.val.error = none
    rw [hval]; exact herr
  · simp only [hval, hout, hsize, hg, INITCODE_GAS, DEPLOY_GAS, CODE_SIZE]
    omega
  · rfl
  · show ran.val.substate = started
    rw [hval]; exact hss

/-- **The validator contract is deployed.**

From Shapella to before Glamsterdam, a creation runs the initcode, with or without value.
With enough gas, it ends with no error, and its new account holds exactly the runtime code. -/
theorem processCreateMessage_getAccountCode (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE := by
  obtain ⟨_, _, _, deployed, ended, _, _, hset, hrun, herr, _, hstate, _⟩ :=
    processCreateMessage_eq hfork hglam hcode hcodeAddress hmove hgas
  refine ⟨ended, hrun, herr, ?_⟩
  rw [hstate, TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The validator contract is deployed at its EIP-8483 address.**

A creation as above, at the factory's CREATE2 address for the EIP-8483 salt, deploys the code. -/
theorem processCreateMessage_predeploy (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hgas : DEPLOY_GAS ≤ message.gas)
    -- Its address is the CREATE2 address of the factory, with the salt and the initcode.
    (htarget : message.currentTarget = create2Address FACTORY_ADDRESS SALT INITCODE) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  rw [← create2Address_eq, ← htarget]
  exact processCreateMessage_getAccountCode hfork hglam hcode hcodeAddress hmove hgas

/-- The gas of a call to the factory that deploys the validator contract: 143551.

The factory pays 145 up to its CREATE2, then 32144 for it.
It passes on all but a 64th of the 111262 left, which covers the 109524 of the creation. -/
def FACTORY_GAS : Nat := 143551

/-- The call data of the factory, the salt then the initcode, has 589 bytes. -/
theorem size_calldata : (wordBytes SALT ++ INITCODE).size = 589 := by decide +kernel

/-- Its first 32 bytes are the salt. -/
theorem loadWord_calldata : loadWord (wordBytes SALT ++ INITCODE) 0 32 = SALT := by
  decide +kernel

/-- The rest is the initcode. -/
theorem extract_calldata : (wordBytes SALT ++ INITCODE).extract 32 589 = INITCODE := by
  -- The salt takes 32 bytes and the initcode 557, so the slice past the salt is the initcode.
  have hsalt : (wordBytes SALT).size = 32 := by decide +kernel
  have hinit : INITCODE.size = 557 := NatCode.size_ofNat _ _
  have h := ByteArray.extract_append_size_add (a := wordBytes SALT) (b := INITCODE) (i := 0)
    (j := INITCODE.size)
  rw [ByteArray.extract_zero_size, hsalt, hinit] at h
  exact h

/-- **The factory deploys the validator contract at its EIP-8483 address.**

From Shapella to before Glamsterdam, a call to the factory of EIP-7997 returns the EIP-8483 address.
The call carries the salt and the initcode, no value and enough gas.
The account at that address then holds exactly the runtime code. -/
theorem runFrame_factory (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The frame has enough gas.
    (hgas : FACTORY_GAS ≤ gas)
    -- The bound on the gas of messages, and a frame of the factory at its start.
    {bound : Nat} {evm : Evm fork Nat}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty gas state substate returnData
      evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The call data has the salt, then the initcode.
  have hsize : message.calldata.size = 589 := by rw [hcalldata]; exact size_calldata
  have hsalt : loadWord message.calldata 0 32 = SALT := by rw [hcalldata]; exact loadWord_calldata
  have hinitcode : message.calldata.extract 32 message.calldata.size = INITCODE := by
    rw [hsize, hcalldata]; exact extract_calldata
  -- So the gas of the factory and the bound on the initcode are those of its size.
  have hnotglam : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hglam
  have before : gasBeforeCreate2 message = 145 := by
    simp only [gasBeforeCreate2, hsize]; decide +kernel
  have price : create2Price fork message = 32144 := by
    simp only [create2Price, createBaseCost, hnotglam, hfork, hsize, ite_true, ite_false]
    decide +kernel
  have after : gasToReturn message = 44 := by
    simp only [gasToReturn, hsize]; decide +kernel
  have hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·) := by
    simp only [maxInitCodeSize, hnotglam, hfork, hsize, ite_true, ite_false]
    decide +kernel
  -- The CREATE2 address is the EIP-8483 address.
  have haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) =
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
    rw [hsalt, hinitcode]; exact create2Address_eq
  unfold FACTORY_GAS at hgas
  exact runFrame_deploys (Nat.le_trans (by decide) hfork) hglam hfactory (by omega) (by omega)
    hstatic hinit (by rw [hv, BitVec.le_def]; exact Nat.zero_le _) hnonce hdepth haddress hdeploy
    (by decide +kernel) (by rw [before, price, after]; omega)
    -- The creation that CREATE2 sends runs the initcode with no value and enough gas.
    (fun _ created _ _ _ _ htarget hmsgGas _ hvalue _ hcode _ hcodeAddress _ _ _ _ _ => by
      obtain ⟨ended, hrun, herr, hdeployed⟩ := processCreateMessage_getAccountCode
        (state := created) hfork hglam (hcode.trans hinitcode) hcodeAddress
        (creationValueMoves_of_value_eq_zero (hvalue.trans hv) _)
        (by
          rw [hmsgGas, before, price]
          simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE]
          omega)
      exact ⟨ended, hrun, herr, htarget ▸ hdeployed⟩)
    hat within

end Validator

namespace Builder

/-- The salt of the builder contract in EIP-8483: 8768294. -/
def SALT : U256 := 8768294

/-- The gas of the creation: 106 for the initcode, then 200 for each of the 477 bytes deposited.

So 95506 in all.
The CREATE2 that sends the creation pays its own costs in its own frame.
They are 32000, 8 a word of initcode and the memory, and it keeps a 64th of the rest. -/
def DEPLOY_GAS : Nat := INITCODE_GAS + CODE_SIZE * CODE_DEPOSIT_PER_BYTE

/-- **The builder contract sits at its EIP-8483 address.**

It is the CREATE2 address of the factory, with the salt of EIP-8483 and the initcode. -/
theorem create2Address_eq :
    create2Address FACTORY_ADDRESS SALT INITCODE =
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
  -- The hash of the initcode reads its bytes on its number.
  rw [create2Address, INITCODE, CodeScan.keccak256_ofNat]
  decide +kernel

/-- The initcode passes the opcode check, which the state gas meter needs from Glamsterdam. -/
theorem supportedCode_INITCODE : SupportedCode INITCODE = true := by
  -- The check reads the opcodes on the number of the initcode.
  simp only [SupportedCode, INITCODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The runtime code is not the empty code, as its hash is not the hash of no bytes. -/
theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  -- The hash of the code reads its bytes on its number, and the two hashes differ as arrays.
  rw [CODE, CodeScan.keccak256_ofNat]
  intro h
  exact absurd (congrArg Vector.toArray h) (by decide +kernel)

/-- **A creation of the builder contract.**

From Shapella to before Glamsterdam, a creation runs the initcode, with or without value.
With enough gas, it ends with no error, and the new account holds the runtime code.
If it transfers a value, that value has moved to the new account.
Otherwise the creation keeps the substate. -/
theorem processCreateMessage_eq (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, and its value can move.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state)
    -- It has the gas of the initcode and of the deposit.
    (hgas : DEPLOY_GAS ≤ message.gas) :
    -- The creation prepares the account, moves and logs its value, and sets the runtime code.
    ∃ prepared funded started deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      Entered fork message prepared substate funded started ∧
      funded.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      -- It ends with no error, the gas left past the creation, that state and that substate.
      ended.val.error = none ∧ ended.val.gas = message.gas - DEPLOY_GAS ∧
      ended.val.state = deployed ∧ ended.val.substate = started := by
  simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE] at hgas
  -- The frame starts from the prepared state, once the value has moved.
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  obtain ⟨funded, started, hentered, hends⟩ :=
    processMessage_of_creation_runFrame (Meter := Nat) (substate := substate)
      (Nat.le_trans (by decide) hfork) hcodeAddress hprep hmove
  -- The initcode returns the runtime code.
  obtain ⟨stopped, hrun, hr, herr, hout, hg, hs, hss⟩ :=
    (initcode_returns_code hfork (gas := message.gas) (state := funded) (substate := started)
      (returnData := .empty) (by unfold INITCODE_GAS; omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  have hmsg : stopped.message = message := message_runFrame hrun
  -- The message ends with that frame.
  obtain ⟨ran, hran, hval⟩ := hends stopped hrun herr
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
  refine ⟨prepared, funded, started, deployed,
    ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩, hprep, hentered, hset,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, ?_, ?_, ?_, ?_⟩
  · show ran.val.error = none
    rw [hval]; exact herr
  · simp only [hval, hout, hsize, hg, INITCODE_GAS, DEPLOY_GAS, CODE_SIZE]
    omega
  · rfl
  · show ran.val.substate = started
    rw [hval]; exact hss

/-- **The builder contract is deployed.**

From Shapella to before Glamsterdam, a creation runs the initcode, with or without value.
With enough gas, it ends with no error, and its new account holds exactly the runtime code. -/
theorem processCreateMessage_getAccountCode (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE := by
  obtain ⟨_, _, _, deployed, ended, _, _, hset, hrun, herr, _, hstate, _⟩ :=
    processCreateMessage_eq hfork hglam hcode hcodeAddress hmove hgas
  refine ⟨ended, hrun, herr, ?_⟩
  rw [hstate, TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The builder contract is deployed at its EIP-8483 address.**

A creation as above, at the factory's CREATE2 address for the EIP-8483 salt, deploys the code. -/
theorem processCreateMessage_predeploy (hfork : .shapella ≤ fork)
    (hglam : fork < .glamsterdam) {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hgas : DEPLOY_GAS ≤ message.gas)
    -- Its address is the CREATE2 address of the factory, with the salt and the initcode.
    (htarget : message.currentTarget = create2Address FACTORY_ADDRESS SALT INITCODE) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  rw [← create2Address_eq, ← htarget]
  exact processCreateMessage_getAccountCode hfork hglam hcode hcodeAddress hmove hgas

/-- The gas of a call to the factory that deploys the builder contract: 129282.

The factory pays 133 up to its CREATE2, then 32128 for it.
It passes on all but a 64th of the 97021 left, which covers the 95506 of the creation. -/
def FACTORY_GAS : Nat := 129282

/-- The call data of the factory, the salt then the initcode, has 519 bytes. -/
theorem size_calldata : (wordBytes SALT ++ INITCODE).size = 519 := by decide +kernel

/-- Its first 32 bytes are the salt. -/
theorem loadWord_calldata : loadWord (wordBytes SALT ++ INITCODE) 0 32 = SALT := by
  decide +kernel

/-- The rest is the initcode. -/
theorem extract_calldata : (wordBytes SALT ++ INITCODE).extract 32 519 = INITCODE := by
  -- The salt takes 32 bytes and the initcode 487, so the slice past the salt is the initcode.
  have hsalt : (wordBytes SALT).size = 32 := by decide +kernel
  have hinit : INITCODE.size = 487 := NatCode.size_ofNat _ _
  have h := ByteArray.extract_append_size_add (a := wordBytes SALT) (b := INITCODE) (i := 0)
    (j := INITCODE.size)
  rw [ByteArray.extract_zero_size, hsalt, hinit] at h
  exact h

/-- **The factory deploys the builder contract at its EIP-8483 address.**

From Shapella to before Glamsterdam, a call to the factory of EIP-7997 returns the EIP-8483 address.
The call carries the salt and the initcode, no value and enough gas.
The account at that address then holds exactly the runtime code. -/
theorem runFrame_factory (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    {message : Message fork} {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The frame has enough gas.
    (hgas : FACTORY_GAS ≤ gas)
    -- The bound on the gas of messages, and a frame of the factory at its start.
    {bound : Nat} {evm : Evm fork Nat}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty gas state substate returnData
      evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The call data has the salt, then the initcode.
  have hsize : message.calldata.size = 519 := by rw [hcalldata]; exact size_calldata
  have hsalt : loadWord message.calldata 0 32 = SALT := by rw [hcalldata]; exact loadWord_calldata
  have hinitcode : message.calldata.extract 32 message.calldata.size = INITCODE := by
    rw [hsize, hcalldata]; exact extract_calldata
  -- So the gas of the factory and the bound on the initcode are those of its size.
  have hnotglam : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hglam
  have before : gasBeforeCreate2 message = 133 := by
    simp only [gasBeforeCreate2, hsize]; decide +kernel
  have price : create2Price fork message = 32128 := by
    simp only [create2Price, createBaseCost, hnotglam, hfork, hsize, ite_true, ite_false]
    decide +kernel
  have after : gasToReturn message = 44 := by
    simp only [gasToReturn, hsize]; decide +kernel
  have hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·) := by
    simp only [maxInitCodeSize, hnotglam, hfork, hsize, ite_true, ite_false]
    decide +kernel
  -- The CREATE2 address is the EIP-8483 address.
  have haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) =
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
    rw [hsalt, hinitcode]; exact create2Address_eq
  unfold FACTORY_GAS at hgas
  exact runFrame_deploys (Nat.le_trans (by decide) hfork) hglam hfactory (by omega) (by omega)
    hstatic hinit (by rw [hv, BitVec.le_def]; exact Nat.zero_le _) hnonce hdepth haddress hdeploy
    (by decide +kernel) (by rw [before, price, after]; omega)
    -- The creation that CREATE2 sends runs the initcode with no value and enough gas.
    (fun _ created _ _ _ _ htarget hmsgGas _ hvalue _ hcode _ hcodeAddress _ _ _ _ _ => by
      obtain ⟨ended, hrun, herr, hdeployed⟩ := processCreateMessage_getAccountCode
        (state := created) hfork hglam (hcode.trans hinitcode) hcodeAddress
        (creationValueMoves_of_value_eq_zero (hvalue.trans hv) _)
        (by
          rw [hmsgGas, before, price]
          simp only [DEPLOY_GAS, INITCODE_GAS, CODE_SIZE, CODE_DEPOSIT_PER_BYTE]
          omega)
      exact ⟨ended, hrun, herr, htarget ▸ hdeployed⟩)
    hat within

end Builder

end PqRegistrationsFv
