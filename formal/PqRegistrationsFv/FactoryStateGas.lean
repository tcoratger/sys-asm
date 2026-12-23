module

public import PqRegistrationsFv.DeployStateGas

/-!
# The factory deploys the two registration contracts from Glamsterdam

- A call to the factory of EIP-7997 with the salt and either initcode deploys the runtime code.
- It returns the EIP-8483 address, and the meter at its end is exact.
- The new account costs 183600 state gas, or none if the address already holds a balance.
- Closed bounds on the gas left and the reservoir at the start suffice for that run.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts (NEW_ACCOUNT_STATE_GAS)
open EthLib.Execution.Evm.DeterministicFactory (FACTORY_ADDRESS)

variable {fork : Fork}

/-! ## The new account of a factory -/

/-- From Glamsterdam, a creation at a deployable address pays the state gas of a new account,
unless the address holds a balance. -/
theorem createNewAccountStateGas_of_deployable (hglam : .glamsterdam ≤ fork)
    {state : TransactionState} {address : Address}
    (hdeploy : state.accountDeployable address = true) :
    createNewAccountStateGas fork state address =
      if (state.getAccount address).balance = 0 then NEW_ACCOUNT_STATE_GAS else 0 := by
  rw [createNewAccountStateGas_of_glamsterdam hglam]
  unfold TransactionState.accountDeployable TransactionState.getAccount at hdeploy
  unfold TransactionState.isAccountAlive TransactionState.getAccount
  cases hacc : state.getAccountOptional address with
  | none => simp [EthLib.Execution.State.EMPTY_ACCOUNT]
  | some account =>
    rw [hacc] at hdeploy
    obtain ⟨nonce, balance, codeHash⟩ := account
    simp only [Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hdeploy
    obtain ⟨rfl, rfl⟩ := hdeploy
    by_cases hb : balance = 0 <;>
      simp [EthLib.Execution.State.EMPTY_ACCOUNT, hb]

/-- The meter of a factory call that deploys, from its meter `meter` at the start.

- The factory pays `exec` execution gas up to its CREATE2, and `newAccount` state gas there.
- The creation gets all but a 64th of the gas left, and the whole reservoir.
- It pays `deployExec` execution gas and `deployState` state gas, then gives the rest back.
- The factory then pays `toReturn` execution gas to return the address. -/
def factoryMeter (meter : StateGasMeter) (exec newAccount deployExec deployState toReturn : Nat) :
    StateGasMeter :=
  let staked := chargedMeter meter exec newAccount
  let created := chargedMeter
    (StateGasMeter.start (staked.gasLeft - staked.gasLeft / 64) staked.reservoir) deployExec
    deployState
  let resumed := StateGasMeter.absorb { staked with gasLeft := staked.gasLeft / 64, reservoir := 0 }
    created true
  { resumed with gasLeft := resumed.gasLeft - toReturn }

/-- The factory meter uses the state gas of the new account and of the code, and no more. -/
theorem stateGasUsed_factoryMeter (meter : StateGasMeter)
    (exec newAccount deployExec deployState toReturn : Nat) :
    (factoryMeter meter exec newAccount deployExec deployState toReturn).stateGasUsed =
      meter.stateGasUsed + newAccount + deployState := by
  simp only [factoryMeter, chargedMeter, StateGasMeter.absorb, StateGasMeter.repay,
    StateGasMeter.start, StateGasMeter.stateGasUsed, ite_true]
  omega

namespace Validator

/-- The state gas of the new account at the EIP-8483 address: 183600, or none if it holds a
balance. -/
def newAccountGas (state : TransactionState) : Nat :=
  if (state.getAccount VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS).balance = 0 then
    NEW_ACCOUNT_STATE_GAS
  else 0

/-- The execution gas of the factory up to and with its CREATE2 from Glamsterdam: 12289.

It is 145 up to CREATE2, then 12000, 108 to hash the initcode and 36 for its 18 words. -/
def FACTORY_EXEC_GAS : Nat := 12289

/-- The meter of the factory once its CREATE2 pays the state gas of the new account. -/
def stakedMeter (meter : StateGasMeter) (state : TransactionState) : StateGasMeter :=
  chargedMeter meter FACTORY_EXEC_GAS (newAccountGas state)

/-- **The factory deploys the validator contract at its EIP-8483 address, from Glamsterdam.**

From Glamsterdam, a call to the factory of EIP-7997 with the salt and the initcode, no value and
enough gas returns the EIP-8483 address.
The account at that address then holds exactly the runtime code.
The meter at the end is exact: it uses the state gas of the new account and 836910 for the code.
-/
theorem runFrame_factory_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {meter : StateGasMeter}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ EthLib.Execution.State.MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The gas left pays the factory up to and with its CREATE2.
    (hgas : FACTORY_EXEC_GAS ≤ meter.gasLeft)
    -- The reservoir, then the rest of the gas left, pays the state gas of the new account.
    (hstake : newAccountGas state ≤ meter.reservoir + (meter.gasLeft - FACTORY_EXEC_GAS))
    -- The 64th of the gas left that the factory keeps pays its return, 44 gas.
    (hreturn : 64 * 44 ≤ (stakedMeter meter state).gasLeft)
    -- The rest of the gas left, and the reservoir, pay the creation.
    (hdeployExec : DEPLOY_EXEC_GAS ≤
      (stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64)
    (hdeployState : DEPLOY_STATE_GAS ≤ (stakedMeter meter state).reservoir +
      ((stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64 -
        DEPLOY_EXEC_GAS))
    -- The bound on the gas of messages, and a frame of the factory at its start, with `meter`.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty meter.gasLeft state substate
      returnData (asCounter evm meter.gasLeft))
    (hmeter : evm.gas = meter) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- Its meter is exact.
      stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state) DEPLOY_EXEC_GAS
        DEPLOY_STATE_GAS 44 ∧
      stopped.gas.stateGasUsed = meter.stateGasUsed + newAccountGas state + DEPLOY_STATE_GAS ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The call data has the salt, then the initcode.
  have hsize : message.calldata.size = 597 := by rw [hcalldata]; exact size_calldata
  have hsalt : loadWord message.calldata 0 32 = SALT := by rw [hcalldata]; exact loadWord_calldata
  have hinitcode : message.calldata.extract 32 message.calldata.size = INITCODE := by
    rw [hsize, hcalldata]; exact extract_calldata
  -- So the gas of the factory and the bound on the initcode are those of its size.
  have before : DeterministicFactory.gasBeforeCreate2 message = 145 := by
    simp only [DeterministicFactory.gasBeforeCreate2, hsize]; decide +kernel
  have price : DeterministicFactory.create2Price fork message = 12144 := by
    simp only [DeterministicFactory.create2Price, createBaseCost, hglam, hsize, ite_true,
      show Fork.shapella ≤ fork from Nat.le_trans (by decide) hglam]
    decide +kernel
  have after : DeterministicFactory.gasToReturn message = 44 := by
    simp only [DeterministicFactory.gasToReturn, hsize]; decide +kernel
  have hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·) := by
    simp only [maxInitCodeSize, hglam, hsize, ite_true]
    decide +kernel
  -- The CREATE2 address is the EIP-8483 address.
  have haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) =
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
    rw [hsalt, hinitcode]; exact create2Address_eq
  -- The new account pays its state gas unless it holds a balance.
  have hnew := createNewAccountStateGas_of_deployable hglam hdeploy
  obtain ⟨stopped, hrun, hr, herr, hout, hmeterEnd, hcode⟩ :=
    DeterministicFactory.runFrame_deploys_stateGas (Nat.le_trans (by decide) hglam)
      (staked := stakedMeter meter state)
      (childEnd := chargedMeter (StateGasMeter.start
        ((stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64)
        (stakedMeter meter state).reservoir) DEPLOY_EXEC_GAS DEPLOY_STATE_GAS)
      hfactory (by omega) (by omega) hstatic hinit
      (by rw [hv, BitVec.le_def]; exact Nat.zero_le _) hnonce hdepth haddress hdeploy
      (by decide +kernel) (by rw [before, price]; exact hgas)
      (by
        rw [before, price, hnew]
        exact chargeState_chargedMeter meter hstake)
      (by rw [after]; exact hreturn)
      -- The creation that CREATE2 sends runs the initcode with no value and enough gas.
      (fun _ created _ _ _ _ htarget hmsgGas hres hvalue _ hcode _ hcodeAddress _ _ _ _ _ => by
        obtain ⟨ended, hrun, herr, hdeployed, hgasEnd, -⟩ :=
          processCreateMessage_getAccountCode_stateGas (state := created) hglam
            (hcode.trans hinitcode) hcodeAddress (hvalue.trans hv)
            (by rw [hmsgGas]; exact hdeployExec) (by rw [hmsgGas, hres]; exact hdeployState)
        exact ⟨ended, hrun, herr, by rw [hgasEnd, hmsgGas, hres], htarget ▸ hdeployed⟩)
      hat hmeter within
  have hend : stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state)
      DEPLOY_EXEC_GAS DEPLOY_STATE_GAS 44 := by
    rw [hmeterEnd, after]
    rfl
  exact ⟨stopped, hrun, hr, herr, hout, hend,
    by rw [hend]; exact stateGasUsed_factoryMeter _ _ _ _ _ _, hcode⟩

/-- **The factory deploys the validator contract, with gas bounds on the meter at its start.**

As above, with closed bounds on the gas left and the reservoir at the start, which suffice.
The state gas past the reservoir is that of the new account and of the code, less the reservoir.
The factory keeps a 64th of its gas left for its return, and the creation gets the rest. -/
theorem runFrame_factory_stateGas_of_meter (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {meter : StateGasMeter}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ EthLib.Execution.State.MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The gas left pays the factory, the state gas past the reservoir, and 64 times the return.
    (hgas : FACTORY_EXEC_GAS +
      (newAccountGas state + DEPLOY_STATE_GAS - meter.reservoir) + 64 * 44 ≤ meter.gasLeft)
    -- 63 64ths of the gas left pay all the execution gas and the state gas past the reservoir.
    (hdeploy64 : 64 * (FACTORY_EXEC_GAS + DEPLOY_EXEC_GAS +
      (newAccountGas state + DEPLOY_STATE_GAS - meter.reservoir)) ≤ 63 * meter.gasLeft)
    -- The bound on the gas of messages, and a frame of the factory at its start, with `meter`.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty meter.gasLeft state substate
      returnData (asCounter evm meter.gasLeft))
    (hmeter : evm.gas = meter) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- Its meter is exact.
      stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state) DEPLOY_EXEC_GAS
        DEPLOY_STATE_GAS 44 ∧
      stopped.gas.stateGasUsed = meter.stateGasUsed + newAccountGas state + DEPLOY_STATE_GAS ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The bounds above give those of the meter once the factory has paid its CREATE2.
  exact runFrame_factory_stateGas hglam hfactory hcalldata hstatic hv hnonce hdepth hdeploy
    (by omega) (by omega) (by simp only [stakedMeter, chargedMeter]; omega)
    (by simp only [stakedMeter, chargedMeter]; omega)
    (by simp only [stakedMeter, chargedMeter]; omega) hat hmeter within

end Validator

namespace Builder

/-- The state gas of the new account at the EIP-8483 address: 183600, or none if it holds a
balance. -/
def newAccountGas (state : TransactionState) : Nat :=
  if (state.getAccount BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS).balance = 0 then
    NEW_ACCOUNT_STATE_GAS
  else 0

/-- The execution gas of the factory up to and with its CREATE2 from Glamsterdam: 12261.

It is 133 up to CREATE2, then 12000, 96 to hash the initcode and 32 for its 16 words. -/
def FACTORY_EXEC_GAS : Nat := 12261

/-- The meter of the factory once its CREATE2 pays the state gas of the new account. -/
def stakedMeter (meter : StateGasMeter) (state : TransactionState) : StateGasMeter :=
  chargedMeter meter FACTORY_EXEC_GAS (newAccountGas state)

/-- **The factory deploys the builder contract at its EIP-8483 address, from Glamsterdam.**

From Glamsterdam, a call to the factory of EIP-7997 with the salt and the initcode, no value and
enough gas returns the EIP-8483 address.
The account at that address then holds exactly the runtime code.
The meter at the end is exact: it uses the state gas of the new account and 729810 for the code.
-/
theorem runFrame_factory_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {meter : StateGasMeter}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ EthLib.Execution.State.MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The gas left pays the factory up to and with its CREATE2.
    (hgas : FACTORY_EXEC_GAS ≤ meter.gasLeft)
    -- The reservoir, then the rest of the gas left, pays the state gas of the new account.
    (hstake : newAccountGas state ≤ meter.reservoir + (meter.gasLeft - FACTORY_EXEC_GAS))
    -- The 64th of the gas left that the factory keeps pays its return, 44 gas.
    (hreturn : 64 * 44 ≤ (stakedMeter meter state).gasLeft)
    -- The rest of the gas left, and the reservoir, pay the creation.
    (hdeployExec : DEPLOY_EXEC_GAS ≤
      (stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64)
    (hdeployState : DEPLOY_STATE_GAS ≤ (stakedMeter meter state).reservoir +
      ((stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64 -
        DEPLOY_EXEC_GAS))
    -- The bound on the gas of messages, and a frame of the factory at its start, with `meter`.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty meter.gasLeft state substate
      returnData (asCounter evm meter.gasLeft))
    (hmeter : evm.gas = meter) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- Its meter is exact.
      stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state) DEPLOY_EXEC_GAS
        DEPLOY_STATE_GAS 44 ∧
      stopped.gas.stateGasUsed = meter.stateGasUsed + newAccountGas state + DEPLOY_STATE_GAS ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The call data has the salt, then the initcode.
  have hsize : message.calldata.size = 527 := by rw [hcalldata]; exact size_calldata
  have hsalt : loadWord message.calldata 0 32 = SALT := by rw [hcalldata]; exact loadWord_calldata
  have hinitcode : message.calldata.extract 32 message.calldata.size = INITCODE := by
    rw [hsize, hcalldata]; exact extract_calldata
  -- So the gas of the factory and the bound on the initcode are those of its size.
  have before : DeterministicFactory.gasBeforeCreate2 message = 133 := by
    simp only [DeterministicFactory.gasBeforeCreate2, hsize]; decide +kernel
  have price : DeterministicFactory.create2Price fork message = 12128 := by
    simp only [DeterministicFactory.create2Price, createBaseCost, hglam, hsize, ite_true,
      show Fork.shapella ≤ fork from Nat.le_trans (by decide) hglam]
    decide +kernel
  have after : DeterministicFactory.gasToReturn message = 44 := by
    simp only [DeterministicFactory.gasToReturn, hsize]; decide +kernel
  have hinit : (maxInitCodeSize fork).all (message.calldata.size - 32 ≤ ·) := by
    simp only [maxInitCodeSize, hglam, hsize, ite_true]
    decide +kernel
  -- The CREATE2 address is the EIP-8483 address.
  have haddress : create2Address FACTORY_ADDRESS (loadWord message.calldata 0 32)
      (message.calldata.extract 32 message.calldata.size) =
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS := by
    rw [hsalt, hinitcode]; exact create2Address_eq
  -- The new account pays its state gas unless it holds a balance.
  have hnew := createNewAccountStateGas_of_deployable hglam hdeploy
  obtain ⟨stopped, hrun, hr, herr, hout, hmeterEnd, hcode⟩ :=
    DeterministicFactory.runFrame_deploys_stateGas (Nat.le_trans (by decide) hglam)
      (staked := stakedMeter meter state)
      (childEnd := chargedMeter (StateGasMeter.start
        ((stakedMeter meter state).gasLeft - (stakedMeter meter state).gasLeft / 64)
        (stakedMeter meter state).reservoir) DEPLOY_EXEC_GAS DEPLOY_STATE_GAS)
      hfactory (by omega) (by omega) hstatic hinit
      (by rw [hv, BitVec.le_def]; exact Nat.zero_le _) hnonce hdepth haddress hdeploy
      (by decide +kernel) (by rw [before, price]; exact hgas)
      (by
        rw [before, price, hnew]
        exact chargeState_chargedMeter meter hstake)
      (by rw [after]; exact hreturn)
      -- The creation that CREATE2 sends runs the initcode with no value and enough gas.
      (fun _ created _ _ _ _ htarget hmsgGas hres hvalue _ hcode _ hcodeAddress _ _ _ _ _ => by
        obtain ⟨ended, hrun, herr, hdeployed, hgasEnd, -⟩ :=
          processCreateMessage_getAccountCode_stateGas (state := created) hglam
            (hcode.trans hinitcode) hcodeAddress (hvalue.trans hv)
            (by rw [hmsgGas]; exact hdeployExec) (by rw [hmsgGas, hres]; exact hdeployState)
        exact ⟨ended, hrun, herr, by rw [hgasEnd, hmsgGas, hres], htarget ▸ hdeployed⟩)
      hat hmeter within
  have hend : stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state)
      DEPLOY_EXEC_GAS DEPLOY_STATE_GAS 44 := by
    rw [hmeterEnd, after]
    rfl
  exact ⟨stopped, hrun, hr, herr, hout, hend,
    by rw [hend]; exact stateGasUsed_factoryMeter _ _ _ _ _ _, hcode⟩

/-- **The factory deploys the builder contract, with gas bounds on the meter at its start.**

As above, with closed bounds on the gas left and the reservoir at the start, which suffice.
The state gas past the reservoir is that of the new account and of the code, less the reservoir.
The factory keeps a 64th of its gas left for its return, and the creation gets the rest. -/
theorem runFrame_factory_stateGas_of_meter (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {meter : StateGasMeter}
    -- The frame runs at the address of the factory.
    (hfactory : message.currentTarget = FACTORY_ADDRESS)
    -- Its call data is the salt as 32 bytes, then the initcode.
    (hcalldata : message.calldata = wordBytes SALT ++ INITCODE)
    -- It may change the state, and carries no value.
    (hstatic : message.isStatic = false) (hv : message.value = 0)
    -- The nonce of the factory is not `2^64 - 1`.
    (hnonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ EthLib.Execution.State.MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The EIP-8483 address holds no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true)
    -- The gas left pays the factory, the state gas past the reservoir, and 64 times the return.
    (hgas : FACTORY_EXEC_GAS +
      (newAccountGas state + DEPLOY_STATE_GAS - meter.reservoir) + 64 * 44 ≤ meter.gasLeft)
    -- 63 64ths of the gas left pay all the execution gas and the state gas past the reservoir.
    (hdeploy64 : 64 * (FACTORY_EXEC_GAS + DEPLOY_EXEC_GAS +
      (newAccountGas state + DEPLOY_STATE_GAS - meter.reservoir)) ≤ 63 * meter.gasLeft)
    -- The bound on the gas of messages, and a frame of the factory at its start, with `meter`.
    {bound : Nat} {evm : Evm fork StateGasMeter}
    (hat : At DeterministicFactory.runtimeCode message 0 [] .empty meter.gasLeft state substate
      returnData (asCounter evm meter.gasLeft))
    (hmeter : evm.gas = meter) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The run of the frame stops with no error.
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      stopped.running = false ∧
      stopped.error = none ∧
      -- It returns the 20 bytes of the EIP-8483 address.
      stopped.output = { data := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
      -- Its meter is exact.
      stopped.gas = factoryMeter meter FACTORY_EXEC_GAS (newAccountGas state) DEPLOY_EXEC_GAS
        DEPLOY_STATE_GAS 44 ∧
      stopped.gas.stateGasUsed = meter.stateGasUsed + newAccountGas state + DEPLOY_STATE_GAS ∧
      -- The account at that address holds the runtime code.
      stopped.state.getAccountCode BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        .ok CODE := by
  -- The bounds above give those of the meter once the factory has paid its CREATE2.
  exact runFrame_factory_stateGas hglam hfactory hcalldata hstatic hv hnonce hdepth hdeploy
    (by omega) (by omega) (by simp only [stakedMeter, chargedMeter]; omega)
    (by simp only [stakedMeter, chargedMeter]; omega)
    (by simp only [stakedMeter, chargedMeter]; omega) hat hmeter within

end Builder

end PqRegistrationsFv
