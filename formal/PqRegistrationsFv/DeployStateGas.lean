module

public import PqRegistrationsFv.Deploy
public import PqRegistrationsFv.CtorExact
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.Failed

/-!
# The deployment of the two registration contracts from Glamsterdam

- From Glamsterdam, the meter of EIP-8037 holds execution gas and a reservoir of state gas.
- A creation that runs either initcode deploys the runtime code, with exact gas.
- That holds for any value that can move.
- The initcode pays execution gas, then the deposit pays 6 gas a word and 1530 state gas a byte.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open GasCosts (CPSB OPCODE_KECCAK256_PER_WORD)

variable {fork : Fork}

/-! ## Exact charges of the state gas meter -/

/-- The meter after a charge of execution gas, then of state gas.

The reservoir pays the state gas first, and the gas left pays the rest, as a spill. -/
def chargedMeter (meter : StateGasMeter) (exec stateGas : Nat) : StateGasMeter :=
  { meter with
    gasLeft := meter.gasLeft - exec - (stateGas - meter.reservoir)
    reservoir := meter.reservoir - stateGas
    spill := meter.spill + (stateGas - meter.reservoir) }

/-- A charge of state gas, after a charge of execution gas, gives the charged meter. -/
theorem chargeState_chargedMeter (meter : StateGasMeter) {exec stateGas : Nat}
    (h : stateGas ≤ meter.reservoir + (meter.gasLeft - exec)) :
    GasMeter.chargeState { meter with gasLeft := meter.gasLeft - exec } stateGas =
      .ok (chargedMeter meter exec stateGas) := by
  change StateGasMeter.chargeState _ _ = _
  simp only [StateGasMeter.chargeState, chargedMeter]
  by_cases hr : stateGas ≤ meter.reservoir
  · rw [ite_eq_left hr]
    simp only [Except.ok.injEq, StateGasMeter.mk.injEq]
    and_intros <;> first | trivial | omega
  · rw [ite_eq_right hr, ite_eq_left (by omega)]
    simp only [Except.ok.injEq, StateGasMeter.mk.injEq]
    and_intros <;> first | trivial | omega

/-- From Glamsterdam, a deposit that the meter covers gives the charged meter. -/
theorem chargeCodeDeposit_chargedMeter (hglam : .glamsterdam ≤ fork) (meter : StateGasMeter)
    {size : Nat} (hexec : OPCODE_KECCAK256_PER_WORD * wordCount size ≤ meter.gasLeft)
    (hstate : size * CPSB ≤
      meter.reservoir + (meter.gasLeft - OPCODE_KECCAK256_PER_WORD * wordCount size)) :
    chargeCodeDeposit fork meter size =
      .ok (chargedMeter meter (OPCODE_KECCAK256_PER_WORD * wordCount size) (size * CPSB)) := by
  have hcharge : GasMeter.charge meter (OPCODE_KECCAK256_PER_WORD * wordCount size) =
      .ok { meter with gasLeft := meter.gasLeft - OPCODE_KECCAK256_PER_WORD * wordCount size } := by
    change StateGasMeter.charge _ _ = _
    simp only [StateGasMeter.charge, ite_eq_right (Nat.not_lt.mpr hexec)]
  simp only [chargeCodeDeposit, ite_eq_left hglam, hcharge, bind, Except.bind]
  exact chargeState_chargedMeter meter hstate

/-- The charged meter of a start meter uses exactly the state gas charged. -/
theorem stateGasUsed_chargedMeter (gas reservoir exec stateGas : Nat) :
    (chargedMeter (StateGasMeter.start gas reservoir) exec stateGas).stateGasUsed = stateGas := by
  simp only [StateGasMeter.stateGasUsed, chargedMeter, StateGasMeter.start]
  omega

/-! ## A run of a constructor under the state gas meter -/

/-- **A run of a constructor under the state gas meter is its run under one counter.**

The meter at the start holds the gas of the counter and a reservoir.
The run ends at the stopped frame of the counter, whose gas left becomes that of the meter. -/
theorem runFrame_ctor (hfork : .shapella ≤ fork) {code : ByteArray} {size : U256}
    (hC : Ctor code size) {message : Message fork} {gas reservoir : Nat}
    {state : TransactionState} {substate : Substate} {Q : Evm fork Nat → Prop}
    -- The message runs the code, which meets a specification from its start.
    (hcode : message.code = code)
    (hspec : Spec fork (At code message 0 [] .empty gas state substate .empty) Q)
    -- The bound of the loop, and a runner of messages, which the code never calls.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    (within : GasMeter.gasHeld (StateGasMeter.start gas reservoir) ≤ bound) :
    ∃ z, Q z ∧ runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message state substate (StateGasMeter.start gas reservoir)) within =
        .ok (z.onMeter (StateGasMeter.start gas reservoir)) := by
  have hp : At code message 0 [] .empty gas state substate .empty
      (startFrame message state substate gas) := by
    subst hcode
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Triple.runFrame_onMeter (exact_of_spec_ctor hfork hC hspec fun _ h => ctorAt_of_at h) hp
    (StateGasMeter.start gas reservoir) within

/-! ## A creation under the state gas meter -/

/-- **A creation of a constructor under the state gas meter.**

From Glamsterdam, a creation that runs a constructor deploys the code it returns.
That holds for any value that can move.
The meter pays the run of the constructor and the deposit, and nothing else. -/
theorem processCreateMessage_ctor (hglam : .glamsterdam ≤ fork) {initcode runtime : ByteArray}
    {size : U256} {cost : Nat} (hC : Ctor initcode size)
    -- With its gas, the constructor returns the code for that gas.
    (hspec : ∀ (message : Message fork) (gas : Nat) (state : TransactionState)
      (substate : Substate), cost ≤ gas →
      Spec fork (At initcode message 0 [] .empty gas state substate .empty)
        (Halted false runtime (gas - cost) state substate))
    -- The code returned does not start with `0xEF`, and fits the limit of EIP-7954.
    (hprefix : runtime[0]? ≠ some 0xef) (hfit : runtime.size ≤ 65536)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the constructor, from no code address, and its value can move.
    (hcode : message.code = initcode) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state)
    -- The gas left pays the constructor and the hash of the code.
    (hexec : cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays the state gas of the code.
    (hstate : runtime.size * CPSB ≤ message.reservoir +
      (message.gas - (cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size))) :
    ∃ prepared funded started deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      Entered fork message prepared substate funded started ∧
      funded.setCode fork message.currentTarget runtime = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ ended.val.state = deployed ∧
      ended.val.substate = started ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        (cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size) (runtime.size * CPSB) := by
  have hfork : Fork.shapella ≤ fork := Nat.le_trans (by decide) hglam
  -- The frame starts from the prepared state, once the value has moved.
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  obtain ⟨funded, started, hentered, hends⟩ :=
    processMessage_of_creation_runFrame (Meter := StateGasMeter) (substate := substate)
      (Nat.le_trans (by decide) hfork) hcodeAddress hprep hmove
  -- The constructor returns the code, under the state gas meter.
  obtain ⟨z, ⟨hr, herr, hout, hg, hs, hss⟩, hrun⟩ := runFrame_ctor hfork hC hcode
    (hspec message message.gas funded started (by omega))
    (runChild := processRunner fork message.gas) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  have hmsg : z.message = message := message_runFrame hrun
  -- The message ends with that frame.
  obtain ⟨ran, hran, hval⟩ := hends _ hrun herr
  -- The deposit charges 6 gas a word, then 1530 state gas a byte.
  have hcharge := chargeCodeDeposit_chargedMeter hglam
    (StateGasMeter.holding (StateGasMeter.start message.gas message.reservoir) z.gas)
    (size := runtime.size) (by simp only [StateGasMeter.holding, hg]; omega)
    (by simp only [StateGasMeter.holding, StateGasMeter.start, hg]; omega)
  obtain ⟨ended, deployed, hset, hpcm, hended⟩ := processCreateMessage_of_chargeCodeDeposit_ok
    hglam hprep hran (by rw [hval]; exact herr) (by rw [hval]; exact hout ▸ hprefix)
    (by rw [hval]; exact hout ▸ hfit) (by rw [hval]; exact hout ▸ hcharge)
  rw [hval] at hset
  simp only [Evm.onMeter, state_withStateGas, output_withStateGas, message_withStateGas, hs, hout,
    hmsg] at hset
  refine ⟨prepared, funded, started, deployed, ended, hprep, hentered, hset, hpcm, ?_, ?_, ?_, ?_⟩
  · rw [hended, hval]; exact herr
  · rw [hended]
  · rw [hended, hval]; exact hss
  · rw [hended]
    simp only [chargedMeter, StateGasMeter.holding, StateGasMeter.start, hg, hout, Nat.sub_sub]

namespace Validator

/-- The execution gas of a creation from Glamsterdam: 124 for the initcode, 108 for the hash.

The hash covers the 18 words deposited.

So 232 in all. -/
def DEPLOY_EXEC_GAS : Nat := INITCODE_GAS + OPCODE_KECCAK256_PER_WORD * wordCount CODE_SIZE

/-- The state gas of a creation from Glamsterdam: 1530 for each of the 547 bytes deposited.

So 836910 in all. -/
def DEPLOY_STATE_GAS : Nat := CODE_SIZE * CPSB

private theorem ctor_fits : 10 ≤ INITCODE.size := by
  rw [INITCODE, NatCode.size_ofNat]
  decide +kernel

private theorem ctor_ops :
    CTOR_OPS.all (fun q => EthLib.Base.byteAtOrZero INITCODE q.1 == q.2) = true := by
  -- Each byte of the constructor is a byte of the number of the initcode.
  simp only [INITCODE, NatCode.byteAtOrZero_ofNat]
  decide +kernel

private theorem ctor_push1 : pushData INITCODE 0 2 = 547 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push2 : pushData INITCODE 4 1 = 10 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

/-- The initcode starts with the constructor that returns the 547 bytes of the runtime code. -/
theorem ctor : Ctor INITCODE 547 :=
  ⟨ctor_fits, ctor_ops, ctor_push1, ctor_push2⟩

/-- **A creation of the validator contract from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode ends with no error, with or without value.
The new account then holds the runtime code.
If the creation transfers a value, that value has moved to the new account, and its log is added.
Otherwise the creation keeps the substate.
Its meter has paid 232 execution gas and 836910 state gas, the reservoir first. -/
theorem processCreateMessage_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, and its value can move.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state)
    -- The gas left pays 232 execution gas.
    (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays 836910 state gas.
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    -- The creation prepares the account, moves and logs its value, and sets the runtime code.
    ∃ prepared funded started deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      Entered fork message prepared substate funded started ∧
      funded.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- It ends with no error, that state and that substate.
      ended.val.error = none ∧ ended.val.state = deployed ∧
      ended.val.substate = started ∧
      -- Its meter is the meter of the message, charged both gases.
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS := by
  have hsize : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have h := processCreateMessage_ctor (fork := fork) (runtime := CODE) (cost := INITCODE_GAS)
    (message := message) (state := state) (substate := substate) hglam ctor
    (fun _ _ _ _ hg => initcode_returns_code (Nat.le_trans (by decide) hglam) hg)
    (by decide +kernel) (by rw [hsize]; decide) hcode hcodeAddress hmove
    (by rw [hsize]; exact hexec) (by rw [hsize]; exact hstate)
  rw [hsize] at h
  exact h

/-- **The validator contract is deployed from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with enough gas ends with no error.
Its new account holds exactly the runtime code, for any value that can move.
The creation uses exactly 836910 state gas. -/
theorem processCreateMessage_getAccountCode_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS ∧
      ended.val.gas.stateGasUsed = DEPLOY_STATE_GAS := by
  obtain ⟨_, _, _, deployed, ended, _, _, hset, hrun, herr, hstate', _, hgas⟩ :=
    processCreateMessage_stateGas hglam hcode hcodeAddress hmove hexec hstate
  refine ⟨ended, hrun, herr, ?_, hgas, by rw [hgas]; exact stateGasUsed_chargedMeter _ _ _ _⟩
  rw [hstate', TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

end Validator

namespace Builder

/-- The execution gas of a creation from Glamsterdam: 106 for the initcode, 90 for the hash.

The hash covers the 15 words deposited.

So 196 in all. -/
def DEPLOY_EXEC_GAS : Nat := INITCODE_GAS + OPCODE_KECCAK256_PER_WORD * wordCount CODE_SIZE

/-- The state gas of a creation from Glamsterdam: 1530 for each of the 477 bytes deposited.

So 729810 in all. -/
def DEPLOY_STATE_GAS : Nat := CODE_SIZE * CPSB

private theorem ctor_fits : 10 ≤ INITCODE.size := by
  rw [INITCODE, NatCode.size_ofNat]
  decide +kernel

private theorem ctor_ops :
    CTOR_OPS.all (fun q => EthLib.Base.byteAtOrZero INITCODE q.1 == q.2) = true := by
  -- Each byte of the constructor is a byte of the number of the initcode.
  simp only [INITCODE, NatCode.byteAtOrZero_ofNat]
  decide +kernel

private theorem ctor_push1 : pushData INITCODE 0 2 = 477 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push2 : pushData INITCODE 4 1 = 10 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

/-- The initcode starts with the constructor that returns the 477 bytes of the runtime code. -/
theorem ctor : Ctor INITCODE 477 :=
  ⟨ctor_fits, ctor_ops, ctor_push1, ctor_push2⟩

/-- **A creation of the builder contract from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode ends with no error, with or without value.
The new account then holds the runtime code.
If the creation transfers a value, that value has moved to the new account, and its log is added.
Otherwise the creation keeps the substate.
Its meter has paid 196 execution gas and 729810 state gas, the reservoir first. -/
theorem processCreateMessage_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, and its value can move.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state)
    -- The gas left pays 196 execution gas.
    (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays 729810 state gas.
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    -- The creation prepares the account, moves and logs its value, and sets the runtime code.
    ∃ prepared funded started deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      Entered fork message prepared substate funded started ∧
      funded.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- It ends with no error, that state and that substate.
      ended.val.error = none ∧ ended.val.state = deployed ∧
      ended.val.substate = started ∧
      -- Its meter is the meter of the message, charged both gases.
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS := by
  have hsize : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have h := processCreateMessage_ctor (fork := fork) (runtime := CODE) (cost := INITCODE_GAS)
    (message := message) (state := state) (substate := substate) hglam ctor
    (fun _ _ _ _ hg => initcode_returns_code (Nat.le_trans (by decide) hglam) hg)
    (by decide +kernel) (by rw [hsize]; decide) hcode hcodeAddress hmove
    (by rw [hsize]; exact hexec) (by rw [hsize]; exact hstate)
  rw [hsize] at h
  exact h

/-- **The builder contract is deployed from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with enough gas ends with no error.
Its new account holds exactly the runtime code, for any value that can move.
The creation uses exactly 729810 state gas. -/
theorem processCreateMessage_getAccountCode_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with enough gas, and its value moves.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hmove : CreationValueMoves message state) (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS ∧
      ended.val.gas.stateGasUsed = DEPLOY_STATE_GAS := by
  obtain ⟨_, _, _, deployed, ended, _, _, hset, hrun, herr, hstate', _, hgas⟩ :=
    processCreateMessage_stateGas hglam hcode hcodeAddress hmove hexec hstate
  refine ⟨ended, hrun, herr, ?_, hgas, by rw [hgas]; exact stateGasUsed_chargedMeter _ _ _ _⟩
  rw [hstate', TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

end Builder

end PqRegistrationsFv
