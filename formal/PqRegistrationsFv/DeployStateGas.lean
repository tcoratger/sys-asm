module

public import PqRegistrationsFv.Deploy
public import PqRegistrationsFv.CtorExact
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.Failed

/-!
# The deployment of the two registration contracts from Glamsterdam

- From Glamsterdam, the meter of EIP-8037 holds execution gas and a reservoir of state gas.
- A creation that runs either initcode with no value deploys the runtime code, with exact gas.
- The initcode pays execution gas, then the deposit pays 6 gas a word and 1530 state gas a byte.
- With value, the initcode reverts and keeps the meter it started with, less 20 gas.
- So a creation with value moves it, then reverts and reads as the state before it.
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

From Glamsterdam, a creation that runs a constructor with no value deploys the code it returns.
The meter pays the run of the constructor and the deposit, and nothing else. -/
theorem processCreateMessage_ctor (hglam : .glamsterdam ≤ fork) {initcode runtime : ByteArray}
    {size : U256} {cost : Nat} (hC : Ctor initcode size)
    -- With no value and its gas, the constructor returns the code for that gas.
    (hspec : ∀ (message : Message fork) (gas : Nat) (state : TransactionState)
      (substate : Substate), message.value = 0 → cost ≤ gas →
      Spec fork (At initcode message 0 [] .empty gas state substate .empty)
        (Halted false runtime (gas - cost) state substate))
    -- The code returned does not start with `0xEF`, and fits the limit of EIP-7954.
    (hprefix : runtime[0]? ≠ some 0xef) (hfit : runtime.size ≤ 65536)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the constructor, from no code address, with no value.
    (hcode : message.code = initcode) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0)
    -- The gas left pays the constructor and the hash of the code.
    (hexec : cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays the state gas of the code.
    (hstate : runtime.size * CPSB ≤ message.reservoir +
      (message.gas - (cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size))) :
    ∃ prepared deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      prepared.setCode fork message.currentTarget runtime = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ ended.val.state = deployed ∧ ended.val.substate = substate ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        (cost + OPCODE_KECCAK256_PER_WORD * wordCount runtime.size) (runtime.size * CPSB) := by
  have hfork : Fork.shapella ≤ fork := Nat.le_trans (by decide) hglam
  -- From Paris, the creation starts from the prepared state, with no touch.
  have hparis : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have hstart : startState fork message prepared = prepared := by
    simp only [startState, hparis, ite_false]
  -- No value moves, and a creation calls no precompile.
  have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) := fun h => h.2 hv
  have noPrecompile : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  -- The constructor returns the code, under the state gas meter.
  obtain ⟨z, ⟨hr, herr, hout, hg, hs, hss⟩, hrun⟩ := runFrame_ctor hfork hC hcode
    (hspec message message.gas (startState fork message prepared) substate hv (by omega))
    (runChild := processRunner fork message.gas) (Nat.le_refl _)
  simp only [Bool.false_eq_true, ite_false] at herr
  rw [hstart] at hs
  have hmsg : z.message = message := message_runFrame hrun
  -- The message ends with that frame, which has no error, so no rollback.
  have hran := processMessage_map_val noValue noPrecompile hrun
  have hkeep : rollbackOnError prepared (z.onMeter (StateGasMeter.start message.gas
      message.reservoir)) = z.onMeter (StateGasMeter.start message.gas message.reservoir) := by
    simp only [rollbackOnError, Evm.onMeter, error_withStateGas, herr, Option.isSome_none,
      Bool.false_eq_true, ite_false]
  change _ = Except.ok (rollbackOnError prepared _) at hran
  rw [hkeep] at hran
  obtain ⟨ran, hran, hval⟩ : ∃ ran,
      processMessage (Meter := StateGasMeter) fork message prepared substate = .ok ran ∧
        ran.val = z.onMeter (StateGasMeter.start message.gas message.reservoir) := by
    revert hran
    cases processMessage (Meter := StateGasMeter) fork message prepared substate with
    | error e => intro h; cases h
    | ok ran => intro h; exact ⟨ran, rfl, Except.ok.inj h⟩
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
  refine ⟨prepared, deployed, ended, hprep, hset, hpcm, ?_, ?_, ?_, ?_⟩
  · rw [hended, hval]; exact herr
  · rw [hended]
  · rw [hended, hval]; exact hss
  · rw [hended]
    simp only [chargedMeter, StateGasMeter.holding, StateGasMeter.start, hg, hout, Nat.sub_sub]

/-! ## A creation whose frame reverts -/

/-- **A creation whose frame reverts ends with that revert.**

From Paris, a creation from no code address whose frame reverts ends so.
That holds for any lawful meter, from any state and substate where the frame starts.
A creation with value moves it before its frame, as the caller checked the balance.
The creation then reverts with no output, reads as the state before it, and rolls its gas back. -/
theorem processCreateMessage_of_revert {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .paris ≤ fork) {message : Message fork} {state : TransactionState}
    {substate : Substate} (hcodeAddress : message.codeAddress = none)
    -- A creation with value moves it from its caller, which checked its balance first.
    (hmove : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      message.shouldTransferValue = true → message.value ≠ 0 →
      ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
        .ok moved)
    -- From any state and substate, the frame of the creation reverts with no output and that gas.
    {g : Meter}
    (hrevert : ∀ S ss, ∃ stopped, runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty ∧ stopped.gas = g) :
    ∃ ended, processCreateMessage (Meter := Meter) fork message state substate = .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty ∧
      ended.val.gas = GasMeter.rollback g ∧ TransactionState.ReadsAs ended.val.state state := by
  have hparis : ¬fork < .paris := Nat.not_lt.mpr hfork
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have hstart : startState fork message prepared = prepared := by
    simp only [startState, hparis, ite_false]
  have noPrecompile : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  -- The message runs the frame, after the move of the value if any, and rolls it back.
  obtain ⟨stopped, hmap, herr, hout, hg⟩ : ∃ stopped : Evm fork Meter,
      (processMessage (Meter := Meter) fork message prepared substate).map Subtype.val =
        .ok (rollbackOnError prepared stopped) ∧
      stopped.error = some .revert ∧ stopped.output = .empty ∧ stopped.gas = g := by
    by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
    · obtain ⟨moved, hm⟩ := hmove prepared hprep transfers.1 transfers.2
      obtain ⟨stopped, hrun, herr, hout, hg⟩ := hrevert moved
        { substate with
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
      exact ⟨stopped, processMessage_map_val_value transfers (by rw [hstart]; exact hm)
        noPrecompile hrun, herr, hout, hg⟩
    · obtain ⟨stopped, hrun, herr, hout, hg⟩ := hrevert (startState fork message prepared) substate
      exact ⟨stopped, processMessage_map_val transfers noPrecompile hrun, herr, hout, hg⟩
  obtain ⟨ran, hran, hval⟩ : ∃ ran,
      processMessage (Meter := Meter) fork message prepared substate = .ok ran ∧
        ran.val = rollbackOnError prepared stopped := by
    revert hmap
    cases processMessage (Meter := Meter) fork message prepared substate with
    | error e => intro h; cases h
    | ok ran => intro h; exact ⟨ran, rfl, Except.ok.inj h⟩
  -- The rollback keeps the revert, the output, and rolls the meter back.
  have hsome : stopped.error.isSome = true := by rw [herr]; rfl
  have hrerr : ran.val.error = some .revert := by
    rw [hval]; simp only [rollbackOnError, hsome, ite_true]; exact herr
  -- A deposit after an error puts back the state before the creation.
  have hdep : depositCode fork state ran.val =
      .ok { ran.val with state := ran.val.state.restoreTxState state } := by
    simp only [depositCode, hrerr, Option.isSome_some, ite_true]
  have hpcm : processCreateMessage (Meter := Meter) fork message state substate =
      .ok ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩ :=
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩
  -- A creation that fails reads as the state before it.
  have hreads := EthLib.Execution.Transactions.processCreateMessage_reads_of_error hpcm
    (show ran.val.error.isSome = true by rw [hrerr]; rfl)
  refine ⟨_, hpcm, hrerr, ?_, ?_, hreads⟩
  · show ran.val.output = .empty
    rw [hval]; simp only [rollbackOnError, hsome, ite_true]; exact hout
  · show ran.val.gas = GasMeter.rollback g
    rw [hval]; simp only [rollbackOnError, herr, Option.isSome_some, ite_true, hg]

namespace Validator

/-- The execution gas of a creation from Glamsterdam: 139 for the initcode, 108 for the hash.

The hash covers the 18 words deposited.

So 247 in all. -/
def DEPLOY_EXEC_GAS : Nat := INITCODE_GAS + OPCODE_KECCAK256_PER_WORD * wordCount CODE_SIZE

/-- The state gas of a creation from Glamsterdam: 1530 for each of the 547 bytes deposited.

So 836910 in all. -/
def DEPLOY_STATE_GAS : Nat := CODE_SIZE * CPSB

private theorem ctor_fits : 18 ≤ INITCODE.size := by
  rw [INITCODE, NatCode.size_ofNat]
  decide +kernel

private theorem ctor_ops :
    CTOR_OPS.all (fun q => EthLib.Base.byteAtOrZero INITCODE q.1 == q.2) = true := by
  -- Each byte of the constructor is a byte of the number of the initcode.
  simp only [INITCODE, NatCode.byteAtOrZero_ofNat]
  decide +kernel

private theorem ctor_push1 : pushData INITCODE 1 1 = 14 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push2 : pushData INITCODE 4 2 = 547 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push3 : pushData INITCODE 8 1 = 18 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_dest : isValidJumpDest (validJumpDestinations INITCODE) 14 = true := by
  -- The walk along the opcodes of the number of the initcode lists the destination.
  rw [INITCODE, NatCode.isValidJumpDest_ofNat_iff]
  decide +kernel

/-- The initcode starts with the constructor that returns the 547 bytes of the runtime code. -/
theorem ctor : Ctor INITCODE 547 :=
  ⟨ctor_fits, ctor_ops, ctor_push1, ctor_push2, ctor_push3, ctor_dest⟩

/-- **A creation of the validator contract from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with no value ends with no error.
The new account then holds the runtime code, and the creation keeps the substate.
Its meter has paid 247 execution gas and 836910 state gas, the reservoir first. -/
theorem processCreateMessage_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0)
    -- The gas left pays 247 execution gas.
    (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays 836910 state gas.
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    -- The creation prepares the account, and sets the runtime code as its code.
    ∃ prepared deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      prepared.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- It ends with no error, that state and the same substate.
      ended.val.error = none ∧ ended.val.state = deployed ∧ ended.val.substate = substate ∧
      -- Its meter is the meter of the message, charged both gases.
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS := by
  have hsize : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have h := processCreateMessage_ctor (fork := fork) (runtime := CODE) (cost := INITCODE_GAS)
    (message := message) (state := state) (substate := substate) hglam ctor
    (fun _ _ _ _ hv hg => initcode_returns_code (Nat.le_trans (by decide) hglam) hv hg)
    (by decide +kernel) (by rw [hsize]; decide) hcode hcodeAddress hv
    (by rw [hsize]; exact hexec) (by rw [hsize]; exact hstate)
  rw [hsize] at h
  exact h

/-- **The validator contract is deployed from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with no value and enough gas ends with no error.
Its new account holds exactly the runtime code.
The creation uses exactly 836910 state gas. -/
theorem processCreateMessage_getAccountCode_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS ∧
      ended.val.gas.stateGasUsed = DEPLOY_STATE_GAS := by
  obtain ⟨_, deployed, ended, _, hset, hrun, herr, hstate', _, hgas⟩ :=
    processCreateMessage_stateGas hglam hcode hcodeAddress hv hexec hstate
  refine ⟨ended, hrun, herr, ?_, hgas, by rw [hgas]; exact stateGasUsed_chargedMeter _ _ _ _⟩
  rw [hstate', TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The initcode reverts on value, under the state gas meter.**

From Shapella, a run of the initcode under the state gas meter, with value, reverts with no output.
It keeps the state, the substate and the reservoir, and uses 20 execution gas. -/
theorem runFrame_initcode_reverts_stateGas (hfork : .shapella ≤ fork) {message : Message fork}
    {gas reservoir : Nat} {state : TransactionState} {substate : Substate}
    -- The frame runs the initcode, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hv : message.value ≠ 0) (hgas : 20 ≤ gas)
    -- The bound of the loop, and a runner of messages.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    (within : GasMeter.gasHeld (StateGasMeter.start gas reservoir) ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (StateGasMeter.start gas reservoir)) within =
          .ok stopped ∧
      stopped.running = false ∧ stopped.error = some .revert ∧ stopped.output = .empty ∧
      stopped.gas = StateGasMeter.start (gas - 20) reservoir ∧ stopped.state = state ∧
      stopped.substate = substate := by
  obtain ⟨z, ⟨hr, herr, hout, hg, hs, hss⟩, hrun⟩ :=
    runFrame_ctor hfork ctor hcode (initcode_reverts_of_value hfork hv hgas) within
  refine ⟨_, hrun, hr, herr, hout, ?_, hs, hss⟩
  simp only [Evm.onMeter, gas_withStateGas, StateGasMeter.holding, StateGasMeter.start, hg]

/-- **A creation of the validator contract with value reverts, under one counter.**

From Shapella, a creation that runs the initcode with value and 20 gas or more reverts.
The value moves first, as the caller checked the balance.
The creation ends with no output, reads as the state before it, and has 20 gas less. -/
theorem processCreateMessage_reverts_of_value (hfork : .shapella ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value ≠ 0) (hgas : 20 ≤ message.gas)
    -- A creation with value moves it from its caller, which checked its balance first.
    (hmove : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      message.shouldTransferValue = true →
      ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
        .ok moved) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty ∧
      ended.val.gas = message.gas - 20 ∧ TransactionState.ReadsAs ended.val.state state :=
  processCreateMessage_of_revert (Nat.le_trans (by decide) hfork) hcodeAddress
    (fun prepared hp ht _ => hmove prepared hp ht) fun S ss => by
      obtain ⟨stopped, hrun, -, herr, hout, hg, -, -⟩ :=
        (initcode_reverts_of_value hfork hv (gas := message.gas) (state := S) (substate := ss)
          (returnData := .empty) hgas).runFrame
          (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
      exact ⟨stopped, hrun, herr, hout, hg⟩

/-- **A creation of the validator contract with value reverts, under the state gas meter.**

From Shapella, a creation that runs the initcode with value and 20 gas or more reverts.
The value moves first, as the caller checked the balance.
The creation ends with no output, reads as the state before it, and keeps its reservoir.
It pays 20 execution gas and no state gas. -/
theorem processCreateMessage_reverts_of_value_stateGas (hfork : .shapella ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value ≠ 0) (hgas : 20 ≤ message.gas)
    -- A creation with value moves it from its caller, which checked its balance first.
    (hmove : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      message.shouldTransferValue = true →
      ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
        .ok moved) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate =
        .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty ∧
      ended.val.gas = StateGasMeter.start (message.gas - 20) message.reservoir ∧
      ended.val.gas.stateGasUsed = 0 ∧ TransactionState.ReadsAs ended.val.state state := by
  obtain ⟨ended, hpcm, herr, hout, hg, hreads⟩ :=
    processCreateMessage_of_revert (Nat.le_trans (by decide) hfork) hcodeAddress
      (fun prepared hp ht _ => hmove prepared hp ht) fun S ss => by
        obtain ⟨stopped, hrun, -, herr, hout, hg, -, -⟩ :=
          runFrame_initcode_reverts_stateGas hfork (state := S) (substate := ss)
            (runChild := processRunner fork message.gas) hcode hv hgas
            (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
        exact ⟨stopped, hrun, herr, hout, hg⟩
  -- A rollback of the meter of a message start gives it back.
  have hstart : GasMeter.rollback (StateGasMeter.start (message.gas - 20) message.reservoir) =
      StateGasMeter.start (message.gas - 20) message.reservoir := rfl
  rw [hstart] at hg
  exact ⟨ended, hpcm, herr, hout, hg, by
    rw [hg]; simp [StateGasMeter.stateGasUsed, StateGasMeter.start],
    hreads⟩

end Validator

namespace Builder

/-- The execution gas of a creation from Glamsterdam: 121 for the initcode, 90 for the hash.

The hash covers the 15 words deposited.

So 211 in all. -/
def DEPLOY_EXEC_GAS : Nat := INITCODE_GAS + OPCODE_KECCAK256_PER_WORD * wordCount CODE_SIZE

/-- The state gas of a creation from Glamsterdam: 1530 for each of the 477 bytes deposited.

So 729810 in all. -/
def DEPLOY_STATE_GAS : Nat := CODE_SIZE * CPSB

private theorem ctor_fits : 18 ≤ INITCODE.size := by
  rw [INITCODE, NatCode.size_ofNat]
  decide +kernel

private theorem ctor_ops :
    CTOR_OPS.all (fun q => EthLib.Base.byteAtOrZero INITCODE q.1 == q.2) = true := by
  -- Each byte of the constructor is a byte of the number of the initcode.
  simp only [INITCODE, NatCode.byteAtOrZero_ofNat]
  decide +kernel

private theorem ctor_push1 : pushData INITCODE 1 1 = 14 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push2 : pushData INITCODE 4 2 = 477 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_push3 : pushData INITCODE 8 1 = 18 := by
  -- The data of the PUSH is a shift and a remainder of the number of the initcode.
  rw [INITCODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel

private theorem ctor_dest : isValidJumpDest (validJumpDestinations INITCODE) 14 = true := by
  -- The walk along the opcodes of the number of the initcode lists the destination.
  rw [INITCODE, NatCode.isValidJumpDest_ofNat_iff]
  decide +kernel

/-- The initcode starts with the constructor that returns the 477 bytes of the runtime code. -/
theorem ctor : Ctor INITCODE 477 :=
  ⟨ctor_fits, ctor_ops, ctor_push1, ctor_push2, ctor_push3, ctor_dest⟩

/-- **A creation of the builder contract from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with no value ends with no error.
The new account then holds the runtime code, and the creation keeps the substate.
Its meter has paid 211 execution gas and 729810 state gas, the reservoir first. -/
theorem processCreateMessage_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0)
    -- The gas left pays 211 execution gas.
    (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    -- The reservoir, then the rest of the gas left, pays 729810 state gas.
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    -- The creation prepares the account, and sets the runtime code as its code.
    ∃ prepared deployed ended,
      prepareCreation fork state message.currentTarget = .ok prepared ∧
      prepared.setCode fork message.currentTarget CODE = .ok deployed ∧
      processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      -- It ends with no error, that state and the same substate.
      ended.val.error = none ∧ ended.val.state = deployed ∧ ended.val.substate = substate ∧
      -- Its meter is the meter of the message, charged both gases.
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS := by
  have hsize : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have h := processCreateMessage_ctor (fork := fork) (runtime := CODE) (cost := INITCODE_GAS)
    (message := message) (state := state) (substate := substate) hglam ctor
    (fun _ _ _ _ hv hg => initcode_returns_code (Nat.le_trans (by decide) hglam) hv hg)
    (by decide +kernel) (by rw [hsize]; decide) hcode hcodeAddress hv
    (by rw [hsize]; exact hexec) (by rw [hsize]; exact hstate)
  rw [hsize] at h
  exact h

/-- **The builder contract is deployed from Glamsterdam.**

From Glamsterdam, a creation that runs the initcode with no value and enough gas ends with no error.
Its new account holds exactly the runtime code.
The creation uses exactly 729810 state gas. -/
theorem processCreateMessage_getAccountCode_stateGas (hglam : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with no value and enough gas.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value = 0) (hexec : DEPLOY_EXEC_GAS ≤ message.gas)
    (hstate : DEPLOY_STATE_GAS ≤ message.reservoir + (message.gas - DEPLOY_EXEC_GAS)) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧
      ended.val.state.getAccountCode message.currentTarget = .ok CODE ∧
      ended.val.gas = chargedMeter (StateGasMeter.start message.gas message.reservoir)
        DEPLOY_EXEC_GAS DEPLOY_STATE_GAS ∧
      ended.val.gas.stateGasUsed = DEPLOY_STATE_GAS := by
  obtain ⟨_, deployed, ended, _, hset, hrun, herr, hstate', _, hgas⟩ :=
    processCreateMessage_stateGas hglam hcode hcodeAddress hv hexec hstate
  refine ⟨ended, hrun, herr, ?_, hgas, by rw [hgas]; exact stateGasUsed_chargedMeter _ _ _ _⟩
  rw [hstate', TransactionState.getAccountCode, (TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne

/-- **The initcode reverts on value, under the state gas meter.**

From Shapella, a run of the initcode under the state gas meter, with value, reverts with no output.
It keeps the state, the substate and the reservoir, and uses 20 execution gas. -/
theorem runFrame_initcode_reverts_stateGas (hfork : .shapella ≤ fork) {message : Message fork}
    {gas reservoir : Nat} {state : TransactionState} {substate : Substate}
    -- The frame runs the initcode, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hv : message.value ≠ 0) (hgas : 20 ≤ gas)
    -- The bound of the loop, and a runner of messages.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    (within : GasMeter.gasHeld (StateGasMeter.start gas reservoir) ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (StateGasMeter.start gas reservoir)) within =
          .ok stopped ∧
      stopped.running = false ∧ stopped.error = some .revert ∧ stopped.output = .empty ∧
      stopped.gas = StateGasMeter.start (gas - 20) reservoir ∧ stopped.state = state ∧
      stopped.substate = substate := by
  obtain ⟨z, ⟨hr, herr, hout, hg, hs, hss⟩, hrun⟩ :=
    runFrame_ctor hfork ctor hcode (initcode_reverts_of_value hfork hv hgas) within
  refine ⟨_, hrun, hr, herr, hout, ?_, hs, hss⟩
  simp only [Evm.onMeter, gas_withStateGas, StateGasMeter.holding, StateGasMeter.start, hg]

/-- **A creation of the builder contract with value reverts, under one counter.**

From Shapella, a creation that runs the initcode with value and 20 gas or more reverts.
The value moves first, as the caller checked the balance.
The creation ends with no output, reads as the state before it, and has 20 gas less. -/
theorem processCreateMessage_reverts_of_value (hfork : .shapella ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value ≠ 0) (hgas : 20 ≤ message.gas)
    -- A creation with value moves it from its caller, which checked its balance first.
    (hmove : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      message.shouldTransferValue = true →
      ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
        .ok moved) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty ∧
      ended.val.gas = message.gas - 20 ∧ TransactionState.ReadsAs ended.val.state state :=
  processCreateMessage_of_revert (Nat.le_trans (by decide) hfork) hcodeAddress
    (fun prepared hp ht _ => hmove prepared hp ht) fun S ss => by
      obtain ⟨stopped, hrun, -, herr, hout, hg, -, -⟩ :=
        (initcode_reverts_of_value hfork hv (gas := message.gas) (state := S) (substate := ss)
          (returnData := .empty) hgas).runFrame
          (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
      exact ⟨stopped, hrun, herr, hout, hg⟩

/-- **A creation of the builder contract with value reverts, under the state gas meter.**

From Shapella, a creation that runs the initcode with value and 20 gas or more reverts.
The value moves first, as the caller checked the balance.
The creation ends with no output, reads as the state before it, and keeps its reservoir.
It pays 20 execution gas and no state gas. -/
theorem processCreateMessage_reverts_of_value_stateGas (hfork : .shapella ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The creation runs the initcode, from no code address, with value and 20 gas or more.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hv : message.value ≠ 0) (hgas : 20 ≤ message.gas)
    -- A creation with value moves it from its caller, which checked its balance first.
    (hmove : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      message.shouldTransferValue = true →
      ∃ moved, prepared.moveEther fork message.caller message.currentTarget message.value =
        .ok moved) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate =
        .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty ∧
      ended.val.gas = StateGasMeter.start (message.gas - 20) message.reservoir ∧
      ended.val.gas.stateGasUsed = 0 ∧ TransactionState.ReadsAs ended.val.state state := by
  obtain ⟨ended, hpcm, herr, hout, hg, hreads⟩ :=
    processCreateMessage_of_revert (Nat.le_trans (by decide) hfork) hcodeAddress
      (fun prepared hp ht _ => hmove prepared hp ht) fun S ss => by
        obtain ⟨stopped, hrun, -, herr, hout, hg, -, -⟩ :=
          runFrame_initcode_reverts_stateGas hfork (state := S) (substate := ss)
            (runChild := processRunner fork message.gas) hcode hv hgas
            (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
        exact ⟨stopped, hrun, herr, hout, hg⟩
  -- A rollback of the meter of a message start gives it back.
  have hstart : GasMeter.rollback (StateGasMeter.start (message.gas - 20) message.reservoir) =
      StateGasMeter.start (message.gas - 20) message.reservoir := rfl
  rw [hstart] at hg
  exact ⟨ended, hpcm, herr, hout, hg, by
    rw [hg]; simp [StateGasMeter.stateGasUsed, StateGasMeter.start],
    hreads⟩

end Builder

end PqRegistrationsFv
