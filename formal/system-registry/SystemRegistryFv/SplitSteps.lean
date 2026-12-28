module

public import SystemRegistryFv.Messages

/-!
# One write under the state gas meter, with execution gas and reservoir apart

- The gas left covers the execution gas of SSTORE.
- With the reservoir, it also covers the state gas of one new slot, by EIP-8037.
- Before the write, a run draws no state gas, so its reservoir stays.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
  {stack : List U256} {size : Nat}

/-! ## The write -/

/-- A running frame of `code` at `pc`, with `stack` and memory of `size` bytes, and no error.

The current account exists, so SSTORE can write to it. -/
def AtWritable (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (size : Nat) (evm : Evm fork StateGasMeter) : Prop :=
  evm.code = code ∧ evm.validJumpDestinations = validJumpDestinations code ∧
    evm.message = message ∧ evm.pc = pc ∧ evm.stack.val = stack ∧ evm.memory.size = size ∧
    evm.running = true ∧ evm.error = none ∧
    (evm.state.getAccountOptional message.currentTarget).isSome = true

/-- The meter covers `E` execution gas, and the state gas of `k` new slots besides. -/
def Budget (k E : Nat) (meter : StateGasMeter) : Prop :=
  -- The gas left covers the execution gas.
  E ≤ meter.gasLeft ∧
    -- The gas left and the reservoir together cover it and the state gas of the slots.
    E + STORAGE_SET_STATE_GAS * k ≤ meter.gasLeft + meter.reservoir

/-- Such a frame, whose meter covers the budget. -/
def AtWithBudget (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (size k E : Nat) (evm : Evm fork StateGasMeter) : Prop :=
  AtWritable code message pc stack size evm ∧ Budget k E evm.gas

/-- A charge of execution gas within the gas left takes it from the gas left only. -/
theorem StateGasMeter.charge_of_le {meter : StateGasMeter} {cost : Nat}
    (h : cost ≤ meter.gasLeft) :
    GasMeter.charge meter cost = .ok { meter with gasLeft := meter.gasLeft - cost } := by
  change StateGasMeter.charge _ _ = _
  simp [StateGasMeter.charge, Nat.not_lt.mpr h]

/-- STOP ends the frame with no error. -/
theorem stopS {k E : Nat} (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    Hoare fork (AtWithBudget code message pc stack size k E)
      fun evm => evm.running = false ∧ evm.error = none := by
  refine Triple.of_step fun evm ⟨⟨hcode, _, _, hpc, _, _, hr, he, _⟩, _⟩ =>
    ⟨{ evm with running := false, pc := evm.pc + 1 }, ?_, rfl, he⟩
  refine Step.of_code (op := .stop) hr hcode hpc hlt hbyte
    (ofByte_of_decode rfl (Fork.frontier_le _)) ?_ (stopStep_eq evm)
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- From Glamsterdam, SSTORE pays at most 12,100 execution gas. -/
theorem sstoreCost_le_glamsterdam (hfork : .glamsterdam ≤ fork) (original current new : U256)
    (access : AccessKind) : sstoreCost fork original current new access ≤ 12100 := by
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) hfork
  have hg : fork ≥ .glamsterdam := hfork
  unfold sstoreCost sstoreCase
  simp only [hi, hg, ↓reduceIte]
  split <;> rename_i h <;> split at h <;> (try split at h) <;> cases h <;> cases access <;>
    decide

/-- SSTORE charges the state gas of one new slot or none. -/
theorem sstoreStateGas_le (original current new : U256) :
    sstoreStateGas fork original current new ≤ STORAGE_SET_STATE_GAS := by
  unfold sstoreStateGas
  split <;> omega

/-- The meter after the refill, the price and the state gas of SSTORE keeps the budget.

It spends 12,100 of the execution gas and one slot of state gas, from the reservoir first. -/
theorem budget_sstore {meter : StateGasMeter} {refill cost state k E E' : Nat}
    (hb : Budget (k + 1) E meter) (hcost : cost ≤ 12100) (hstate : state ≤ STORAGE_SET_STATE_GAS)
    (hE : E' + 12100 ≤ E) :
    cost ≤ (meter.refill refill).gasLeft ∧
      ∃ after, StateGasMeter.chargeState
          { meter.refill refill with gasLeft := (meter.refill refill).gasLeft - cost } state =
        .ok after ∧ Budget k E' after := by
  obtain ⟨b1, b2⟩ := hb
  rw [Nat.mul_succ] at b2
  have hr : meter.gasLeft + meter.reservoir ≤
      (meter.refill refill).gasLeft + (meter.refill refill).reservoir := by
    simp only [StateGasMeter.refill]
    omega
  have hg : meter.gasLeft ≤ (meter.refill refill).gasLeft := by
    simp only [StateGasMeter.refill]
    omega
  refine ⟨by omega, ?_⟩
  generalize meter.refill refill = m at hr hg
  unfold StateGasMeter.chargeState
  by_cases h : state ≤ m.reservoir
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    unfold Budget
    simp only
    omega
  · have h2 : state ≤ m.reservoir + (m.gasLeft - cost) := by omega
    simp only [h, h2, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    unfold Budget
    simp only
    omega

/-- From Glamsterdam, SSTORE in a frame that may write spends 12,100 and one slot of state gas.

- The 12,100 of the budget keep the gas left above the stipend of 2300.
- The memory stays, and so does the empty output. -/
theorem sstoreS_kept {memory : ByteArray} {k E E' : Nat} {key new : U256}
    {rest : List U256} (hfork : .glamsterdam ≤ fork)
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (hE : E' + 12100 ≤ E) :
    Hoare fork
      (fun evm => AtWithBudget code message pc (key :: new :: rest) memory.size (k + 1) E evm ∧
        evm.memory = memory ∧ evm.output = .empty)
      (fun evm => AtWithBudget code message (pc + 1) rest memory.size k E' evm ∧
        evm.memory = memory ∧ evm.output = .empty) := by
  refine Triple.of_step fun evm
    ⟨⟨⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩, hb⟩, hmem, hout⟩ => ?_
  have b1 := hb.1
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) hfork
  have hg : fork ≥ .glamsterdam := hfork
  have hber : fork ≥ .berlin := Nat.le_trans (by decide) hfork
  obtain ⟨state', hset⟩ := TransactionState.exists_setStorage (U256.toBeBytes key) new
    (tx := evm.state.recordStorageRead evm.message.currentTarget (U256.toBeBytes key))
    (by rw [(TransactionState.recordStorageRead_reads evm.state _ evm.message.currentTarget _
      (U256.toBeBytes key) default).1, hm]; exact ha)
  obtain ⟨hcl, after, hstate, hb3⟩ := budget_sstore (meter := evm.gas)
    (refill := sstoreStateRefill fork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new)
    hb (sstoreCost_le_glamsterdam hfork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
      (AccessKind.of (U256.toBeBytes key)
        (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)))
    (sstoreStateGas_le (fork := fork)
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new) hE
  have hstip : ¬(evm.gas.gasLeft ≤ CALL_STIPEND) := by
    simp only [CALL_STIPEND]
    omega
  rcases evm with ⟨pc0, ⟨l, hl⟩, memory0, code0, valid, gas, running, message0, output,
    returnData, state, substate, error⟩
  simp only at hst hcode hj hm hpc hsz hr he ha hset hstate hb3 hcl hstip hmem hout
  subst hst hm
  refine ⟨?_, Step.of_code (op := .sstore) (run := sstoreStep) hr hcode hpc hlt hbyte
    (ofByte_of_decode rfl (Fork.frontier_le _)) (by simp [instruction, stackOnlyStep,
      controlFlowStep, memoryDataStep, returnOpStep, environmentStep, accountStep, storageStep,
      HOrElse.hOrElse, OrElse.orElse, Option.orElse]) ?_, ?_⟩
  rotate_left
  · have hc2 := StateGasMeter.charge_of_le hcl
    simp [sstoreStep, EthLib.Execution.Evm.popWord, Stack.pop, bind, Except.bind, pure,
      Except.pure, hi, hg,
      GasMeter.gasLeft, hstip, accessStorageKey, hber, recordStorageRead, keepReads,
      refillStateGas, chargeGas, chargeStateGas, hstatic, Except.mapError, advance]
    rw [show ∀ m r, GasMeter.refill m r = StateGasMeter.refill m r from fun _ _ => rfl, hc2]
    dsimp only
    rw [show ∀ m r, GasMeter.chargeState m r = StateGasMeter.chargeState m r from fun _ _ => rfl,
      hstate]
    dsimp only
    rw [hstatic]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hset]
  · refine ⟨⟨⟨hcode, hj, rfl, by simp only [hpc], rfl, hsz, hr, he, ?_⟩, hb3⟩, hmem, hout⟩
    simp only
    rw [TransactionState.getAccountOptional_setStorage hset,
      (TransactionState.recordStorageRead_reads state _ message0.currentTarget _
        (U256.toBeBytes key) default).1]
    exact ha

/-! ## The run up to the write -/

/-- The meter `b` keeps the grant and the committed spill of the meter `a`. -/
abbrev GrantKept (a b : StateGasMeter) : Prop :=
  b.grant = a.grant ∧ b.committed = a.committed

/-- Each step under the state gas meter keeps its grant and its committed spill. -/
theorem grantKept_stepBy {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    {a b : Evm fork StateGasMeter} (h : StepBy fork bound runChild a b) :
    GrantKept a.gas b.gas := by
  cases h with
  | step hs =>
    cases hs with
    | next _ hstep => exact StateGasMeter.meterRules.step (C := fun _ _ _ => True) hstep
    | halt => exact StateGasMeter.meterRules.exhaust _
  | child _ hstep _ _ hres =>
    exact (StateGasMeter.meterRules.step (C := fun _ _ _ => True) hstep).2 _ _ hres trivial
  | childHalt => exact StateGasMeter.meterRules.exhaust _

/-- A meter with the ledger, the grant and the committed spill of a start.

Over the same fresh slots, its reservoir is at least that of the start, less its spill. -/
theorem reservoir_le_of_ledger {meter m : StateGasMeter} {n : Nat}
    (hl : m.stateGasUsed - STORAGE_SET_STATE_GAS * (n : Int) =
      meter.stateGasUsed - STORAGE_SET_STATE_GAS * (n : Int))
    (hk : GrantKept meter m) : meter.reservoir - meter.spill ≤ m.reservoir := by
  obtain ⟨hg, hc⟩ := hk
  unfold StateGasMeter.stateGasUsed at hl
  rw [hg, hc] at hl
  omega

/-- From Glamsterdam, a triple of code with no message lifts to the state gas meter.

- The run reaches a frame that covers a frame of the postcondition.
- That frame has the state gas ledger of the start, when it has no error.
- Its meter keeps the grant and the committed spill of the start. -/
theorem lift_split (hfork : .glamsterdam ≤ fork) {P Q : Evm fork Nat → Prop}
    (h : Hoare fork P Q)
    -- Each frame of the precondition has checked code, its flags, an opcode position, no error.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A start frame that covers a frame of the precondition, of code that the ledger follows.
    {bound : Nat} {start : Evm fork StateGasMeter} (covered : Covered P start)
    (code : LedgerCode start.code = true) (within : GasMeter.gasHeld start.gas ≤ bound) :
    ∃ after, Reaches (StepBy fork bound (processRunner fork bound)) start after ∧
      (∃ low, Q low ∧ MeterCovers low after) ∧
      (after.error = none → slotLedger after = slotLedger start) ∧
      GrantKept start.gas after.gas := by
  have lifted := HoareOn.meterCoversWith (callee := fun _ _ _ => True) (S := fun _ _ => False)
    (calleeH := fun caller message child =>
      StaticMessage caller.state message → ChildLedger caller message child)
    (HoareOn.of_hoare h) ready ends (fun _ _ _ _ _ _ _ _ _ => trivial)
    (J := fun a => LedgerAt (slotLedger start) a ∧ GrantKept start.gas a.gas)
    fun meets _ _ _ ready running covers step hj =>
      ⟨ledgerAt_stepBy hfork (fun _ _ _ h => h) _ meets ready running covers step hj.1,
        StateGasMeter.meterRules.trans hj.2 (grantKept_stepBy step)⟩
  obtain ⟨after, reach, hend⟩ := lifted bound (processRunner fork bound)
    (processRunner_childLedger hfork bound) start
    ⟨covered, ⟨code, fun _ => rfl⟩, StateGasMeter.meterRules.refl _⟩ within
  rcases hend with ⟨hq, hl, hk⟩ | ⟨-, caller, msg, _, sent, ⟨_, _, _, _, hS⟩, -⟩
  · exact ⟨after, reach, hq, hl.2, hk⟩
  · exact hS.elim

end SystemRegistryFv
