module

public import PqRegistrationsFv.LiveMeter
public import EthLib.Execution.Proofs.Evm.Call.MeterRules

/-!
# Straight code under the state gas meter, with execution gas and reservoir apart

- A frame carries two budgets: execution gas `E`, and room for `k` new slots more.
- The gas left covers `E`, and with the reservoir it covers `E` and the state gas of `k` slots.
- Each opcode that charges only execution gas spends from `E`.
- SSTORE from Glamsterdam spends from `E` and one slot of state gas, wherever it draws it.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
  {stack : List U256} {size : Nat}

/-! ## The execution gas of the add paths -/

/-- The execution gas that a call of the validator contract may need, state gas apart: 110,000.

- Up to the enqueue, at most 25,842:
  - the head with its cold SLOAD, 2,200;
  - the checks of the size and the PQ data, 44;
  - the check with the cold call and the verifier, 23,567;
  - the sweep, 31.
- The enqueue, at most 80,000:
  - six SSTOREs from Glamsterdam, at most 12,100 each, a cold access and a write;
  - its SLOAD, memory, copy, LOG0 and stack opcodes, under 7,400.
- 25,842 + 80,000 = 105,842 is rounded up to 110,000. -/
def EXEC_GAS_VALIDATOR : Nat := 110000

/-- The execution gas that a call of the builder contract may need, state gas apart: 100,000.

- Up to the enqueue, at most 25,801:
  - the head with its cold SLOAD, 2,200;
  - the size check, 21;
  - the check with the cold call and the verifier, 23,567;
  - the jump, 13.
- The enqueue, at most 70,000:
  - five SSTOREs from Glamsterdam, at most 12,100 each, a cold access and a write;
  - its SLOAD, memory, copy, LOG0 and stack opcodes, under 9,500.
- 25,801 + 70,000 = 95,801 is rounded up to 100,000. -/
def EXEC_GAS_BUILDER : Nat := 100000

/-! ## The frames -/

/-- A running frame of `code` at `pc`, with `stack` and memory of `size` bytes, and no error.

The current account exists, so SSTORE can write to it. -/
def AtF (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256) (size : Nat)
    (evm : Evm fork StateGasMeter) : Prop :=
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

/-- A frame of `AtF` whose meter covers the budget. -/
def AtS (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256) (size : Nat)
    (k E : Nat) (evm : Evm fork StateGasMeter) : Prop :=
  AtF code message pc stack size evm ∧ Budget k E evm.gas

/-- A frame of `AtS` keeps it on a smaller budget of execution gas. -/
theorem AtS.mono {k E E' : Nat} {evm : Evm fork StateGasMeter}
    (h : AtS code message pc stack size k E evm) (hE : E' ≤ E) :
    AtS code message pc stack size k E' evm :=
  ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩

/-- A triple from a frame of `AtS` holds from more execution gas, and a memory size equal to it.

It lets a run name its memory size and its budget by numbers again. -/
theorem AtS.reset {k E E' size' : Nat} {Q : Evm fork StateGasMeter → Prop}
    (hs : size = size') (hE : E' ≤ E) (h : Hoare fork (AtS code message pc stack size' k E') Q) :
    Hoare fork (AtS code message pc stack size k E) Q :=
  Triple.consequence h (fun _ h' => hs ▸ h'.mono hE) fun _ h' => h'

/-- A charge of execution gas within the gas left takes it from the gas left only. -/
theorem StateGasMeter.charge_of_le {meter : StateGasMeter} {cost : Nat}
    (h : cost ≤ meter.gasLeft) :
    GasMeter.charge meter cost = .ok { meter with gasLeft := meter.gasLeft - cost } := by
  change StateGasMeter.charge _ _ = _
  simp [StateGasMeter.charge, Nat.not_lt.mpr h]

/-! ## The opcodes that charge only execution gas -/

/-- One opcode that pays at most `C`, then gives a frame of `P'`, with `C` spent from `E`. -/
theorem paysS' {P' : Evm fork StateGasMeter → Prop} {k E E' C : Nat} {byte : UInt8} {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run) (hE : E' + C ≤ E)
    (ran : ∀ evm, AtF code message pc stack size evm → ∃ cost next, cost ≤ C ∧
      run evm = (GasMeter.charge evm.gas cost).map next ∧
      ∀ gas, (next gas).gas = gas ∧ P' (next gas)) :
    Hoare fork (AtS code message pc stack size k E) fun evm => P' evm ∧ Budget k E' evm.gas := by
  refine Triple.of_step fun evm ⟨hat, hb⟩ => ?_
  obtain ⟨cost, next, hc, hran, hnext⟩ := ran evm hat
  obtain ⟨hcode, -, -, hpc, -, -, hrunning, -⟩ := hat
  obtain ⟨b1, b2⟩ := hb
  have hle : cost ≤ evm.gas.gasLeft := by omega
  obtain ⟨hg, hat'⟩ := hnext { evm.gas with gasLeft := evm.gas.gasLeft - cost }
  refine ⟨next { evm.gas with gasLeft := evm.gas.gasLeft - cost },
    Step.of_code hrunning hcode hpc hlt hbyte decoded hrun ?_, hat', ?_, ?_⟩
  · rw [hran, StateGasMeter.charge_of_le hle]
    rfl
  · rw [hg]
    simp only
    omega
  · rw [hg]
    simp only
    omega

/-- One opcode that pays at most `C`, then gives the frame of `AtF` after it.

It spends `C` of the execution gas of the budget. -/
theorem paysS {pc' : Nat} {stack' : List U256} {size' k E E' C : Nat} {byte : UInt8} {op : Op}
    {run : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run) (hE : E' + C ≤ E)
    (ran : ∀ evm, AtF code message pc stack size evm → ∃ cost next, cost ≤ C ∧
      run evm = (GasMeter.charge evm.gas cost).map next ∧
      ∀ gas, (next gas).gas = gas ∧ AtF code message pc' stack' size' (next gas)) :
    Hoare fork (AtS code message pc stack size k E) (AtS code message pc' stack' size' k E') :=
  paysS' hlt hbyte decoded hrun hE ran

/-- PUSHn pushes the word that follows it in the code; PUSH0 pushes zero. -/
theorem pushS {n : Fin 33} {byte : UInt8} {k E E' : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some (.push n))
    (room : stack.length < STACK_LIMIT)
    (hE : E' + (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) ≤ E) :
    Hoare fork (AtS code message pc stack size k E)
      (AtS code message (pc + (1 + n)) (pushData code pc n :: stack) size k E') :=
  paysS hlt hbyte decoded (instruction_push n) hE
    fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, pushN_of_length_lt (by rw [hst]; exact room),
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], by simp only [hcode, hpc, hst], hsz, hr,
          he, ha⟩⟩

/-- JUMPDEST only pays. -/
theorem jumpdestS {k E E' : Nat} (hlt : pc < code.size) (hbyte : code[pc] = 0x5b)
    (hE : E' + OPCODE_JUMPDEST ≤ E) :
    Hoare fork (AtS code message pc stack size k E)
      (AtS code message (pc + 1) stack size k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_jumpdest hE
    fun evm ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, jumpdestStep_eq evm,
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], hst, hsz, hr, he, ha⟩⟩

/-- DUP(n + 1) copies the word `x` at depth `n`. -/
theorem dupS {n : Fin 16} {byte : UInt8} {x : U256} {k E E' : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.dup n))
    (hx : stack[n.val]? = some x)
    (room : stack.length < STACK_LIMIT) (hE : E' + OPCODE_DUP ≤ E) :
    Hoare fork (AtS code message pc stack size k E)
      (AtS code message (pc + 1) (x :: stack) size k E') :=
  paysS hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _))
    (instruction_dup n) hE fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, dupN_of_getElem? (by rw [hst]; exact hx) (by rw [hst]; exact room),
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], by simp only [hst], hsz, hr, he, ha⟩⟩

/-- SWAP(n + 1) exchanges the top word with the word `x` below it at depth `n + 1`. -/
theorem swapS {n : Fin 16} {byte : UInt8} {top x : U256} {rest : List U256} {k E E' : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.decode byte = some (.swap n))
    (hx : rest[n.val]? = some x) (hE : E' + OPCODE_SWAP ≤ E) :
    Hoare fork (AtS code message pc (top :: rest) size k E)
      (AtS code message (pc + 1) (x :: rest.set n.val top) size k E') :=
  paysS hlt hbyte (ofByte_of_decode decoded (Fork.frontier_le _)) (op := .swap n)
    (by simp [instruction, stackOnlyStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse]) hE
    fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, swapN_of_getElem? hst hx,
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], rfl, hsz, hr, he, ha⟩⟩

/-- An opcode of two words in, one word out, at the price `cost`. -/
theorem binaryS {f : U256 → U256 → U256} {cost : Nat} {byte : UInt8} {op : Op}
    {x y : U256} {rest : List U256} {k E E' : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some (binaryOp (Meter := StateGasMeter) cost f))
    (hE : E' + cost ≤ E) :
    Hoare fork (AtS code message pc (x :: y :: rest) size k E)
      (AtS code message (pc + 1) (f x y :: rest) size k E') :=
  paysS hlt hbyte decoded hrun hE fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
    ⟨_, _, Nat.le_refl _, binaryOp_cons hst,
      fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], rfl, hsz, hr, he, ha⟩⟩

/-- CALLER pushes the caller of the message. -/
theorem callerS {k E E' : Nat} (hlt : pc < code.size) (hbyte : code[pc] = 0x33)
    (room : stack.length < STACK_LIMIT) (hE : E' + OPCODE_CALLER ≤ E) :
    Hoare fork (AtS code message pc stack size k E)
      (AtS code message (pc + 1) (message.caller.toU256 :: stack) size k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_caller hE
    fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, readFrame_of_length_lt (by rw [hst]; exact room),
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], by simp only [hst, hm], hsz, hr, he,
          ha⟩⟩

/-- CALLDATALOAD reads the word of the call data at the top offset. -/
theorem calldataloadS {start : U256} {rest : List U256} {k E E' : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x35) (hE : E' + OPCODE_CALLDATALOAD ≤ E) :
    Hoare fork (AtS code message pc (start :: rest) size k E)
      (AtS code message (pc + 1) (loadWord message.calldata start.toNat 32 :: rest) size k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_calldataload hE
    fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ =>
      ⟨_, _, Nat.le_refl _, calldataloadStep_cons hst,
        fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], by simp only [hm], hsz, hr, he, ha⟩⟩

/-- The access to a slot changes only the substate of the frame. -/
theorem accessStorageKey_snd_eq {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter)
    (address : Address) (key : EthLib.Base.Bytes32) :
    (accessStorageKey evm address key).2 =
      { evm with substate := (accessStorageKey evm address key).2.substate } := by
  unfold accessStorageKey
  split <;> rfl

/-- SLOAD reads a word of storage, for at most 2100 gas. -/
theorem sloadS {key : U256} {rest : List U256} {k E E' : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x54) (hE : E' + 2100 ≤ E) :
    Hoare fork (AtS code message pc (key :: rest) size k E)
      (fun evm => ∃ w, AtS code message (pc + 1) (w :: rest) size k E' evm) := by
  refine Triple.consequence (paysS' (P' := fun evm => ∃ w,
      AtF code message (pc + 1) (w :: rest) size evm) hlt hbyte
    (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_sload hE ?_) (fun _ h => h)
    fun _ ⟨⟨w, h⟩, hb⟩ => ⟨w, h, hb⟩
  intro evm ⟨hcode, hj, hm, hpc, hst, hsz, hrunning, he, ha⟩
  have h := sloadStep_cons (fork := fork) hst
  dsimp only at h
  rw [accessStorageKey_snd_eq] at h
  refine ⟨_, _, ?_, h, fun gas => ⟨rfl, _, hcode, hj, hm, by simp only [hpc], rfl, hsz,
    hrunning, he, ?_⟩⟩
  · unfold sloadCost
    split
    · split <;> decide
    · split
      · decide
      · split <;> decide
  · simp only
    rw [(TransactionState.recordStorageRead_reads _ _ message.currentTarget _
      (U256.toBeBytes key) default).1]
    exact ha

/-- MSTORE writes a word at `start`, in memory grown for it. -/
theorem mstoreS {start value : U256} {rest : List U256} {k E E' : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52)
    (hfit : start.toNat + 32 ≤ size + (extendMemory size [(start, 32)]).expandBy)
    (hE : E' + (OPCODE_MSTORE_BASE +
      (extendMemory size [(start, 32)]).cost) ≤ E) :
    Hoare fork (AtS code message pc (start :: value :: rest) size k E)
      (AtS code message (pc + 1) rest (size + (extendMemory size [(start, 32)]).expandBy) k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_mstore hE
    fun _ ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ => by
      have h := mstoreStep_cons hst
      dsimp only at h
      rw [hsz] at h
      refine ⟨_, _, Nat.le_refl _, h, fun _ => ⟨rfl, hcode, hj, hm, by simp only [hpc], rfl, ?_,
        hr, he, ha⟩⟩
      simp only
      rw [size_memoryWrite_of_fit, size_memoryExtend, hsz]
      rw [size_memoryExtend, hsz, size_wordBytes]
      exact fun _ => hfit

/-- CALLDATACOPY copies `n` bytes of the call data to `start`, in memory grown for them. -/
theorem calldatacopyS {start offset n : U256} {rest : List U256} {k E E' : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37)
    (hfit : start.toNat + n.toNat ≤ size + (extendMemory size [(start, n)]).expandBy)
    (hE : E' + (OPCODE_CALLDATACOPY_BASE +
      OPCODE_COPY_PER_WORD * wordCount n.toNat + (extendMemory size [(start, n)]).cost) ≤ E) :
    Hoare fork (AtS code message pc (start :: offset :: n :: rest) size k E)
      (AtS code message (pc + 1) rest (size + (extendMemory size [(start, n)]).expandBy) k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) instruction_calldatacopy hE
    fun evm ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ => by
      have h := copyToMemory_cons (base := OPCODE_CALLDATACOPY_BASE)
        (data := evm.message.calldata) hst
      dsimp only at h
      rw [hsz] at h
      refine ⟨_, _, Nat.le_refl _, h, fun _ => ⟨rfl, hcode, hj, hm,
        by simp only [hpc], rfl, ?_, hr, he, ha⟩⟩
      simp only
      rw [size_memoryWrite_of_fit, size_memoryExtend, hsz]
      rw [size_memoryExtend, hsz]
      intro _
      simpa [bufferRead_length] using hfit

/-- LOG0 in a frame that may write logs a range of memory already grown. -/
theorem log0S {start n : U256} {rest : List U256} {k E E' : Nat} (hlt : pc < code.size)
    (hbyte : code[pc] = 0xa0) (hstatic : message.isStatic = false)
    (hgrow : (extendMemory size [(start, n)]).expandBy = 0)
    (hE : E' + (logCost 0 n + (extendMemory size [(start, n)]).cost) ≤ E) :
    Hoare fork (AtS code message pc (start :: n :: rest) size k E)
      (AtS code message (pc + 1) rest size k E') :=
  paysS hlt hbyte (ofByte_of_decode rfl (Fork.frontier_le _)) (op := .log 0) (run := logStep 0)
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
      HOrElse.hOrElse, OrElse.orElse, Option.orElse]) hE
    fun evm ⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩ => by
      refine ⟨_, ?_, Nat.le_refl _, ?_, ?_⟩
      rotate_left
      · have h := logStep_cons (words := []) (rest := rest) hst
        simp only [List.length_nil] at h
        rw [h, hm, hstatic, hsz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bind_pure_comp (m := Except EvmError) _ _
      · intro _
        refine ⟨rfl, hcode, hj, rfl, by simp only [hpc], rfl, ?_, hr, he, ha⟩
        simp only [size_memoryExtend, hsz, hgrow, Nat.add_zero]

/-- STOP ends the frame with no error. -/
theorem stopS {k E : Nat} (hlt : pc < code.size) (hbyte : code[pc] = 0x00) :
    Hoare fork (AtS code message pc stack size k E)
      fun evm => evm.running = false ∧ evm.error = none := by
  refine Triple.of_step fun evm ⟨⟨hcode, _, _, hpc, _, _, hr, he, _⟩, _⟩ =>
    ⟨{ evm with running := false, pc := evm.pc + 1 }, ?_, rfl, he⟩
  refine Step.of_code (op := .stop) hr hcode hpc hlt hbyte
    (ofByte_of_decode rfl (Fork.frontier_le _)) ?_ (stopStep_eq evm)
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-! ## SSTORE -/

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

The 12,100 of the budget keep the gas left above the stipend of 2300. -/
theorem sstoreS (hfork : .glamsterdam ≤ fork) {key new : U256} {rest : List U256} {k E E' : Nat}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (hE : E' + 12100 ≤ E) :
    Hoare fork (AtS code message pc (key :: new :: rest) size (k + 1) E)
      (AtS code message (pc + 1) rest size k E') := by
  refine Triple.of_step fun evm ⟨⟨hcode, hj, hm, hpc, hst, hsz, hr, he, ha⟩, hb⟩ => ?_
  have hb' := hb
  obtain ⟨b1, -⟩ := hb'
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
  rcases evm with ⟨pc0, ⟨l, hl⟩, memory, code0, valid, gas, running, message0, output,
    returnData, state, substate, error⟩
  simp only at hst hcode hj hm hpc hsz hr he ha hset hstate hb3 hcl hstip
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
  · refine ⟨⟨hcode, hj, rfl, by simp only [hpc], rfl, hsz, hr, he, ?_⟩, hb3⟩
    simp only
    rw [TransactionState.getAccountOptional_setStorage hset,
      (TransactionState.recordStorageRead_reads state _ message0.currentTarget _
        (U256.toBeBytes key) default).1]
    exact ha

/-! ## The run up to the straight code -/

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

/-- The verifier assumption, and the ledger of state gas for each static message. -/
abbrev CalleeSplit (caller : Evm fork StateGasMeter) (message : Message fork)
    (child : Evm fork StateGasMeter) : Prop :=
  VerifiesMeter xmssVerdict caller message child ∧
    (StaticMessage caller.state message → ChildLedger caller message child)

/-- From Glamsterdam, the interpreter meets the verifier assumption and the ledger. -/
theorem meetsOk_calleeSplit (hfork : .glamsterdam ≤ fork) (bound : Nat) :
    MeetsOk CalleeSplit (processRunner (Meter := StateGasMeter) fork bound) :=
  fun caller message lt child ran =>
    ⟨(meets_verifiesMeter_xmss (Nat.le_trans (by decide) hfork) bound).meetsOk caller message lt
      child ran, processRunner_childLedger hfork bound caller message lt child ran⟩

/-- **From Glamsterdam, a triple of the contracts under one counter lifts to the meter.**

- The run is under the state gas meter and its interpreter, with the leanXMSS verifier.
- It reaches a frame that covers a frame of the postcondition.
- That frame has the ledger of state gas of the start, when it has no error.
- Its meter keeps the grant and the committed spill of the start. -/
theorem lift_split (hfork : .glamsterdam ≤ fork) {P Q : Evm fork Nat → Prop}
    -- The triple under one counter, whose runner may fail only on the verifier.
    (h : HoareOn fork (VerifiesUpToGas xmssVerdict) VerifierMessage P Q)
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
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have lifted := HoareOn.meterCoversWith (calleeH := CalleeSplit) h ready ends
    (fun _ _ _ _ _ follows covers fits h => verifiesUpToGas_lowerMeter follows covers fits h.1)
    (J := fun a => LedgerAt (slotLedger start) a ∧ GrantKept start.gas a.gas)
    fun meets _ _ _ ready running covers step hj =>
      ⟨ledgerAt_stepBy hfork (fun _ _ _ h => h.2) _ meets ready running covers step hj.1,
        StateGasMeter.meterRules.trans hj.2 (grantKept_stepBy step)⟩
  obtain ⟨after, reach, hend⟩ := lifted bound (processRunner fork bound)
    (meetsOk_calleeSplit hfork bound) start
    ⟨covered, ⟨code, fun _ => rfl⟩, StateGasMeter.meterRules.refl _⟩ within
  rcases hend with ⟨hq, hl, hk⟩ | ⟨-, caller, msg, _, sent, hS, lt, e, hfail⟩
  · exact ⟨after, reach, hq, hl.2, hk⟩
  · -- The message holds less gas than the frame that sends it, which fits a word.
    have fits : msg.gas < 2 ^ 256 := by
      have := (step_child_lt sent).1
      have := reach.gasHeld_le StepBy.gasHeld_le
      obtain ⟨-, -, -, held⟩ := covered
      omega
    exact absurd hfail (processRunner_ne_error_meter hsh bound lt fits e hS)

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

end PqRegistrationsFv
