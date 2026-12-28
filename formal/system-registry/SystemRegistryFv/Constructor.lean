module

public import SystemRegistryFv.SplitSteps
public import SystemRegistryFv.Run

/-!
# The run of the constructor

- A creation with value reverts with no output.
- With no value, the constructor grants write access to the system caller.
- It then returns the runtime code, byte for byte.
- The code is monotone in gas, so its triples also bound what a run with less gas does.
- From Glamsterdam, the state gas of the grant may come from the reservoir.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot sstore_writes)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The initcode -/

/-- The initcode ends with the runtime code, from the end of the constructor. -/
theorem bufferRead_initcode :
    -- The constructor in front of the runtime code is `0x34` bytes long, so 52 bytes.
    (⟨(bufferRead INITCODE 0x34 CODE_SIZE).toArray⟩ : ByteArray) = CODE := by
  -- The number of the initcode ends with the number of the runtime code.
  have hlow : INITCODE_NUMBER % 2 ^ (8 * 191) = CODE_NUMBER % 2 ^ (8 * 191) := by
    decide +kernel
  apply ByteArray.ext
  apply Array.ext'
  rw [List.toList_toArray, ← bufferRead_zero_size CODE, CODE, NatCode.size_ofNat, bufferRead_eq,
    bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [INITCODE, CODE_SIZE, NatCode.byteAtOrZero_ofNat, NatCode.natByte,
    INITCODE_SIZE] at hi ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 243 - 1 - (0x34 + i) = 191 - 1 - (0 + i) by omega]
  have key : INITCODE_NUMBER >>> (8 * (191 - 1 - (0 + i))) % 2 ^ 8 =
      CODE_NUMBER >>> (8 * (191 - 1 - (0 + i))) % 2 ^ 8 := by
    rw [NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 191) (by omega), hlow,
      ← NatCode.shiftRight_mod_two_pow _ _ 8 (8 * 191) (by omega)]
  rw [← UInt8.ofNat_mod_size, key, UInt8.ofNat_mod_size]

/-- Each opcode of the initcode is monotone in gas. -/
theorem gasMonoCode_INITCODE : GasMonoCode INITCODE = true := by
  simp only [GasMonoCode, INITCODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- A run of the initcode carries from one gas counter to the state gas meter. -/
theorem supportedCode_INITCODE : SupportedCode INITCODE = true :=
  supportedCode_of_gasMonoCode gasMonoCode_INITCODE

/-- The ledger of state gas follows each opcode of the initcode. -/
theorem ledgerCode_INITCODE : LedgerCode INITCODE = true := by
  simp only [LedgerCode, INITCODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The byte `0x26` of the initcode, so byte 38, is SSTORE. -/
theorem initcode_sstore : ∃ h : 38 < INITCODE.size, INITCODE[38] = 0x55 :=
  ⟨by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE],
    by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]⟩

/-- The byte after it is an opcode. -/
theorem mem_opcodePositions_initcode : 39 ∈ opcodePositions INITCODE := by
  rw [INITCODE, CodeScan.opcodePositions_ofNat]
  decide +kernel

/-! ## The run -/

/-- How the frame of the constructor ends.

- With value: a revert with no output.
- With no value: no error, the runtime code as output, and the grant of the system caller. -/
def Constructed (message : Message fork) (state : TransactionState) {Meter : Type}
    [GasMeter Meter] (ended : Evm fork Meter) : Prop :=
  (ended.error = some .revert ∧ ended.output = .empty) ∨
    (message.value = 0 ∧ ended.error = none ∧ ended.output = CODE ∧
      WritesStorage message.currentTarget (setSlot (storageOf state message.currentTarget)
        (authoritySlot SYSTEM_ADDRESS) 1) state ended.state ∧
      ended.state.getStorageOriginal = state.getStorageOriginal)

/-- A creation with value reverts with no output. -/
theorem ctor_value_run (hfork : .shapella ≤ fork) (hvalue : message.value ≠ 0)
    (hgas : 100 ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Constructed message state) := by
  unfold Spec
  iterate 6 evm_step [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  refine Triple.consequence (revert (code := INITCODE) (pc := 51) (start := 0) (size := 0)
    (Nat.le_trans (by decide) hfork)
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro z ⟨hrun, -, herr, hout, -⟩
  exact ⟨hrun, .inl ⟨by simpa using herr, by rw [hout]; simp [memoryReadBytes]⟩⟩

/-- The frame of the constructor at its SSTORE, after at most 100 gas. -/
def AtGrant (message : Message fork) (state : TransactionState) (substate : Substate)
    (returnData : ByteArray) (gas : Nat) (z : Evm fork Nat) : Prop :=
  ∃ g, gas ≤ g + 100 ∧
    Known INITCODE message 38 [authoritySlot SYSTEM_ADDRESS, 1] 64 [] g state substate returnData z

/-- With no value, the constructor reaches its SSTORE for at most 100 gas. -/
theorem ctor_to_grant (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (hgas : 100 ≤ gas) :
    Hoare fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (AtGrant message state substate returnData gas) := by
  iterate 3 evm_step [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  refine Triple.consequence ?_ (fun _ h => known_of_at_empty h) fun _ h => h
  iterate 10 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  have hslot : keccak (wordBytes 0xfffffffffffffffffffffffffffffffffffffffe#256 ++
      wordBytes 1#256) = authoritySlot SYSTEM_ADDRESS := by
    rw [← Input.toU256_SYSTEM_ADDRESS]
    rfl
  rw [hslot]
  exact Triple.of_imp fun z h => ⟨_, by omega, h.1, h.2.1, h.2.2.1, fun _ hf => by cases hf⟩

/-- After its SSTORE, the constructor returns the runtime code, for at most 100 gas. -/
theorem ctor_return (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    Spec fork (Known INITCODE message 39 [] 64 [] gas state substate returnData)
      fun z => z.error = none ∧ z.output = CODE ∧ z.state = state ∧ gas ≤ z.gas + 100 := by
  unfold Spec
  iterate 4 evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  refine Triple.seq (codecopy_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by decide) (by
      evm_mem
      omega)) ?_
  evm_tidyK
  evm_stepK [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The bytes returned are the runtime code.
  have hcode := bufferRead_initcode
  simp only [CODE_SIZE] at hcode
  refine Triple.consequence (return_known (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) List.mem_cons_self
    (by simp [ByteArray.size, bufferRead_length])) (fun _ h => h) ?_
  rintro z ⟨hrun, -, herr, hout, hg, hst, -⟩
  exact ⟨hrun, by simpa using herr, by rw [hout, hcode], hst, by rw [hg]; omega⟩

/-- **With enough gas and no value, a constructor that may write deploys the runtime code.** -/
theorem ctor_live (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    -- The frame may write to an account that exists.
    (free : ¬CannotWrite message state)
    -- The gas of one SSTORE, and of the rest.
    (hgas : 25000 * storageGasScale fork + 200 ≤ gas) :
    Spec fork (At INITCODE message 0 [] .empty gas state substate returnData) fun z =>
      z.error = none ∧ Constructed message state z ∧
        gas ≤ z.gas + 22100 * storageGasScale fork + 200 := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨hlt, hbyte⟩ := initcode_sstore
  refine Triple.seq (ctor_to_grant hfork hvalue (by omega)) ?_
  rintro evm ⟨g, hg, hat, hsize, hmod, -⟩
  have hstatic : message.isStatic = false := Bool.eq_false_iff.mpr fun h => free (.inl h)
  have hacc : (state.getAccountOptional message.currentTarget).isSome = true :=
    Option.isSome_iff_ne_none.mpr fun h => free (.inr h)
  obtain ⟨S', hw, ho, hwrite⟩ := sstore_writes (rest := []) (memory := evm.memory)
    (substate := substate) (returnData := returnData) (Nat.le_trans (by decide) hfork) hlt hbyte
    hstatic hacc (show 25000 * storageGasScale fork ≤ g by omega)
  refine Triple.seq hwrite ?_ evm hat
  rintro z ⟨g', ss', hg', -, h⟩
  -- SSTORE keeps memory, so the rest runs from the 64 bytes that the hash read.
  have hm : z.memory = evm.memory := h.2.2.2.2.2.1
  refine Triple.consequence (ctor_return (gas := g') hfork (by omega)) (fun _ h => h) ?_ z
    ⟨hm.symm ▸ h, by rw [hm, hsize], hmod, fun _ hf => by cases hf⟩
  rintro z ⟨hrun, herr, hout, hst, hleft⟩
  exact ⟨hrun, herr, .inr ⟨hvalue, herr, hout, hst ▸ hw, hst ▸ ho⟩, by omega⟩

/-- **With enough gas, the constructor ends as it should, or is stuck at its write.**

It is stuck when the frame is static, or when the account of the contract is missing. -/
theorem ctor_run (hfork : .shapella ≤ fork)
    -- The gas of one SSTORE, and of the rest.
    (hgas : 25000 * storageGasScale fork + 200 ≤ gas) :
    HoareG fork (At INITCODE message 0 [] .empty gas state substate returnData) fun z =>
      (z.running = false ∧ Constructed message state z) ∨
        (Stuck z ∧ CannotWrite message state) := by
  have ready : ∀ z : Evm fork Nat,
      At INITCODE message 0 [] .empty gas state substate returnData z → GasMonoReady z :=
    fun _ hat => hat.gasMonoReady gasMonoCode_INITCODE (zero_boundary _)
  by_cases hvalue : message.value = 0
  case neg =>
    exact Triple.consequence ((ctor_value_run (gas := gas) hfork hvalue (by omega)).toSpecG ready)
      (fun _ h => h) fun _ h => .inl h
  by_cases blocked : CannotWrite message state
  case neg =>
    exact Triple.consequence ((ctor_live hfork hvalue blocked hgas).toSpecG ready) (fun _ h => h)
      fun _ h => .inl ⟨h.1, h.2.2.1⟩
  refine Triple.seq ((ctor_to_grant hfork hvalue (by omega)).toHoareG ready) ?_
  rintro evm ⟨g, -, hat, -⟩
  obtain ⟨hlt, hbyte⟩ := initcode_sstore
  exact (sstore_stuck hlt hbyte blocked).consequence (fun _ h => h)
    (fun _ stuck => .inr ⟨stuck, blocked⟩) evm hat

/-! ## From Glamsterdam, with execution gas and reservoir apart -/

/-- **From Glamsterdam, the constructor runs on its execution gas, and one slot of state gas.**

It leaves at least the gas `E`. -/
theorem ctor_frame_split {E : Nat} (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = INITCODE) (hvalue : message.value = 0)
    -- The frame may write to an account that exists.
    (free : ¬CannotWrite message state)
    -- The gas left covers 12,100 for SSTORE, and 200 for the rest.
    (hexec : E + 12300 ≤ message.gas)
    -- With the reservoir, it also covers the state gas of one new slot.
    (hstate : E + 12300 + STORAGE_SET_STATE_GAS ≤ message.gas + message.reservoir)
    -- The gas of the message fits a word.
    (hlt : message.gas < 2 ^ 256)
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas} :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate (GasMeter.start message.gas message.reservoir)) held =
          .ok stopped ∧ stopped.error = none ∧ E ≤ stopped.gas.gasLeft := by
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  -- Up to the write, under one counter, carried to the meter.
  obtain ⟨after, reach, ⟨low, ⟨g, hg, hat, hsize, hmod, -⟩, covers⟩, hledger, hkept⟩ :=
    lift_split hfork
      (ctor_to_grant (gas := message.gas) (state := state) (substate := substate)
        (returnData := .empty) hsh hvalue (by omega))
      (fun _ hat => hat.ready supportedCode_INITCODE (zero_boundary _))
      (fun _ ⟨_, _, hat, _⟩ => .inl hat.2.2.2.2.2.2.2.2.1)
      (covered_startFrame_from (meter := GasMeter.start message.gas message.reservoir) hcode state
        substate (Nat.lt_of_le_of_lt held hlt))
      (by show LedgerCode message.code = true; rw [hcode]; exact ledgerCode_INITCODE) held
  have hrun := runFrame_eq_of_reaches (runChild := processRunner fork message.gas)
    StepBy.gasHeld_le StepBy.runFrame_eq reach held
  obtain ⟨hpc, hbyte⟩ := initcode_sstore
  obtain ⟨m, hle, rfl⟩ := covers.followsMeter (op := .sstore)
    (by rw [hat.1, hat.2.2.2.1]
        simp only [EthLib.Base.byteAtOrZero, dite_eq_left hpc, hbyte]
        decide) rfl
  have hlow : low.gas = g := hat.2.2.2.2.2.2.1
  have hS : low.state = state := hat.2.2.2.2.2.2.2.2.2.2.1
  -- The run up to the write keeps the state, so the reservoir stays.
  have hres : message.reservoir ≤ m.reservoir := by
    have h := hledger hat.2.2.2.2.2.2.2.2.1
    unfold slotLedger at h
    simp only [withStateGas, hS] at h
    exact reservoir_le_of_ledger (n := state.freshSlots.card) h hkept
  have hat' : AtWithBudget INITCODE message 38 [authoritySlot SYSTEM_ADDRESS, 1] low.memory.size
      (0 + 1) (E + 12200) (withStateGas low m) := by
    refine ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, rfl, hat.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
    · simp only [withStateGas, hS]
      exact Option.isSome_iff_ne_none.mpr fun h => free (.inr h)
    · simp only [withStateGas]
      omega
    · simp only [withStateGas]
      omega
  -- SSTORE, within the budget.
  obtain ⟨z, reach2, ⟨⟨c1, c2, c3, c4, c5, -, c7, c8, -⟩, hb, -⟩, hmem, hout⟩ :=
    sstoreS_kept (E' := E + 100) hfork hpc hbyte
      (Bool.eq_false_iff.mpr fun h => free (.inl h)) (by omega) _
      ⟨hat', rfl, hat.2.2.2.2.2.2.2.2.2.1⟩
  have within := Nat.le_trans (reach.gasHeld_le StepBy.gasHeld_le) held
  have within2 := Nat.le_trans (reach2.gasHeld_le Step.gasHeld_le) within
  have hrun2 := runFrame_eq_of_reaches (runChild := processRunner fork message.gas)
    Step.gasHeld_le Step.runFrame_eq reach2 within
  -- The rest runs under one counter that holds the gas left, carried to the meter.
  obtain ⟨stopped, hrun3, last, ⟨herr, -, -, hleft⟩, m', hle', rfl⟩ := runFrame_covered_noMessage
    (SpecOn.of_spec (ctor_return (message := message) (gas := z.gas.gasLeft) (state := z.state)
      (substate := z.substate) (returnData := z.returnData) hsh (by omega)))
    (fun _ h => h.1.ready supportedCode_INITCODE (.inr mem_opcodePositions_initcode))
    (fun _ h => .inl h.1) (runChild := processRunner fork message.gas) (evm := z)
    ⟨asCounter z z.gas.gasLeft,
      ⟨⟨c1, c2, c3, c4, c5, rfl, rfl, c7, c8, hout, rfl, rfl, rfl⟩,
        by show z.memory.size = 64; rw [hmem]; exact hsize, hmod, fun _ hf => by cases hf⟩,
      ⟨z.gas, Nat.le_refl _, rfl⟩, Nat.lt_of_le_of_lt within2 hlt⟩ within2
  exact ⟨_, hrun.trans (hrun2.trans hrun3), herr, by simp only [withStateGas]; omega⟩

end SystemRegistryFv
