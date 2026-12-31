module

public import DepositFv.CodeChecks
public import DepositFv.Storage
public import SystemRegistryFv.Deploy
import EthLib.Execution.Proofs.Evm.Call.StorageAway
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
import EthLib.Execution.Proofs.Evm.Logic.MeterCost

/-!
# The creation of the contract

- A creation that runs the initcode, and ends with no error, deploys the proved runtime code.
- It sends no value, and admission is stopped in the new account.
- With enough gas, a creation with no value succeeds, unless the nonce of its account wraps.
- The choice of the address, and the factory that creates it, are outside of these theorems.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState EMPTY_ACCOUNT EMPTY_CODE_HASH MAX_NONCE)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open SystemRegistryFv (CannotWrite Budget AtWithBudget sstoreS_kept covered_startFrame_from
  meterReady_of_at at_startFrame_any CodeScan.opcodePositions_ofNat CodeScan.keccak256_ofNat
  storageOf_prepareCreation setCode_of_depositCode prepareCreation_isOk account_prepareCreation
  processMessage_frame processMessage_of_ctor withForkMeter_of)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {M : Type} [GasMeter M] [LawfulGasMeter M]

/-- **A creation deployed the contract at an address**, with the initial storage. -/
def Deployed (address : Address) (state post : TransactionState) : Prop :=
  post.getAccountCode address = .ok CODE ∧
    (∀ slot, storageOf post address slot = initialStorage slot) ∧
    -- The storage of every other account stays.
    ∀ other key, other ≠ address → post.getStorage other key = state.getStorage other key

/-! ## The initcode -/

/-- The initcode ends with the runtime code, from byte 22. -/
private theorem bufferRead_initcode :
    (⟨(bufferRead INITCODE 22 CODE_SIZE).toArray⟩ : ByteArray) = CODE := by
  -- The number of the initcode ends with the number of the runtime code.
  have hlow : INITCODE_NUMBER % 2 ^ (8 * CODE_SIZE) = CODE_NUMBER % 2 ^ (8 * CODE_SIZE) := by
    unfold CODE_SIZE
    decide +kernel
  apply ByteArray.ext
  apply Array.ext'
  unfold INITCODE CODE
  rw [show INITCODE_SIZE = 22 + CODE_SIZE from rfl, List.toList_toArray,
    ← bufferRead_zero_size (NatCode.ofNat CODE_NUMBER CODE_SIZE), NatCode.size_ofNat,
    bufferRead_eq, bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [NatCode.byteAtOrZero_ofNat, NatCode.natByte]
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 22 + CODE_SIZE - 1 - (22 + i) = CODE_SIZE - 1 - (0 + i) by omega]
  have key : INITCODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (0 + i))) % 2 ^ 8 =
      CODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (0 + i))) % 2 ^ 8 := by
    rw [NatCode.shiftRight_mod_two_pow _ _ 8 (8 * CODE_SIZE) (by omega), hlow,
      ← NatCode.shiftRight_mod_two_pow _ _ 8 (8 * CODE_SIZE) (by omega)]
  rw [← UInt8.ofNat_mod_size, key, UInt8.ofNat_mod_size]

/-- A run of the initcode carries to any gas meter. -/
private theorem supportedCode_INITCODE : SupportedCode INITCODE = true := by
  simp only [SupportedCode, INITCODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- Byte 7 of the initcode is SSTORE. -/
private theorem initcode_sstore : ∃ h : 7 < INITCODE.size, INITCODE[7] = 0x55 :=
  ⟨by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE],
    by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]⟩

/-- The byte after it is an opcode. -/
private theorem mem_opcodePositions_initcode : 8 ∈ opcodePositions INITCODE := by
  rw [INITCODE, CodeScan.opcodePositions_ofNat]
  decide +kernel

/-- The runtime code is not the empty code. -/
private theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  rw [CODE, CodeScan.keccak256_ofNat]
  intro h
  exact absurd (congrArg Vector.toArray h) (by decide +kernel)

/-- The runtime code does not start with `0xEF`, which EIP-3541 rejects. -/
private theorem CODE_prefix : CODE[0]? ≠ some 0xef := by
  have hlt : 0 < CODE.size := by code_fact
  have hbyte : CODE[0] = 0x36 := by code_fact
  generalize CODE = code at hlt hbyte
  rw [getElem?_pos code 0 hlt, hbyte]
  decide

/-- The runtime code holds 2,700 bytes. -/
private theorem size_CODE : CODE.size = 2700 := NatCode.size_ofNat _ _

/-! ## Rules over the steps monotone in gas that the library states only over all steps -/

section Rules

variable {code : ByteArray} {pc size : Nat} {stack rest : List U256}
  {facts : List (Nat × ByteArray)} {start offset length : U256}

/-- CODECOPY from a frame with no memory writes the fact of the copied code. -/
private theorem codecopy_knownG (hlt : pc < code.size) (hbyte : code[pc] = 0x39)
    (hz : length ≠ 0)
    (hgas : 3 + 3 * wordCount length.toNat + (extendMemory 0 [(start, length)]).cost ≤ gas) :
    HoareG fork (At code message pc (start :: offset :: length :: rest) .empty gas state substate
        returnData)
      (Known code message (pc + 1) rest (0 + (extendMemory 0 [(start, length)]).expandBy)
        ((start.toNat, ⟨(bufferRead code offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat [])
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory 0 [(start, length)]).cost))
        state substate returnData) := by
  intro evm hat
  have hmem : evm.memory = .empty := hat.2.2.2.2.2.1
  have hrule : HoareG fork
      (At code message pc (start :: offset :: length :: rest) .empty gas state substate returnData)
      (At code message (pc + 1) rest
        (memoryWrite (memoryExtend .empty (extendMemory 0 [(start, length)]).expandBy)
          start.toNat ⟨(bufferRead code offset.toNat length.toNat).toArray⟩)
        (gas - (3 + 3 * wordCount length.toNat + (extendMemory 0 [(start, length)]).cost))
        state substate returnData) := by
    apply At.ruleG hlt hbyte (ofByte_of_decode (op := .codecopy) rfl (Fork.frontier_le _))
      instruction_codecopy (runMono_of_gasMonoOp rfl instruction_codecopy)
    rintro e ⟨hcode, hj, hm, hpc, hst, he, hg, hrun, herr, hout, hs, hss, hrd⟩
    have hword : OPCODE_COPY_PER_WORD = 3 := rfl
    have hbase : OPCODE_CODECOPY_BASE = 3 := rfl
    have hzero : e.memory.size = 0 := by rw [he]; rfl
    rw [copyToMemory_cons hst, hcode]
    dsimp only
    rw [hword, hbase, hzero, hg, charge_nat hgas, he]
    exact ⟨_, rfl, rfl, hj, hm, by simp [hpc], rfl, rfl, rfl, hrun, herr,
      hout, hs, hss, hrd⟩
  obtain ⟨after, hreach, hat'⟩ := hrule evm hat
  exact ⟨after, hreach, known_of_write hz (size_bufferRead _ _ _) (List.mem_singleton_self _)
    (by rfl) (Nat.zero_mod 32) (fun _ hf => by cases hf) hat'⟩

/-- RETURN of the range of a fact stops the frame with the bytes of the fact. -/
private theorem return_knownG {out : ByteArray} (hlt : pc < code.size) (hbyte : code[pc] = 0xf3)
    (hfact : (start.toNat, out) ∈ facts) (hlen : out.size = length.toNat) :
    SpecG fork (Known code message pc (start :: length :: rest) size facts gas state substate
        returnData)
      (Halted false out gas state substate) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  have hold := hall _ hfact
  have hext : extendMemory evm.memory.size [(start, length)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [← hlen]; exact hold.1)
  obtain ⟨after, hreach, halted, hq⟩ := returnG (fork := fork) hlt hbyte
    (by rw [hext]; exact Nat.zero_le _) evm hat
  rw [hext] at hq
  dsimp only at hq
  rw [memoryExtend_zero, ← hlen, hold.2, Nat.sub_zero] at hq
  exact ⟨after, hreach, halted, hq⟩

end Rules

/-! ## The run of the constructor -/

/-- How the constructor ends: a revert, or the runtime code returned and admission stopped. -/
private def Constructed (message : Message fork) (state : TransactionState) {Meter : Type}
    [GasMeter Meter] (ended : Evm fork Meter) : Prop :=
  ended.error = some .revert ∨
    (message.value = 0 ∧ ended.error = none ∧ ended.output = CODE ∧
      WritesStorage message.currentTarget
        (setSlot (storageOf state message.currentTarget) INHIBITED_SLOT 1) state ended.state)

/-- A creation with value reverts. -/
private theorem ctor_value_run (hfork : .shapella ≤ fork) (hvalue : message.value ≠ 0)
    (hgas : 100 ≤ gas) :
    SpecG fork (At INITCODE message 0 [] .empty gas state substate returnData)
      (Constructed message state) := by
  unfold SpecG
  iterate 6 evm_stepG [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  refine Triple.consequence (revertG (code := INITCODE) (pc := 21) (start := 0) (size := 0)
    (Nat.le_trans (by decide) hfork)
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro z ⟨hrun, -, herr, -⟩
  exact ⟨hrun, .inl (by simpa using herr)⟩

/-- With no value, the constructor reaches its SSTORE for at most 100 gas. -/
private theorem ctor_to_write (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (hgas : 100 ≤ gas) :
    HoareG fork (At INITCODE message 0 [] .empty gas state substate returnData) fun z =>
      ∃ g, gas ≤ g + 100 ∧
        At INITCODE message 7 [INHIBITED_SLOT, 1] .empty g state substate returnData z := by
  iterate 5 evm_stepG [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  exact Triple.of_imp fun z h => ⟨_, by omega, h⟩

/-- After its SSTORE, the constructor returns the runtime code, for at most 600 gas. -/
private theorem ctor_return (hfork : .shapella ≤ fork) (hgas : 600 ≤ gas) :
    SpecG fork (At INITCODE message 8 [] .empty gas state substate returnData) fun z =>
      z.error = none ∧ z.output = CODE ∧ z.state = state ∧ gas ≤ z.gas + 600 := by
  unfold SpecG
  iterate 4 evm_stepG [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]
  -- The copy costs 3, 255 for its 85 words, and 269 for memory.
  have hcopy : 3 + 3 * wordCount (0xa8c#256).toNat +
      (extendMemory 0 [((0 : U256), 0xa8c#256)]).cost = 527 := by decide +kernel
  refine Triple.seq (codecopy_knownG (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by decide)
    (Nat.le_trans (Nat.le_of_eq hcopy) (by omega))) ?_
  rw [hcopy]
  refine Triple.seq (Known.of_atG fun _ => push0G (by evm_fork)
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) (by evm_gas) (by evm_room)) ?_
  -- The bytes returned are the runtime code.
  have hcode := bufferRead_initcode
  simp only [CODE_SIZE] at hcode
  refine Triple.consequence (return_knownG
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE])
    (by evm_code [INITCODE, INITCODE_NUMBER, INITCODE_SIZE]) List.mem_cons_self
    (by simp [ByteArray.size, bufferRead_length])) (fun _ h => h) ?_
  rintro z ⟨hrun, -, herr, hout, hg, hst, -⟩
  have hbase : OPCODE_PUSH0 = 2 := rfl
  exact ⟨hrun, by simpa using herr, by rw [hout]; exact hcode, hst, by rw [hg]; omega⟩

/-- With enough gas and no value, a constructor that may write ends with no error. -/
private theorem ctor_live (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (free : ¬CannotWrite message state) (hgas : 25000 * storageGasScale fork + 700 ≤ gas) :
    SpecG fork (At INITCODE message 0 [] .empty gas state substate returnData) fun z =>
      z.error = none ∧ Constructed message state z ∧
        gas ≤ z.gas + 22100 * storageGasScale fork + 700 := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨hlt, hbyte⟩ := initcode_sstore
  refine Triple.seq (ctor_to_write hfork hvalue (by omega)) (Triple.exists_pre fun g =>
    Triple.pure_pre fun hg => ?_)
  refine Triple.seq (Triple.consequence (sstore_run (size := 0) (facts := [])
    (Nat.le_trans (by decide) hfork) hlt hbyte (Bool.eq_false_iff.mpr fun h => free (.inl h))
    (Option.isSome_iff_ne_none.mpr fun h => free (.inr h)) (by omega))
    (fun _ h => known_of_at_empty h) fun _ h => h) ?_
  refine Triple.exists_pre fun g' => Triple.exists_pre fun post => Triple.exists_pre fun ss =>
    Triple.pure_pre fun hg' => Triple.pure_pre fun hwrites => Triple.pure_pre fun _ => ?_
  refine Triple.consequence (ctor_return hfork (by omega))
    (fun _ h => ByteArray.size_eq_zero_iff.mp h.2.1 ▸ h.1) ?_
  rintro z ⟨hrun, herr, hout, hst, hleft⟩
  exact ⟨hrun, herr, .inr ⟨hvalue, herr, hout, hst ▸ hwrites⟩, by omega⟩

/-- With enough gas, the constructor ends as it should, or is stuck at its write. -/
private theorem ctor_run (hfork : .shapella ≤ fork)
    (hgas : 25000 * storageGasScale fork + 700 ≤ gas) :
    HoareG fork (At INITCODE message 0 [] .empty gas state substate returnData) fun z =>
      (z.running = false ∧ Constructed message state z) ∨ Stuck z := by
  by_cases hvalue : message.value = 0
  case neg =>
    exact Triple.consequence (ctor_value_run hfork hvalue (by omega)) (fun _ h => h)
      fun _ h => .inl h
  by_cases blocked : CannotWrite message state
  case neg =>
    exact Triple.consequence (ctor_live hfork hvalue blocked hgas) (fun _ h => h)
      fun _ h => .inl ⟨h.1, h.2.2.1⟩
  obtain ⟨hlt, hbyte⟩ := initcode_sstore
  exact Triple.seq (ctor_to_write hfork hvalue (by omega)) (Triple.exists_pre fun _ =>
    Triple.pure_pre fun _ => Triple.consequence (sstore_stuck hlt hbyte blocked) (fun _ h => h)
      fun _ stuck => .inr stuck)

/-- At any gas and under any meter, a run of the initcode with no error writes and returns. -/
private theorem ctor_frame_safe {S : TransactionState} {ss : Substate} {meter : M} {bound : Nat}
    {runChild : MessageRunner fork M bound} {stopped : Evm fork M}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = INITCODE)
    -- The frame runs to its end, with no error.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message S ss meter) within = .ok stopped)
    (hok : stopped.error = none) :
    message.value = 0 ∧ stopped.output = CODE ∧ WritesStorage message.currentTarget
      (setSlot (storageOf S message.currentTarget) INHIBITED_SLOT 1) S stopped.state := by
  have hstart := at_startFrame_any hcode S ss meter
  have hends : stopped.error ≠ none ∨ Constructed message S stopped := by
    rcases runFrame_of_hoareG_stops
        (P := fun z => ∃ g, 25000 * storageGasScale fork + 700 ≤ g ∧
          At INITCODE message 0 [] .empty g S ss .empty z)
        (Q := Constructed message S) (R := fun _ => False)
        (fun b => ⟨b + (25000 * storageGasScale fork + 700), Nat.le_add_right _ _,
          meterReady_of_at (hstart _) supportedCode_INITCODE (zero_boundary _), _,
          Nat.le_add_left _ _, hstart _⟩)
        (Triple.exists_pre fun _ => Triple.pure_pre fun hgas =>
          Triple.consequence (ctor_run hfork hgas) (fun _ h => h) fun _ h => h.imp id .inl)
        hrun with ⟨-, quiet | hends⟩ | ⟨_, -, hfalse, -⟩
    · exact .inl quiet.1
    · obtain ⟨_, -, hends⟩ := hends 0
      exact .inr hends
    · obtain ⟨_, -, hfalse⟩ := hfalse 0
      exact hfalse.elim
  rcases hends.resolve_left fun h => h hok with hrevert | ⟨hvalue, -, hout, hwrites⟩
  · rw [hok] at hrevert
    cases hrevert
  · exact ⟨hvalue, hout, hwrites⟩

/-! ## At any gas -/

/-- The write of the constructor, then the deposit of the runtime code, deploy the contract. -/
private theorem deployed_of_setCode {prepared ran post : TransactionState} {address : Address}
    (hprep : prepareCreation fork state address = .ok prepared)
    -- The constructor stops admission.
    (hran : WritesStorage address (setSlot (storageOf prepared address) INHIBITED_SLOT 1)
      prepared ran)
    -- The deposit sets the runtime code.
    (hset : ran.setCode fork address CODE = .ok post) :
    Deployed address state post := by
  have haccount := (TransactionState.getAccount_setCode hset).1
  refine ⟨?_, fun slot => ?_, fun other key hne => ?_⟩
  · rw [TransactionState.getAccountCode, haccount]
    exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne
  · -- An account with code is not empty, so it keeps its storage.
    have hkeep : post.getAccount address ≠ EMPTY_ACCOUNT := fun h =>
      keccak256_CODE_ne (congrArg EthLib.Execution.State.Account.codeHash (haccount.symm.trans h))
    have h := hran.1 slot
    unfold storageOf at h ⊢
    rw [TransactionState.getStorage_setCode_self hset (.inr hkeep), h]
    unfold initialStorage setSlot
    split
    · rfl
    · exact storageOf_prepareCreation hprep slot
  · rw [(TransactionState.sameOutside_setCode hset other (by simpa using hne)).2.1 key,
      hran.2.1 other key hne,
      (sameOutside_prepareCreation hprep other (by simpa using hne)).2.1 key]

/-- At any gas and under any meter, a creation that succeeds has no value and deploys. -/
theorem create_safe_meter
    {ended : { evm : Evm fork M // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The creation runs the initcode, from no code address.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    -- The creation ends with a frame that has no error.
    (hrun : processCreateMessage fork message state substate = .ok ended)
    (hok : ended.val.error = none) :
    message.value = 0 ∧ Deployed message.currentTarget state ended.val.state := by
  obtain ⟨prepared, ran, hprep, hran, hdep⟩ := processCreateMessage_eq_ok_iff.mp hrun
  -- A creation calls no precompile.
  have hself : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  obtain ⟨S, ss, stopped, _, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hran
  obtain ⟨hnone, hset⟩ := setCode_of_depositCode (Nat.le_trans (by decide) hfork) hdep hok
  -- With no error, the message ends with the frame of the constructor.
  have herr : stopped.error = none := by
    rw [hend] at hnone
    unfold rollbackOnError at hnone
    split at hnone <;> exact hnone
  simp only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false] at hend
  have hmsg : stopped.message = message := message_runFrame hs
  obtain ⟨hvalue, hout, hwrites⟩ := ctor_frame_safe hfork hcode hs herr
  obtain ⟨rfl, -⟩ := hval hvalue
  rw [hend, hmsg, hout] at hset
  exact ⟨hvalue, deployed_of_setCode hprep hwrites hset⟩

/-- **At any gas, a creation that succeeds has no value and deploys the contract.** -/
theorem create_safe
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The creation runs the initcode, from no code address.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    withForkMeter fork fun Meter => ∀
      -- Take any frame that the creation ends with, if it has no error.
      ended, processCreateMessage (Meter := Meter) fork message state substate = .ok ended →
        ended.val.error = none →
        message.value = 0 ∧ Deployed message.currentTarget state ended.val.state :=
  withForkMeter_of fun _ _ _ _ hrun hok => create_safe_meter hfork hcode hcodeAddress hrun hok

/-! ## With enough gas -/

/-- The account that a creation prepares may be written, when its nonce does not wrap. -/
private theorem canWrite_prepareCreation {prepared : TransactionState}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared) :
    ¬CannotWrite message prepared := by
  rintro (h | h)
  · rw [hstatic] at h
    cases h
  · exact account_prepareCreation (Nat.le_trans (by decide) hfork) hnonce hprep h

/-- The gas that covers a creation before Glamsterdam.

It covers one SSTORE of a new slot, 200 gas for each of the 2,700 bytes of code, and the rest. -/
def DEPLOY_GAS : Nat := 563000

/-- **Before Glamsterdam, a creation with no value and enough gas deploys the contract.** -/
theorem create_live
    -- A fork with PUSH0 and SHR, under one gas counter.
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    -- The creation runs the initcode, from no code address.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    -- It sends no value, and may write.
    (hvalue : message.value = 0) (hstatic : message.isStatic = false)
    -- The nonce of the new account does not wrap; EIP-684 asks for a nonce of 0.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The gas covers the constructor and the deposit of the code.
    (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ Deployed message.currentTarget state ended.val.state := by
  unfold DEPLOY_GAS at hgas
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have hscale := storageGasScale_of_lt hglam
  -- The constructor returns the runtime code.
  obtain ⟨stopped, hrun, herr, -, hleft⟩ :=
    (ctor_live (gas := message.gas) (state := prepared) (substate := substate)
      (returnData := .empty) hfork hvalue (canWrite_prepareCreation hfork hstatic hnonce hprep)
      (by omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  obtain ⟨-, hout, -⟩ := ctor_frame_safe hfork hcode hrun herr
  obtain ⟨ran, hran, rfl⟩ := processMessage_of_ctor (Nat.le_trans (by decide) hfork) hcodeAddress
    hvalue hrun herr
  -- The deposit pays 200 gas for each byte.
  obtain ⟨_, -, hdep⟩ := depositCode_of_ok (snapshot := state) (Nat.le_trans (by decide) hfork)
    hglam herr (fun _ => by rw [hout]; exact CODE_prefix) (by rw [hout, size_CODE]; decide)
    (by rw [hout, size_CODE]; simp only [CODE_DEPOSIT_PER_BYTE]; omega)
  have hcreate := processCreateMessage_eq_ok_iff
    (ended := ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩).mpr
      ⟨prepared, ran, hprep, hran, hdep⟩
  exact ⟨_, hcreate, herr, (create_safe_meter hfork hcode hcodeAddress hcreate herr).2⟩

/-- From Glamsterdam, the constructor spends at most 12,800 execution gas and one new slot.

The budget counts further slots, which pay for the deposit of the code. -/
private theorem ctor_frame_split {k E : Nat} (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = INITCODE) (hvalue : message.value = 0)
    (free : ¬CannotWrite message state)
    (budget : Budget (k + 1) (E + 12800)
      (GasMeter.start message.gas message.reservoir : StateGasMeter))
    (hlt : message.gas < 2 ^ 256)
    {held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) message.gas
      message.reservoir) ≤ message.gas} :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate (GasMeter.start message.gas message.reservoir)) held =
          .ok stopped ∧ stopped.error = none ∧ Budget k E stopped.gas := by
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨hexec, htotal⟩ := budget
  -- Up to the write, under one counter, carried to the meter with its reservoir.
  obtain ⟨start, hstart, follows, fits⟩ := covered_startFrame_from
    (meter := (GasMeter.start message.gas message.reservoir : StateGasMeter)) hcode state substate
    (Nat.lt_of_le_of_lt held hlt)
  obtain ⟨supported, flags, boundary, normal⟩ :=
    hstart.ready supportedCode_INITCODE (zero_boundary _)
  obtain ⟨low, reachLow, g, hg, hat⟩ := (ctor_to_write (state := state) (substate := substate)
    (returnData := .empty) hsh hvalue (by omega)).toHoare start hstart
  obtain ⟨high, covers, reach, ledger⟩ := reachLow.meterCovers supported flags boundary
    (fun _ => normal) (.inl hat.2.2.2.2.2.2.2.2.1) ⟨fits, .inl follows⟩
  have hstartGas : start.gas = _ := hstart.2.2.2.2.2.2.1
  have hlow : low.gas = g := hat.2.2.2.2.2.2.1
  have margin := ledger _ (show Ledger (GasMeter.start (Meter := StateGasMeter) message.gas
    message.reservoir).reservoir start _ by unfold Ledger; rw [hstartGas]; exact Nat.le_refl _)
  obtain ⟨hpc, hbyte⟩ := initcode_sstore
  obtain ⟨m, hle, rfl⟩ := covers.followsMeter (op := .sstore)
    (by rw [hat.1, hat.2.2.2.1]
        simp only [EthLib.Base.byteAtOrZero, dite_eq_left hpc, hbyte]
        decide) rfl
  simp only [Ledger, gas_withStateGas] at margin
  have hS : low.state = state := hat.2.2.2.2.2.2.2.2.2.2.1
  have hmem : low.memory = .empty := hat.2.2.2.2.2.1
  have hat' : AtWithBudget INITCODE message 7 [INHIBITED_SLOT, 1] ByteArray.empty.size
      (k + 1) (E + 12700) (withStateGas low m) := by
    refine ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, congrArg _ hmem,
      hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
    · simp only [withStateGas, hS]
      exact Option.isSome_iff_ne_none.mpr fun h => free (.inr h)
    · simp only [withStateGas]
      omega
    · simp only [withStateGas]
      omega
  -- SSTORE, within the budget.
  obtain ⟨z, reachWrite, ⟨⟨c1, c2, c3, c4, c5, -, c7, c8, -⟩, hb⟩, hmem', hout⟩ :=
    sstoreS_kept (E' := E + 600) hfork hpc hbyte (Bool.eq_false_iff.mpr fun h => free (.inl h))
      (by omega) _ ⟨hat', hmem, hat.2.2.2.2.2.2.2.2.2.1⟩
  have heldWrite := Nat.le_trans (reachWrite.gasHeld_le Step.gasHeld_le)
    (reach.gasHeld_le Step.gasHeld_le)
  -- The rest runs under one counter that holds the gas left, carried to the meter.
  have cost : Costs (Step fork)
      (At INITCODE message 8 [] .empty z.gas.gasLeft z.state z.substate z.returnData) _ 600 :=
    .of_triple (ctor_return hsh (Nat.le_trans (Nat.le_add_left _ _) hb.1)).toSpec
      fun a b ha hb => ha.2.2.2.2.2.2.1 ▸ hb.2.2.2.2
  obtain ⟨stopped, reachEnd, ⟨last, ⟨hrun, herr, -, -, hleft⟩, ⟨m', hle', rfl⟩, -⟩, hdrop⟩ :=
    cost.covered (fun _ h => h.ready supportedCode_INITCODE (.inr mem_opcodePositions_initcode))
      (fun _ h => ⟨h.1, .inl h.2.1⟩) (high := z)
      ⟨asCounter z z.gas.gasLeft,
        ⟨c1, c2, c3, c4, c5, hmem', rfl, c7, c8, hout, rfl, rfl, rfl⟩,
        ⟨z.gas, Nat.le_refl _, rfl⟩, Nat.lt_of_le_of_lt (Nat.le_trans heldWrite held) hlt⟩
  obtain ⟨b1, b2⟩ := hb
  simp only [gas_withStateGas] at hdrop
  refine ⟨_, runFrame_of_reaches ((reach.trans reachWrite).trans reachEnd) hrun held, herr, ?_, ?_⟩
  · simp only [gas_withStateGas]
    omega
  · simp only [gas_withStateGas]
    omega

/-- The execution gas that covers a creation from Glamsterdam.

- It covers 12,100 for SSTORE, 510 for the hash of the code, and the run of the constructor.
- It also rounds the state gas of the code up to whole slots, so the bound is not tight. -/
def DEPLOY_EXECUTION_GAS : Nat := 32000

/-- The state gas of a creation from Glamsterdam: one new slot, and 1,530 for each byte of code.

So 97,920 and 4,131,000, which make 4,228,920. -/
def DEPLOY_STATE_GAS : Nat := STORAGE_SET_STATE_GAS + CODE_SIZE * CPSB

/-- **From Glamsterdam, a creation with no value and enough gas deploys the contract.** -/
theorem create_live_stateGas
    -- A fork with the state gas of EIP-8037.
    (hglam : .glamsterdam ≤ fork)
    -- The creation runs the initcode, from no code address.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    -- It sends no value, and may write.
    (hvalue : message.value = 0) (hstatic : message.isStatic = false)
    -- The nonce of the new account does not wrap; EIP-684 asks for a nonce of 0.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The gas left covers the execution gas.
    (hexec : DEPLOY_EXECUTION_GAS ≤ message.gas)
    -- With the reservoir, it also covers the state gas.
    (hstate : DEPLOY_EXECUTION_GAS + DEPLOY_STATE_GAS ≤ message.gas + message.reservoir)
    -- The gas of the message fits a word.
    (hlt : message.gas < 2 ^ 256) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ Deployed message.currentTarget state ended.val.state := by
  have hfork : .shapella ≤ fork := Nat.le_trans (by decide) hglam
  have hslot : STORAGE_SET_STATE_GAS = 97920 := rfl
  have hdeploy : DEPLOY_STATE_GAS = 4228920 := rfl
  unfold DEPLOY_EXECUTION_GAS at hexec hstate
  rw [hdeploy] at hstate
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  -- After the constructor, the budget is 42 slots and 18,870 gas, which pay for the code.
  obtain ⟨stopped, hrun, herr, hleft, htotal⟩ := ctor_frame_split (k := 42) (E := 18870)
    (state := prepared) (substate := substate) hglam hcode hvalue
    (canWrite_prepareCreation hfork hstatic hnonce hprep)
    ⟨show 18870 + 12800 ≤ message.gas by omega,
      show 18870 + 12800 + STORAGE_SET_STATE_GAS * (42 + 1) ≤ message.gas + message.reservoir by
        rw [hslot]; omega⟩ hlt
    (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  obtain ⟨-, hout, -⟩ := ctor_frame_safe hfork hcode hrun herr
  obtain ⟨ran, hran, rfl⟩ := processMessage_of_ctor (Nat.le_trans (by decide) hfork) hcodeAddress
    hvalue hrun herr
  -- The deposit pays 510 gas for its hash, then the state gas of the code.
  have hword : OPCODE_KECCAK256_PER_WORD * wordCount 2700 = 510 := rfl
  have hbytes : 2700 * CPSB = 4131000 := rfl
  obtain ⟨deposited, hcharge⟩ := (chargeCodeDeposit_ok_iff hglam ran.val.gas 2700).mpr
    (by rw [hword, hbytes]; omega)
  obtain ⟨ended, _, -, hcreate, hended⟩ := processCreateMessage_of_chargeCodeDeposit_ok
    hglam hprep hran herr (by rw [hout]; exact CODE_prefix) (by rw [hout, size_CODE]; decide)
    (by rw [hout, size_CODE]; exact hcharge)
  have hok : ended.val.error = none := by
    rw [hended]
    exact herr
  exact ⟨ended, hcreate, hok, (create_safe_meter hfork hcode hcodeAddress hcreate hok).2⟩

end DepositFv
