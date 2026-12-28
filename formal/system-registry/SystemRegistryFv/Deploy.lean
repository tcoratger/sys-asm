module

public import SystemRegistryFv.Constructor
public import SystemRegistryFv.StateGas
public import EthLib.Execution.Proofs.Evm.Logic.Deposit
import EthLib.Execution.Proofs.Evm.Call.StorageAway
import EthLib.Execution.Proofs.Evm.Call.StorageInvariant

/-!
# The deployment of the registry

- A creation that succeeds stores the runtime code, and one word: the grant of the system caller.
- That holds at any gas, and whatever storage the address had.
- A creation with value fails.
- With enough gas, a creation with no value succeeds, unless the nonce of its account wraps.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState EMPTY_ACCOUNT EMPTY_CODE_HASH MAX_NONCE)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-- The state after the registry is created at an address, from the state before.

- The account holds the runtime code, and its storage is the initial storage of the draft.
- The storage of every other account is kept. -/
def Deployed (address : Address) (state post : TransactionState) : Prop :=
  post.getAccountCode address = .ok CODE ∧
    (∀ slot, storageOf post address slot = initialStorage slot) ∧
    ∀ other key, other ≠ address → post.getStorage other key = state.getStorage other key

/-! ## The state of a creation -/

/-- A creation starts from an account whose storage is empty. -/
theorem storageOf_prepareCreation {prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) (slot : U256) :
    storageOf prepared address slot = 0 := by
  have wiped : ((state.destroyStorage address).markAccountCreated address).getStorage address
      (U256.toBeBytes slot) = 0 := TransactionState.getStorage_destroyStorage _ _ _
  unfold storageOf
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · rw [TransactionState.getStorage_modifyState h, wiped, ite_self]
  · exact wiped

/-- The runtime code is not the empty code, as its hash is not the hash of no bytes. -/
theorem keccak256_CODE_ne : keccak256 CODE ≠ EMPTY_CODE_HASH := by
  change (keccak256 CODE : Vector UInt8 32) ≠ keccak256 .empty
  -- The hash of the code reads its bytes on its number, and the two hashes differ as arrays.
  rw [CODE, CodeScan.keccak256_ofNat]
  intro h
  exact absurd (congrArg Vector.toArray h) (by decide +kernel)

/-- The grant of the constructor, then the deposit of the runtime code, deploy the registry. -/
theorem deployed_of_setCode {prepared ran post : TransactionState} {address : Address}
    -- The creation prepares its account.
    (hprep : prepareCreation fork state address = .ok prepared)
    -- The constructor writes the grant of the system caller.
    (hran : WritesStorage address (setSlot (storageOf prepared address)
      (authoritySlot SYSTEM_ADDRESS) 1) prepared ran)
    -- The deposit sets the runtime code.
    (hset : ran.setCode fork address CODE = .ok post) :
    Deployed address state post := by
  have hhash := (TransactionState.getAccount_setCode hset).1
  refine ⟨?_, fun slot => ?_, fun other key hne => ?_⟩
  · rw [TransactionState.getAccountCode, hhash]
    exact TransactionState.getCode_setCode_self hset keccak256_CODE_ne
  · -- An account with code is not empty, so it keeps its storage.
    have hkeep : post.getAccount address ≠ EMPTY_ACCOUNT := fun h =>
      keccak256_CODE_ne (congrArg EthLib.Execution.State.Account.codeHash (hhash.symm.trans h))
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

/-- From Homestead, a deposit with no error sets the output of the frame as code.

The frame that ends the initcode has no error either. -/
theorem setCode_of_depositCode {Meter : Type} [GasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (hfork : .homestead ≤ fork)
    (h : depositCode fork snapshot evm = .ok after) (hok : after.error = none) :
    evm.error = none ∧
      evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state := by
  unfold depositCode at h
  dsimp only at h
  -- Each failure of the deposit leaves an error.
  split at h
  · rename_i herr
    cases h
    rw [hok] at herr
    cases herr
  rename_i herr
  split at h
  · cases h
    cases hok
  split at h
  · cases h
    cases hok
  split at h
  · cases h
    cases hok
  split at h
  · cases h
    cases hok
  obtain ⟨_, hset, h⟩ := EthLib.Base.bind_ok_iff.mp h
  cases h
  exact ⟨hok, EthLib.Base.mapError_ok_iff.mp hset⟩

/-! ## At any gas -/

/-- At any gas and under any meter, a run of the initcode with no error grants and returns. -/
theorem ctor_frame_safe {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {S : TransactionState} {ss : Substate} {meter : Meter} {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {stopped : Evm fork Meter}
    {within : GasMeter.gasHeld meter ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = INITCODE)
    -- The frame runs to its end.
    (hrun : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message S ss meter) within = .ok stopped) :
    stopped.error ≠ none ∨ Constructed message S stopped := by
  have hstart := at_startFrame_any hcode S ss meter
  rcases runFrame_of_hoareG_stops
      (P := fun z => ∃ g, 25000 * storageGasScale fork + 200 ≤ g ∧
        At INITCODE message 0 [] .empty g S ss .empty z)
      (Q := Constructed message S) (R := fun _ => False)
      (fun b => ⟨b + (25000 * storageGasScale fork + 200), Nat.le_add_right _ _,
        meterReady_of_at (hstart _) supportedCode_INITCODE (zero_boundary _), _,
        Nat.le_add_left _ _, hstart _⟩)
      (Triple.exists_pre fun _ => Triple.pure_pre fun hgas =>
        Triple.consequence (ctor_run hfork hgas) (fun _ h => h)
          fun _ h => h.imp id fun h => .inl h.1)
      hrun with ⟨-, quiet | hends⟩ | ⟨_, -, hfalse, -⟩
  · exact .inl quiet.1
  · obtain ⟨_, -, hends⟩ := hends 0
    exact .inr hends
  · obtain ⟨_, -, hfalse⟩ := hfalse 0
    exact hfalse.elim

/-- At any gas and under any meter, a creation that succeeds has no value and deploys. -/
theorem create_safe_meter {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork) (hcode : message.code = INITCODE)
    (hcodeAddress : message.codeAddress = none)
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
  rcases (ctor_frame_safe hfork hcode hs).resolve_left fun h => h herr with
    ⟨hrevert, -⟩ | ⟨hvalue, -, hout, hwrites, -⟩
  · rw [herr] at hrevert
    cases hrevert
  obtain ⟨rfl, -⟩ := hval hvalue
  rw [hend, hmsg, hout] at hset
  exact ⟨hvalue, deployed_of_setCode hprep hwrites hset⟩

/-- **At any gas, a creation that succeeds has no value and deploys the registry.** -/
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

/-- A creation always prepares the account at its address. -/
theorem prepareCreation_isOk (state : TransactionState) (address : Address) :
    ∃ prepared, prepareCreation fork state address = .ok prepared := by
  cases h : prepareCreation fork state address with
  | ok prepared => exact ⟨prepared, rfl⟩
  | error e => exact absurd h prepareCreation_ne_error

/-- The account that a creation prepares exists, when its nonce does not wrap. -/
theorem account_prepareCreation {prepared : TransactionState} {address : Address}
    (hfork : .spuriousDragon ≤ fork) (hnonce : (state.getAccount address).nonce ≠ MAX_NONCE)
    (h : prepareCreation fork state address = .ok prepared) :
    prepared.getAccountOptional address ≠ none := by
  intro hnone
  have hpos := nonce_prepareCreation hfork hnonce h
  rw [TransactionState.getAccount, hnone] at hpos
  exact absurd hpos (by decide)

/-- A creation starts from an account whose storage was empty before the transaction. -/
theorem originalOf_prepareCreation {prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) (slot : U256) :
    originalOf prepared address slot = 0 := by
  have created := TransactionState.getStorageOriginal_markAccountCreated
    (state.destroyStorage address) address address (U256.toBeBytes slot)
  rw [ite_eq_left rfl] at created
  unfold originalOf
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · rw [TransactionState.getStorageOriginal_modifyState h, created]
  · exact created

/-- A creation with no value ends as the run of its initcode, when that has no error. -/
theorem processMessage_of_ctor {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {stopped : Evm fork Meter}
    (hfork : .paris ≤ fork) (hcodeAddress : message.codeAddress = none)
    (hvalue : message.value = 0)
    (hrun : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas) (startFrame message state substate meter) held =
        .ok stopped)
    (herr : stopped.error = none) :
    ∃ ran, processMessage fork message state substate meter held = .ok ran ∧
      ran.val = stopped := by
  have hself : precompileAddress fork message = none := by
    simp only [precompileAddress, hcodeAddress, Option.bind_none]
  obtain ⟨ran, hran, hval⟩ := processMessage_of_runFrame (S := state) (ss := substate)
    (fun h => processMessage_map_val (fun transfers => transfers.2 hvalue) hself
      (by rw [startState_of_paris hfork]; exact h)) hrun
  refine ⟨ran, hran, ?_⟩
  simpa only [rollbackOnError, herr, Option.isSome_none, Bool.false_eq_true, ite_false] using hval

/-- The runtime code does not start with `0xEF`, which EIP-3541 rejects. -/
theorem CODE_prefix : CODE[0]? ≠ some 0xef := by decide +kernel

/-- The gas that covers a creation before Glamsterdam.

It covers one SSTORE of a new slot, 200 gas for each of the 191 bytes of code, and the rest. -/
def DEPLOY_GAS : Nat := 61000

/-- **Before Glamsterdam, a creation with no value and enough gas deploys the registry.** -/
theorem create_live
    (hfork : .shapella ≤ fork) (hglam : fork < .glamsterdam)
    -- The creation runs the initcode, from no code address, with no value, and may write.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hvalue : message.value = 0) (hstatic : message.isStatic = false)
    -- The nonce of the new account does not wrap; EIP-684 asks for a nonce of 0.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (hgas : DEPLOY_GAS ≤ message.gas) :
    ∃ ended, processCreateMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ Deployed message.currentTarget state ended.val.state := by
  unfold DEPLOY_GAS at hgas
  have hsize : CODE.size = 191 := NatCode.size_ofNat _ _
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have free : ¬CannotWrite message prepared := by
    rintro (h | h)
    · rw [hstatic] at h
      cases h
    · exact account_prepareCreation (Nat.le_trans (by decide) hfork) hnonce hprep h
  have hscale := storageGasScale_of_lt hglam
  -- The constructor returns the runtime code.
  obtain ⟨stopped, hrun, herr, hends, hleft⟩ :=
    (ctor_live (gas := message.gas) (state := prepared) (substate := substate)
      (returnData := .empty) hfork hvalue free (by omega)).runFrame
      (runChild := processRunner fork message.gas) (at_startFrame hcode _ _) (Nat.le_refl _)
  have hout : stopped.output = CODE := by
    rcases hends with ⟨h, -⟩ | h
    · rw [herr] at h
      cases h
    · exact h.2.2.1
  obtain ⟨ran, hran, rfl⟩ := processMessage_of_ctor (Nat.le_trans (by decide) hfork) hcodeAddress
    hvalue hrun herr
  -- The deposit pays 200 gas for each byte.
  obtain ⟨_, -, hdep⟩ := depositCode_of_ok (snapshot := state) (Nat.le_trans (by decide) hfork)
    hglam herr (fun _ => by rw [hout]; exact CODE_prefix) (by rw [hout, hsize]; decide)
    (by rw [hout, hsize]; simp only [CODE_DEPOSIT_PER_BYTE]; omega)
  have hcreate := processCreateMessage_eq_ok_iff
    (ended := ⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩).mpr
      ⟨prepared, ran, hprep, hran, hdep⟩
  exact ⟨_, hcreate, herr, (create_safe_meter hfork hcode hcodeAddress hcreate herr).2⟩

/-- The execution gas that covers a creation from Glamsterdam.

It covers 12,100 for SSTORE, and the rest rounded up. -/
def DEPLOY_EXECUTION_GAS : Nat := 13000

/-- The state gas of a creation from Glamsterdam: one new slot, and 1,530 for each byte of code.

So 97,920 and 292,230, which make 390,150. -/
def DEPLOY_STATE_GAS : Nat := STORAGE_SET_STATE_GAS + CODE_SIZE * CPSB

/-- **From Glamsterdam, a creation with no value and enough gas deploys the registry.**

Its state gas is exactly that of one new slot and of the code. -/
theorem create_live_stateGas
    (hglam : .glamsterdam ≤ fork)
    -- The creation runs the initcode, from no code address, with no value, and may write.
    (hcode : message.code = INITCODE) (hcodeAddress : message.codeAddress = none)
    (hvalue : message.value = 0) (hstatic : message.isStatic = false)
    -- The nonce of the new account does not wrap; EIP-684 asks for a nonce of 0.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The gas left covers the execution gas, and with the reservoir the state gas too.
    (hexec : DEPLOY_EXECUTION_GAS ≤ message.gas)
    (hstate : DEPLOY_EXECUTION_GAS + DEPLOY_STATE_GAS ≤ message.gas + message.reservoir)
    -- The gas of the message fits a word.
    (hlt : message.gas < 2 ^ 256) :
    ∃ ended, processCreateMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      ended.val.error = none ∧ Deployed message.currentTarget state ended.val.state ∧
      ended.val.gas.stateGasUsed = DEPLOY_STATE_GAS := by
  have hfork : .shapella ≤ fork := Nat.le_trans (by decide) hglam
  have hsize : CODE.size = 191 := NatCode.size_ofNat _ _
  have hslot : STORAGE_SET_STATE_GAS = 97920 := rfl
  have hdeploy : DEPLOY_STATE_GAS = 390150 := rfl
  unfold DEPLOY_EXECUTION_GAS at hexec hstate
  rw [hdeploy] at hstate ⊢
  obtain ⟨prepared, hprep⟩ := prepareCreation_isOk (fork := fork) state message.currentTarget
  have free : ¬CannotWrite message prepared := by
    rintro (h | h)
    · rw [hstatic] at h
      cases h
    · exact account_prepareCreation (Nat.le_trans (by decide) hfork) hnonce hprep h
  -- The constructor runs to its end, and leaves the gas that the deposit needs.
  obtain ⟨stopped, hrun, herr, hleft⟩ := ctor_frame_split
    (E := min (message.gas - 12300) (message.gas + message.reservoir - 110220))
    (state := prepared) (substate := substate) hglam hcode hvalue free (by omega) (by omega) hlt
    (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
  obtain ⟨hout, hwrites, horiginal⟩ : stopped.output = CODE ∧ _ ∧ _ := by
    rcases (ctor_frame_safe hfork hcode hrun).resolve_left fun h => h herr with ⟨h, -⟩ | h
    · rw [herr] at h
      cases h
    · exact h.2.2
  obtain ⟨ran, hran, rfl⟩ := processMessage_of_ctor (Nat.le_trans (by decide) hfork) hcodeAddress
    hvalue hrun herr
  -- The grant is one new slot, so the constructor uses its state gas.
  have hused := stateGasUsed_sub_of_ledgerCode hglam (by rw [hcode]; exact ledgerCode_INITCODE)
    (by simp only [precompileAddress, hcodeAddress, Option.bind_none]) hvalue hran herr
  have hempty : (message.currentTarget, U256.toBeBytes (authoritySlot SYSTEM_ADDRESS)) ∉
      prepared.freshSlots := fun h =>
    (TransactionState.mem_freshSlots.mp h).2 (storageOf_prepareCreation hprep _)
  rw [freshSlots_of_write hwrites horiginal,
    ite_eq_left ⟨originalOf_prepareCreation hprep _, by decide⟩,
    Finset.card_insert_of_notMem hempty,
    show (GasMeter.start message.gas message.reservoir : StateGasMeter).stateGasUsed = 0 from
      StateGasMeter.stateGasUsed_start _ _, hslot] at hused
  have hused' : ran.val.gas.stateGasUsed = 97920 := by omega
  -- The meter keeps its grant, so what the reservoir did not pay is a spill.
  have hgrant : ran.val.gas.grant = message.reservoir := StateGasMeter.processMessage_grant hran
  have hcommitted : ran.val.gas.committed = 0 := StateGasMeter.processMessage_committed hran
  have hmeter := hused'
  unfold StateGasMeter.stateGasUsed at hmeter
  rw [hgrant, hcommitted] at hmeter
  -- The deposit pays 36 gas for its hash, then the state gas of the code.
  have hword : OPCODE_KECCAK256_PER_WORD * wordCount 191 = 36 := rfl
  have hcpsb : 191 * CPSB = 292230 := rfl
  obtain ⟨deposited, hcharge⟩ := (chargeCodeDeposit_ok_iff hglam ran.val.gas 191).mpr
    (by rw [hword, hcpsb]; omega)
  obtain ⟨ended, _, -, hcreate, hended⟩ := processCreateMessage_of_chargeCodeDeposit_ok
    hglam hprep hran herr (by rw [hout]; exact CODE_prefix) (by rw [hout, hsize]; decide)
    (by rw [hout, hsize]; exact hcharge)
  have hok : ended.val.error = none := by
    rw [hended]
    exact herr
  refine ⟨ended, hcreate, hok, (create_safe_meter hfork hcode hcodeAddress hcreate hok).2, ?_⟩
  have hdeposit := stateGasUsed_chargeCodeDeposit hglam hcharge
  rw [hended]
  exact hdeposit.trans (by rw [hused']; rfl)

end SystemRegistryFv
