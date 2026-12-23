module

public import PqRegistrationsFv.SplitSteps
public import PqRegistrationsFv.Validator.LiveMeter
public import PqRegistrationsFv.Xmss

/-!
# Liveness of the validator contract with execution gas and reservoir apart

- From Glamsterdam, a call needs execution gas for its add path, and state gas for its six writes.
- The state gas may come from the reservoir, the execution gas only from the gas left.
- Up to the enqueue, the run follows a run under one counter, and draws no state gas.
- The enqueue runs straight under the state gas meter, on 80,000 execution gas.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)
open PqRegistrationsFv.Input (xor_size)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

local macro "vc" : tactic => `(tactic| ((try simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod,
  Nat.reduceAdd]) <;> evm_code [CODE, CODE_NUMBER, CODE_SIZE]))
local macro "rm" : term => `((by simp [STACK_LIMIT]))
local macro "vd" : tactic => `(tactic| ((try simp only [CODE, CODE_NUMBER, CODE_SIZE,
  NatCode.pushData_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
  Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceShiftRight]) <;> decide))
local macro "fee" : term => `((Nat.sub_add_cancel (by vd)).le)
local macro "tbl" : term => `((by simp [instruction, stackOnlyStep, HOrElse.hOrElse,
  OrElse.orElse, Option.orElse]))

/-- The enqueue runs to STOP with no error, on 80,000 execution gas and six slots of state gas. -/
theorem tailS (hfork : .glamsterdam ≤ fork) (hstatic : message.isStatic = false) {sw : U256}
    {size : Nat} (hmem : size = 0 ∨ size = 2624) :
    Hoare fork (AtS CODE message 275 [sw] size 6 80000)
      fun evm => evm.running = false ∧ evm.error = none := by
  rcases hmem with rfl | rfl
  all_goals
    refine Triple.seq (jumpdestS (by vc) (by vc) fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (sloadS (by vc) (by vc) fee) ?_
    refine Triple.exists_pre fun w => ?_
    refine Triple.seq (dupS (byte := 0x80) (n := 0) (by vc) (by vc) rfl rfl rm fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x02) (f := mul) (cost := OPCODE_MUL) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (swapS (byte := 0x91) (n := 1) (by vc) (by vc) rfl rfl fee) ?_
    refine Triple.seq (callerS (by vc) (by vc) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x17) (f := bitwiseOr) (cost := OPCODE_OR) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (dupS (byte := 0x82) (n := 2) (by vc) (by vc) rfl rfl rm fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    refine Triple.seq (swapS (byte := 0x90) (n := 0) (by vc) (by vc) rfl rfl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
      (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
    refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
    refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
    refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
    refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
    refine Triple.seq (swapS (byte := 0x90) (n := 0) (by vc) (by vc) rfl rfl fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    refine Triple.seq (callerS (by vc) (by vc) rm fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x1b) (f := bitwiseShl) (cost := OPCODE_SHL) (by vc) (by vc)
      (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
      (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
    refine Triple.seq (mstoreS (by vc) (by vc) (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
      (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (calldatacopyS (by vc) (by vc) (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
      (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
    refine Triple.seq (log0S (by vc) (by vc) hstatic (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
    refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
      (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
    refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
    exact stopS (by vc) (by vc)

/-! ## Up to the enqueue, under one counter -/

/-- A running frame at the enqueue, at most 25,842 gas below `gas`, with reads only since `state`.

Its memory holds 0 bytes, after a consolidation, or 2,624, after the check. -/
def AtEnqueue (message : Message fork) (state : TransactionState) (gas : Nat)
    (evm : Evm fork Nat) : Prop :=
  ∃ sw g S ss rd, At CODE message 275 [sw] evm.memory g S ss rd evm ∧
    (evm.memory.size = 0 ∨ evm.memory.size = 2624) ∧ gas ≤ g + 25842 ∧ state.ReadsMore S

/-- A frame that reverts as the add function rejects, or a frame at the enqueue. -/
def RevertOrEnqueue (verdict : ByteArray → Bool) (message : Message fork)
    (state : TransactionState) (gas : Nat) (evm : Evm fork Nat) : Prop :=
  (evm.running = false ∧ Answer state none evm ∧ addV verdict message state = none) ∨
    AtEnqueue message state gas evm

/-- A revert on a call that the add function rejects. -/
theorem revertOn {verdict : ByteArray → Bool} {P : Evm fork Nat → Prop}
    (hadd : addV verdict message state = none) (h : Spec fork P (Answer state none)) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage P
      (RevertOrEnqueue verdict message state gas) :=
  HoareOn.consequence (SpecOn.of_spec h) (fun _ h => h) fun _ h => .inl ⟨h.1, h.2, hadd⟩

/-- A check that passes reads the sweep threshold and reaches the enqueue. -/
theorem check_passesH {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hfork : .shapella ≤ fork) (herr : err = 0) (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 262 [err] memory g S ss returnData)
      (At CODE message 275
        [bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))] memory
        (g - 31) S ss returnData) := by
  iterate 8 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A consolidation whose PQ data starts with 32 zero bytes reaches the enqueue with no sweep. -/
theorem to_enqueueH {S : TransactionState} {ss : Substate} {g : Nat}
    (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 128) (hword : loadWord message.calldata 48 32 = 0)
    (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 275 [0] .empty (g - 74) S ss returnData) := by
  have hdata : message.calldata.size < 2 ^ 256 := by omega
  have h1 := (equal_size (k := 2394) (by decide) hdata).mpr (by omega)
  have h2 := (xor_size (k := 128) (by decide) hdata).mpr hsize
  iterate 17 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A call from another address reverts as the add function rejects, or reaches the enqueue.

It reaches the enqueue with at most 25,842 gas spent, with only reads of the state. -/
theorem reach_enqueue {verdict : ByteArray → Bool}
    (hfork : .shapella ≤ fork) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT) (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 26100 ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      (RevertOrEnqueue verdict message state gas) := by
  by_cases hv : message.value = 0
  case neg =>
    exact revertOn (by simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or,
      ↓reduceIte]) (revert_value hcaller hv hfork (by omega))
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · exact revertOn (by simp only [addV, addValidator, ne_eq, hinh, or_true, ↓reduceIte])
      (revert_inhibitor hcaller hv hinh hfork (by omega))
  have hrest : addV verdict message state =
      if message.calldata.size = 2394 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then none
        else if verdict (verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
            (popMessage VALIDATOR_POP_DOMAIN (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
              (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
            (message.calldata.extract 130 2394)) then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
              (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
        else none
      else if message.calldata.size = 128 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2)) (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2))
        else none
      else none := by
    simp only [addV, addValidator, ne_eq, hv, hinh, not_true_eq_false, or_false, ↓reduceIte]
  -- The head: the caller, the value and the inhibitor.
  refine HoareOn.seq (HoareOn.of_hoare (head hcaller hv hinh hfork (by omega))) ?_
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate //
        p.1 ≤ gas ∧ gas ≤ p.1 + 2200 ∧ p.2.logs = substate.logs }) evm =>
      At CODE message 72 [] .empty x.1.1
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) x.1.2 returnData evm)
    (fun _ ⟨g, ss, hg, hg', hl, h⟩ => ⟨⟨(g, ss), hg, hg', hl⟩, h⟩) fun x => ?_
  obtain ⟨hg, hg', -⟩ := x.2
  generalize x.1.1 = g at hg hg' ⊢
  generalize x.1.2 = ss
  have hreads : TransactionState.ReadsAs
      (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) state :=
    (TransactionState.ReadsAs.refl _).recordStorageRead _ _
  have hmore := TransactionState.ReadsMore.recordStorageRead state message.currentTarget
    (U256.toBeBytes 0)
  by_cases h2394 : message.calldata.size = 2394
  · by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A registration with a consolidation marker reverts.
      exact revertOn (by rw [hrest]; simp only [h2394, ↓reduceIte,
        (consolidation_iff (by omega)).mpr hw]) (revert_registration hreads hfork h2394 hw
          (by omega))
    have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
      Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
    -- The check of the proof of possession.
    refine HoareOn.seq (HoareOn.of_hoare (to_check h2394 hw (by omega))) ?_
    refine HoareOn.seq (HoareOn.consequence (pop_checkOn (o := 109) (sigAt := 130)
      (verdict := verdict) (gas := g - 44) (substate := ss) (returnData := returnData)
      (state := state.recordStorageRead message.currentTarget (U256.toBeBytes 0))
      relocated_validator
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, VALIDATOR_POP_DOMAIN])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) hfork hcode hpre hdepth
      (by unfold POP_GAS; omega) (by omega)) (fun _ h => known_of_at_empty h) fun _ h => h) ?_
    -- From each gas and substate after the check.
    refine HoareOn.of_exists
      (R := fun (y : { p : Nat × Substate //
          g - 44 ≤ p.1 + POP_COST ∧ p.2.logs = ss.logs }) evm =>
        Known CODE message (109 + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130)) 0#256]
          2624 [(0, wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130))] y.1.1
          (((state.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordAccountRead
            LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) y.1.2
          (wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130)) evm)
      (fun _ ⟨g', ss', hg, hl, h⟩ => ⟨⟨(g', ss'), hg, hl⟩, h⟩) fun y => ?_
    obtain ⟨hg2, -⟩ := y.2
    generalize y.1.1 = g2 at hg2 ⊢
    generalize y.1.2 = ss2
    unfold POP_COST CALL_COST VERIFIER_GAS at hg2
    by_cases hver : verdict (verifyCalldata (popKey message)
        (wordBytes (popHash VALIDATOR_POP_DOMAIN message) ++ zeros 8) (popSig message 130)) = true
    · -- The verifier accepts: the frame reaches the enqueue.
      have herr := err_eq_zero.mpr hver
      refine HoareOn.of_hoare fun evm hk => ?_
      obtain ⟨after, reach, hat⟩ :=
        check_passesH (memory := evm.memory) hfork herr (by omega) evm hk.1
      refine ⟨after, reach, .inr ⟨_, _, _, _, _, by rw [hat.2.2.2.2.2.1]; exact hat,
        by rw [hat.2.2.2.2.2.1]; exact .inr hk.2.1, by omega,
        (hmore.trans (TransactionState.ReadsMore.recordAccountRead _ _)).trans
          (TransactionState.ReadsMore.recordAccountRead _ _)⟩⟩
    · -- The verifier rejects: the call reverts.
      have herr : bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130))
          0#256 ≠ 0 := fun h => hver (err_eq_zero.mp h)
      refine revertOn ?_ fun evm hk => revert_check (memory := evm.memory)
        ((hreads.recordAccountRead _).recordAccountRead _) hfork herr (by omega) evm hk.1
      rw [hrest]
      simp only [h2394, ↓reduceIte, hc, Bool.false_eq_true]
      rw [← pop_calldata_validator (domain := VALIDATOR_POP_DOMAIN) h2394]
      simp only [hver, Bool.false_eq_true, ↓reduceIte]
  by_cases h128 : message.calldata.size = 128
  · by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A consolidation reaches the enqueue with no sweep threshold.
      refine HoareOn.of_hoare fun evm hat0 => ?_
      obtain ⟨after, reach, hat⟩ := to_enqueueH hfork h128 hw (by omega) evm hat0
      refine ⟨after, reach, .inr ⟨_, _, _, _, _, by rw [hat.2.2.2.2.2.1]; exact hat,
        by rw [hat.2.2.2.2.2.1]; exact .inl rfl, by omega, hmore⟩⟩
    · -- A consolidation with some PQ data reverts.
      have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
        Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
      exact revertOn (by rw [hrest]; simp [h128, hc])
        (revert_consolidation hreads hfork h128 hw (by omega))
  · -- Any other size reverts.
    exact revertOn (by rw [hrest]; simp only [h2394, h128, ↓reduceIte])
      (revert_size hreads hfork hdata h2394 h128 (by omega))

/-! ## The frame under the state gas meter -/

/-- **From Glamsterdam, the frame of a call runs to its end as the add function says.**

It holds from any state gas meter with no spill, its execution gas and reservoir apart. -/
theorem frame_split {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .glamsterdam ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message) (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256) (hlt : message.gas < 2 ^ 256)
    (hspill : meter.spill = 0) (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ meter.gasLeft + meter.reservoir) :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate meter) held = .ok stopped ∧
      match addV xmssVerdict message state with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none =>
        TransactionState.ReadsAs stopped.state state ∧ stopped.error = some .revert ∧
          stopped.output = .empty := by
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  unfold EXEC_GAS_VALIDATOR at hexec hstate
  have fits : GasMeter.gasHeld meter < 2 ^ 256 := Nat.lt_of_le_of_lt held hlt
  have hleft : meter.gasLeft < 2 ^ 256 := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at fits
    omega
  -- Up to the enqueue, or to a revert, under one counter, carried to the meter.
  obtain ⟨after, reach, ⟨low, hq, covers⟩, hledger, hkept⟩ := lift_split hfork
    (reach_enqueue (verdict := xmssVerdict) (returnData := .empty) hsh hcaller hvcode hpre hdepth
      hdata (by omega) hleft)
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
    (fun _ h => h.elim (fun h => .inr h.2.1.2.1) fun ⟨_, _, _, _, _, hat, _⟩ =>
      .inl hat.2.2.2.2.2.2.2.2.1)
    (covered_startFrame_from hcode state substate fits)
    (by show LedgerCode message.code = true; rw [hcode]; exact ledgerCode_CODE) held
  have hrun := runFrame_eq_of_reaches (runChild := processRunner fork message.gas)
    StepBy.gasHeld_le StepBy.runFrame_eq reach held
  rcases hq with ⟨hstop, ⟨hreads, herr, hout⟩, hadd⟩ | ⟨sw, g, S, ss, rd, hat, hmem, hg, hmore⟩
  · -- A revert: the frame stops as the frame under one counter.
    obtain ⟨m, -, rfl⟩ := covers.followsMeter_of_stopped hstop
    refine ⟨_, hrun.trans (runFrame_of_running_eq_false hstop), ?_⟩
    rw [hadd]
    exact ⟨hreads, herr, hout⟩
  -- The enqueue: the frame at its JUMPDEST holds the budget of the straight code.
  obtain ⟨m, hle, rfl⟩ := covers.followsMeter (op := .jumpdest)
    (by rw [hat.1, hat.2.2.2.1]; simp only [CODE, CODE_NUMBER, CODE_SIZE,
      NatCode.byteAtOrZero_ofNat]; decide) rfl
  have hgas : low.gas = g := hat.2.2.2.2.2.2.1
  have hS : low.state = S := hat.2.2.2.2.2.2.2.2.2.2.1
  have hres : meter.reservoir ≤ m.reservoir := by
    refine reservoir_le_of_ledger (n := state.freshSlots.card) ?_ hkept hspill
    have h := hledger hat.2.2.2.2.2.2.2.2.1
    unfold slotLedger at h
    simp only [withStateGas, hS, freshSlots_of_readsMore hmore] at h
    exact h
  have hat' : AtS CODE message 275 [sw] low.memory.size 6 80000 (withStateGas low m) := by
    refine ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, rfl, hat.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
    · simp only [withStateGas, hS]
      rw [hmore.rest]
      exact hacc
    · simp only [withStateGas]
      omega
    · simp only [withStateGas]
      omega
  -- The straight code runs to STOP with no error.
  obtain ⟨stopped, reach2, hstop, herr⟩ := tailS hfork (hat.2.2.1 ▸ hstatic) hmem _ hat'
  have hrun' := hrun.trans (runFrame_of_reaches reach2 hstop _)
  refine ⟨stopped, hrun', ?_⟩
  -- What it does is what the add function says.
  have h := frame_safe_meter hsh hcode hcaller hdata (Or.inl ⟨hvcode, rfl⟩)
    (fun _ => verifierSound_xmss hsh) hpre hrun' herr
  revert h
  rcases addV xmssVerdict message state with _ | ⟨store, data⟩
  · exact False.elim
  · exact fun ⟨hout, hw, hl, _⟩ => ⟨herr, hout, hw, hl⟩

/-! ## Liveness with execution gas and reservoir apart -/

/-- **From Glamsterdam, a call never aborts on enough execution gas and reservoir apart.**

- The execution gas left covers `EXEC_GAS_VALIDATOR`, the add path without its state gas.
- With the reservoir, it also covers the state gas of six new slots, by EIP-8037.
- The meter is any with no spill, as after the state gas charges of EIP-7702 authorizations.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start. -/
theorem add_live_validator_split {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- No state gas has spilled into the gas left of the meter yet.
    (hspill : meter.spill = 0)
    -- The execution gas left covers the add path without its state gas.
    (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    -- With the reservoir, it also covers six new slots of state gas.
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ meter.gasLeft + meter.reservoir)
    -- GAS pushes the gas left as a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    -- The message ends with no abort, as the EIP's add function says.
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val :=
  addLive_of_frame_meter (Nat.le_trans (by decide) hfork) hself hmove
    (fun _ => frame_split hfork hcode hcaller hstatic hacc hvcode hpre hdepth hdata hlt hspill
      hexec hstate)
    fun hv => ⟨by simp only [addV, addValidator, ne_eq, hv, not_false_eq_true, true_or,
        ↓reduceIte],
      runFrame_revert_value_meter (Nat.le_trans (by decide) hfork) hcode hcaller hv
        (by unfold EXEC_GAS_VALIDATOR at hexec; omega) hlt⟩

/-- **From Glamsterdam, a message never aborts on enough execution gas and reservoir apart.**

- Its gas covers `EXEC_GAS_VALIDATOR`, the add path without its state gas.
- With its reservoir, it also covers the state gas of six new slots, by EIP-8037.
- The call ends with no error exactly when the EIP accepts, with the EIP's writes and log.
- Otherwise it reverts with no output, and the state reads as at the start. -/
theorem add_live_validator_split_start
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The gas of the message covers the add path without its state gas.
    (hexec : EXEC_GAS_VALIDATOR ≤ message.gas)
    -- With the reservoir of the message, it also covers six new slots of state gas.
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ message.gas + message.reservoir)
    -- GAS pushes the gas left as a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    -- The message ends with no abort, as the EIP's add function says.
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      AddLive (addV xmssVerdict message state) message state substate ended.val :=
  -- The meter that a message starts with holds its gas and its reservoir, with no spill.
  add_live_validator_split (meter := GasMeter.start message.gas message.reservoir) hfork hcode
    hself hcaller hstatic hacc hvcode hpre hdepth hdata rfl hexec hstate hlt hmove

/-- From Glamsterdam, on enough execution gas and reservoir apart, a call ends with no error
exactly when the EIP accepts. -/
theorem ok_iff_accepts_validator_split {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hspill : meter.spill = 0) (hexec : EXEC_GAS_VALIDATOR ≤ meter.gasLeft)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ meter.gasLeft + meter.reservoir)
    (hlt : message.gas < 2 ^ 256) (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) := by
  obtain ⟨ended, hrun, hlive⟩ := add_live_validator_split hfork hcode hself hcaller hstatic hacc
    hvcode hpre hdepth hdata hspill hexec hstate hlt hmove
  exact ⟨ended, hrun, hlive.ok_iff⟩

/-- From Glamsterdam, on enough gas and reservoir apart, a message ends with no error exactly
when the EIP accepts. -/
theorem ok_iff_accepts_validator_split_start
    (hfork : .glamsterdam ≤ fork)
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = false)
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    (hvcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : NoPrecompileAtVerifier message)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hdata : message.calldata.size < 2 ^ 256)
    (hexec : EXEC_GAS_VALIDATOR ≤ message.gas)
    (hstate : EXEC_GAS_VALIDATOR + 6 * STORAGE_SET_STATE_GAS ≤ message.gas + message.reservoir)
    (hlt : message.gas < 2 ^ 256) (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := StateGasMeter) fork message state substate = .ok ended ∧
      (ended.val.error = none ↔ (addV xmssVerdict message state).isSome) :=
  ok_iff_accepts_validator_split (meter := GasMeter.start message.gas message.reservoir) hfork
    hcode hself hcaller hstatic hacc hvcode hpre hdepth hdata rfl hexec hstate hlt hmove

end PqRegistrationsFv.Validator
