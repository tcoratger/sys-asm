module

public import SystemRegistryFv.Live

/-!
# The state gas of a call of the registry

- From Glamsterdam, a call pays state gas only for its one write, by EIP-8037.
- That is 97,920 for a slot that was 0 before the transaction and becomes nonzero.
- It is -97,920 for such a slot cleared back.
- A call that fails pays none.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-- The words of the storage of an address before the transaction, by slot. -/
def originalOf (state : TransactionState) (address : Address) (slot : U256) : U256 :=
  state.getStorageOriginal address (U256.toBeBytes slot)

/-- One write changes the fresh slots of a state at its slot only. -/
theorem freshSlots_of_write {target : Address} {slot word : U256} {post : TransactionState}
    (hw : WritesStorage target (setSlot (storageOf state target) slot word) state post)
    (horiginal : post.getStorageOriginal = state.getStorageOriginal) :
    post.freshSlots =
      if originalOf state target slot = 0 ∧ word ≠ 0 then
        insert (target, U256.toBeBytes slot) state.freshSlots
      else state.freshSlots.erase (target, U256.toBeBytes slot) := by
  ext ⟨address, key⟩
  rw [TransactionState.mem_freshSlots, horiginal]
  by_cases hp : (address, key) = (target, U256.toBeBytes slot)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hnew : post.getStorage address (U256.toBeBytes slot) = word := by
      have := hw.1 slot
      simpa [storageOf, setSlot] using this
    rw [hnew]
    by_cases hc : originalOf state address slot = 0 ∧ word ≠ 0
    · rw [ite_eq_left hc]
      exact iff_of_true hc (Finset.mem_insert_self _ _)
    · rw [ite_eq_right hc]
      exact iff_of_false hc (Finset.notMem_erase _ _)
  · -- Every other slot keeps its word.
    have hold : post.getStorage address key = state.getStorage address key := by
      by_cases ha : address = target
      · subst ha
        have hk : U256.fromBeBytes key ≠ slot := fun h => hp (by
          rw [← h, U256.toBeBytes_fromBeBytes])
        have := hw.1 (U256.fromBeBytes key)
        simpa [storageOf, setSlot, hk, U256.toBeBytes_fromBeBytes] using this
      · exact hw.2.1 _ _ ha
    rw [hold]
    split <;> simp [Finset.mem_insert, Finset.mem_erase, hp, TransactionState.mem_freshSlots]

/-- From Glamsterdam, the state gas of an outcome is that of a new slot per fresh slot it adds. -/
theorem stateGas_eq_freshSlots (hfork : .glamsterdam ≤ fork) {outcome : Outcome}
    {target : Address} {post : TransactionState}
    (hw : WritesStorage target (outcome.store (storageOf state target)) state post)
    (horiginal : post.getStorageOriginal = state.getStorageOriginal) :
    outcome.stateGas fork (originalOf state target) (storageOf state target) =
      STORAGE_SET_STATE_GAS * ((post.freshSlots.card : Int) - state.freshSlots.card) := by
  unfold Outcome.stateGas
  unfold Outcome.store at hw
  split
  · -- With no write, every word stays, so the fresh slots do too.
    rename_i hnone
    simp only [hnone] at hw
    have same : post.freshSlots = state.freshSlots :=
      freshSlots_of_writesStorage_self hw horiginal
    rw [same]
    simp
  · rename_i slot word hsome
    simp only [hsome] at hw
    have hmem : (target, U256.toBeBytes slot) ∈ state.freshSlots ↔
        originalOf state target slot = 0 ∧ storageOf state target slot ≠ 0 :=
      TransactionState.mem_freshSlots
    rw [freshSlots_of_write hw horiginal, sstoreStateGas_eq, sstoreStateRefill_eq]
    by_cases h0 : originalOf state target slot = 0 <;>
      by_cases h1 : storageOf state target slot = 0 <;> by_cases h2 : word = 0 <;>
      simp only [h0, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false,
        iff_true, iff_false, ge_iff_le, hfork, ite_true, ite_false] at hmem ⊢
    -- The slot joins the fresh slots, leaves them, or changes nothing.
    all_goals first
      | (rw [Finset.card_insert_of_notMem hmem, storageSetStateGas_eq]; omega)
      | (rw [Finset.insert_eq_of_mem hmem, storageSetStateGas_eq]; omega)
      | (rw [Finset.erase_eq_of_notMem hmem, storageSetStateGas_eq]; omega)
      | (have hcard := Finset.card_erase_add_one hmem
         rw [storageSetStateGas_eq]
         omega)

/-- An outcome pays at most the state gas of one new slot, 97,920. -/
theorem stateGas_le (outcome : Outcome) (original read : U256 → U256) :
    outcome.stateGas fork original read ≤ STORAGE_SET_STATE_GAS := by
  unfold Outcome.stateGas
  split
  · exact Int.natCast_nonneg _
  · rename_i slot word _
    have := sstoreStateGas_le (fork := fork) (original slot) (read slot) word
    omega

/-- **From Glamsterdam, a call pays exactly the state gas of its write, and none if it fails.** -/
theorem call_stateGas {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The meter is one that a message starts with: no spill, and its reservoir as baseline.
    (hentry : meter.spill = 0 ∧ meter.baseline = meter.reservoir)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    -- With no error, the state gas used is that of the outcome of the specification.
    (ended.val.error = none → ∃ outcome, callOf message state = some outcome ∧
      ended.val.gas.stateGasUsed = meter.stateGasUsed + outcome.stateGas fork
        (originalOf state message.currentTarget) (storageOf state message.currentTarget)) ∧
    -- With an error, the call uses none.
    (ended.val.error ≠ none → ended.val.gas.stateGasUsed = meter.stateGasUsed) := by
  refine ⟨fun ok => ?_, stateGasUsed_processMessage_of_error_from hentry hrun⟩
  have hsafe := call_safe_meter (Nat.le_trans (by decide) hfork) hcode hself hdata hrun
  obtain ⟨outcome, hcall, hends, -⟩ := hsafe.1 ok
  refine ⟨outcome, hcall, ?_⟩
  have hvalue : message.value = 0 := by
    by_contra hv
    rw [callOf, call, ite_eq_left hv] at hcall
    cases hcall
  have hused := stateGasUsed_sub_of_ledgerCode hfork (by rw [hcode]; exact ledgerCode_CODE)
    hself hvalue hrun ok
  rw [stateGas_eq_freshSlots hfork hends.2.2.1 hends.2.2.2.2]
  omega

end SystemRegistryFv
