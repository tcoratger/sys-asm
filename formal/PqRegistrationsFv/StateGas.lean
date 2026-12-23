module

public import PqRegistrationsFv.Spec
public import EthLib.Execution.Proofs.State.FreshSlots
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import Mathlib.Data.Finset.Basic

/-!
# The state gas of the writes of a request

From Glamsterdam, each write pays the state gas of a new slot less a refill, by EIP-8037.

Those charges sum to the state gas of a new slot per slot that the writes make fresh.

A slot is fresh when its word was zero before the transaction and is not zero now.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork}

/-- The storage after writes in turn. -/
def applyWrites (writes : List (U256 × U256)) (read : U256 → U256) : U256 → U256 :=
  writes.foldl (fun r w => setSlot r w.1 w.2) read

/-- The slots that writes write, without repeats. -/
def writtenSlots (writes : List (U256 × U256)) : Finset U256 :=
  (writes.map Prod.fst).toFinset

/-- The slots of `K` whose word is not zero in `read`, and was zero before the transaction. -/
def freshIn (original read : U256 → U256) (K : Finset U256) : Finset U256 :=
  K.filter fun k => original k = 0 ∧ read k ≠ 0

/-- A slot of `K` is fresh in `read` when its word is not zero, and was zero before. -/
theorem mem_freshIn {original read : U256 → U256} {K : Finset U256} {k : U256} :
    k ∈ freshIn original read K ↔ k ∈ K ∧ original k = 0 ∧ read k ≠ 0 :=
  Finset.mem_filter

/-- The slots of `K` fresh in two storages that differ only at a slot of `K` differ only there.
-/
theorem card_freshIn_setSlot (original read : U256 → U256) {K : Finset U256} {k : U256}
    (hk : k ∈ K) (word : U256) :
    ((freshIn original (setSlot read k word) K).card : Int) - (freshIn original read K).card =
      (if original k = 0 ∧ word ≠ 0 then 1 else 0) -
        (if original k = 0 ∧ read k ≠ 0 then 1 else 0) := by
  have split : ∀ f : U256 → U256, ((freshIn original f K).card : Int) =
      (if original k = 0 ∧ f k ≠ 0 then 1 else 0) + (freshIn original f (K.erase k)).card := by
    intro f
    rw [← Finset.insert_erase hk]
    simp only [freshIn, Finset.filter_insert, Finset.erase_insert_eq_erase, Finset.erase_idem]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      push_cast
      omega
    · simp
  have rest : freshIn original (setSlot read k word) (K.erase k) =
      freshIn original read (K.erase k) :=
    Finset.filter_congr fun x hx => by
      simp [setSlot, (Finset.ne_of_mem_erase hx)]
  rw [split, split read, rest]
  simp [setSlot]
  omega

/-- From Glamsterdam, the state gas of one write is that of a new slot per fresh slot it adds. -/
theorem writeStateGas_eq (hfork : .glamsterdam ≤ fork) (original current new : U256) :
    (sstoreStateGas fork original current new : Int) - sstoreStateRefill fork original current new =
      STORAGE_SET_STATE_GAS * ((if original = 0 ∧ new ≠ 0 then 1 else 0) -
        (if original = 0 ∧ current ≠ 0 then 1 else 0)) := by
  simp only [sstoreStateGas_eq, sstoreStateRefill_eq, hfork, true_and]
  by_cases z : original = 0 <;> by_cases zc : current = 0 <;> by_cases zn : new = 0 <;>
    simp_all

/-- From Glamsterdam, writes pay the state gas of a new slot per slot that they make fresh.

The slots `K` hold every slot that the writes write. -/
theorem writesStateGas_eq (hfork : .glamsterdam ≤ fork) (original : U256 → U256)
    {K : Finset U256} :
    ∀ (writes : List (U256 × U256)) (read : U256 → U256), writtenSlots writes ⊆ K →
      writesStateGas fork original writes read =
        STORAGE_SET_STATE_GAS * (((freshIn original (applyWrites writes read) K).card : Int) -
          (freshIn original read K).card)
  | [], read, _ => by simp [writesStateGas, applyWrites]
  | (slot, word) :: rest, read, sub => by
    have hk : slot ∈ K := sub (by simp [writtenSlots])
    have sub' : writtenSlots rest ⊆ K := fun x hx => sub (by
      simp only [writtenSlots, List.mem_toFinset] at hx ⊢
      simp [hx])
    have ih := writesStateGas_eq hfork original rest (setSlot read slot word) sub'
    have step := card_freshIn_setSlot original read hk word
    simp only [writesStateGas, applyWrites, List.foldl_cons] at ih ⊢
    rw [ih, writeStateGas_eq hfork]
    rw [storageSetStateGas_eq] at *
    omega

/-- Writes outside the slots they write leave every other slot as it was. -/
theorem applyWrites_of_notMem :
    ∀ {writes : List (U256 × U256)} {read : U256 → U256} {k : U256}, k ∉ writtenSlots writes →
      applyWrites writes read k = read k
  | [], _, _, _ => rfl
  | (slot, word) :: rest, read, k, hk => by
    have hs : k ≠ slot := fun e => hk (by simp [writtenSlots, e])
    have hr : k ∉ writtenSlots rest := fun h => hk (by
      simp only [writtenSlots, List.mem_toFinset] at h ⊢
      simp [h])
    simp only [applyWrites, List.foldl_cons] at hr ⊢
    rw [show List.foldl (fun r (w : U256 × U256) => setSlot r w.1 w.2) (setSlot read slot word)
      rest = applyWrites rest (setSlot read slot word) from rfl, applyWrites_of_notMem hr]
    simp [setSlot, hs]

/-- The writes of an insertion into the queue, in turn, give the storage after it. -/
theorem applyWrites_insertWrites (words : List U256) (read : U256 → U256) :
    applyWrites (insertWrites words read) read = insert words read := by
  simp only [applyWrites, insertWrites, insert, List.foldl_append, List.foldl_map,
    List.foldl_cons, List.foldl_nil]

/-- From Glamsterdam, the writes of an insertion pay the state gas of a new slot per fresh slot. -/
theorem insertStateGas_eq (hfork : .glamsterdam ≤ fork) (original : U256 → U256)
    (words : List U256) (read : U256 → U256) :
    insertStateGas fork original words read =
      STORAGE_SET_STATE_GAS *
        (((freshIn original (insert words read) (writtenSlots (insertWrites words read))).card :
            Int) -
          (freshIn original read (writtenSlots (insertWrites words read))).card) := by
  rw [insertStateGas, writesStateGas_eq hfork original _ read (subset_refl _),
    applyWrites_insertWrites]

/-- From Glamsterdam, the writes of an insertion pay state gas only for slots that are zero.

Each slot it charges was zero before the transaction and is zero in `read`.

So a write over a word that is not zero pays no state gas. -/
theorem insertStateGas_le (hfork : .glamsterdam ≤ fork) (original : U256 → U256)
    (words : List U256) (read : U256 → U256) :
    insertStateGas fork original words read ≤
      STORAGE_SET_STATE_GAS * ((writtenSlots (insertWrites words read)).filter
        fun k => original k = 0 ∧ read k = 0).card := by
  rw [insertStateGas_eq hfork]
  generalize writtenSlots (insertWrites words read) = K
  -- A fresh slot after the writes is zero in `read`, or fresh in it already.
  have sub : freshIn original (insert words read) K ⊆
      K.filter (fun k => original k = 0 ∧ read k = 0) ∪ freshIn original read K := by
    intro k hk
    simp only [freshIn, Finset.mem_filter, Finset.mem_union] at hk ⊢
    by_cases z : read k = 0
    · exact .inl ⟨hk.1, hk.2.1, z⟩
    · exact .inr ⟨hk.1, hk.2.1, z⟩
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have : ((freshIn original (insert words read) K).card : Int) ≤
      (K.filter fun k => original k = 0 ∧ read k = 0).card + (freshIn original read K).card := by
    exact_mod_cast this
  rw [storageSetStateGas_eq] at *
  omega

/-- The writes of an insertion write at most one slot more than the number of words. -/
theorem card_writtenSlots_insertWrites (words : List U256) (read : U256 → U256) :
    (writtenSlots (insertWrites words read)).card ≤ words.length + 1 := by
  refine (List.toFinset_card_le _).trans ?_
  simp [insertWrites]

/-- From Glamsterdam, the writes of an insertion pay at most the state gas of a new slot each. -/
theorem insertStateGas_le_length (hfork : .glamsterdam ≤ fork) (original : U256 → U256)
    (words : List U256) (read : U256 → U256) :
    insertStateGas fork original words read ≤ STORAGE_SET_STATE_GAS * (words.length + 1) := by
  have h := insertStateGas_le hfork original words read
  have hc := (Finset.card_filter_le (writtenSlots (insertWrites words read))
    fun k => original k = 0 ∧ read k = 0).trans (card_writtenSlots_insertWrites words read)
  have : (((writtenSlots (insertWrites words read)).filter
      fun k => original k = 0 ∧ read k = 0).card : Int) ≤ words.length + 1 := by exact_mod_cast hc
  rw [storageSetStateGas_eq] at *
  omega

/-! ## The fresh slots of a state -/

/-- The words of the storage of an address before the transaction, by slot. -/
def originalOf (state : TransactionState) (address : Address) (slot : U256) : U256 :=
  state.getStorageOriginal address (U256.toBeBytes slot)

/-- A write of storage changes the fresh slots of the state only at the slots it may change.

The state keeps the words before the transaction, and changes no slot outside `K`. -/
theorem card_freshSlots_of_writesStorage {target : Address} {store : U256 → U256}
    {S post : TransactionState} (K : Finset U256) (hw : WritesStorage target store S post)
    (horig : post.getStorageOriginal = S.getStorageOriginal)
    (hout : ∀ k ∉ K, store k = storageOf S target k) :
    (post.freshSlots.card : Int) - S.freshSlots.card =
      ((freshIn (originalOf S target) store K).card : Int) -
        (freshIn (originalOf S target) (storageOf S target) K).card := by
  classical
  let f : U256 → Address × EthLib.Base.Bytes32 := fun k => (target, U256.toBeBytes k)
  have finj : Function.Injective f := fun a b h =>
    U256.toBeBytes_inj (Prod.mk.inj h).2
  let D := K.image f
  -- Outside the slots of `K`, the two states have the same fresh slots.
  have outside : post.freshSlots.filter (· ∉ D) = S.freshSlots.filter (· ∉ D) := by
    ext ⟨a, key⟩
    simp only [Finset.mem_filter, TransactionState.mem_freshSlots, horig]
    refine and_congr_left fun notIn => and_congr_right fun _ => ?_
    by_cases ha : a = target
    · subst ha
      have hk : U256.fromBeBytes key ∉ K := fun hk =>
        notIn (Finset.mem_image.mpr ⟨_, hk, by simp [f, U256.toBeBytes_fromBeBytes]⟩)
      have := hw.1 (U256.fromBeBytes key)
      rw [hout _ hk] at this
      simp only [storageOf, U256.toBeBytes_fromBeBytes] at this
      rw [this]
    · rw [hw.2.1 a key ha]
  -- On the slots of `K`, the fresh slots are the images of those of the storages.
  have inside : ∀ (T : TransactionState) (g : U256 → U256),
      (∀ k, T.getStorage target (U256.toBeBytes k) = g k) →
      T.getStorageOriginal = S.getStorageOriginal →
      T.freshSlots.filter (· ∈ D) = (freshIn (originalOf S target) g K).image f := by
    intro T g hg ho
    ext ⟨a, key⟩
    simp only [Finset.mem_filter, TransactionState.mem_freshSlots, Finset.mem_image, mem_freshIn,
      D, f, Prod.mk.injEq, ho, originalOf]
    constructor
    · rintro ⟨⟨h0, h1⟩, k, hk, rfl, rfl⟩
      exact ⟨k, ⟨hk, h0, by rw [← hg]; exact h1⟩, rfl, rfl⟩
    · rintro ⟨k, ⟨hk, h0, h1⟩, rfl, rfl⟩
      exact ⟨⟨h0, by rw [hg]; exact h1⟩, k, hk, rfl, rfl⟩
  have cp := Finset.card_filter_add_card_filter_not (s := post.freshSlots) (· ∈ D)
  have cs := Finset.card_filter_add_card_filter_not (s := S.freshSlots) (· ∈ D)
  rw [inside post store hw.1 horig, Finset.card_image_of_injective _ finj] at cp
  rw [inside S (storageOf S target) (fun _ => rfl) rfl, Finset.card_image_of_injective _ finj]
    at cs
  simp only [outside] at cp
  omega

/-! ## SSTORE keeps the words before the transaction -/

section Writes

open EthLib.Execution.Evm.Logic

variable {code : ByteArray} {message : Message fork} {memory : ByteArray} {substate : Substate}
  {returnData : ByteArray}

/-- From Berlin, SSTORE writes `new` at the slot `key`, and keeps the words before the transaction.

The budget is that of one counter, as for the other writes of the contracts. -/
theorem sstore_writes_original (hfork : .berlin ≤ fork) {pc : Nat} {key new : U256}
    {rest : List U256} {gas : Nat} {S : TransactionState} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 25000 * storageGasScale fork ≤ gas) :
    ∃ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' ∧
      S'.getStorageOriginal = S.getStorageOriginal ∧
      Hoare fork (At code message pc (key :: new :: rest) memory gas S substate returnData)
        fun evm => ∃ g ss, gas ≤ g + 22100 * storageGasScale fork ∧ ss.logs = substate.logs ∧
          At code message (pc + 1) rest memory g S' ss returnData evm := by
  have hscale := one_le_storageGasScale fork
  have hcost := sstoreTotalCost_le hfork
    (S.getStorageOriginal message.currentTarget (U256.toBeBytes key))
    (S.getStorage message.currentTarget (U256.toBeBytes key)) new
    (AccessKind.of (U256.toBeBytes key) (substate.accessedStorageKeys.getD message.currentTarget ∅))
  obtain ⟨S', hs, ho, horig, ha, hc, -, h⟩ := sstore_of_account (code := code) (pc := pc)
    (gas := gas) (rest := rest) (key := key) (new := new) (memory := memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte hstatic rfl
    (by simp only [CALL_STIPEND]; omega) (by omega) hacc
  refine ⟨S', ⟨fun slot => ?_, fun o k hne => ho o k (.inl hne), ha, hc⟩, horig,
    Triple.consequence h (fun _ h => h) fun evm h => by
      refine ⟨_, _, ?_, ?_, h⟩
      · omega
      · rfl⟩
  unfold storageOf setSlot
  by_cases hk : slot = key
  · subst hk
    simp only [ite_true]
    exact hs
  · simp only [hk, ite_false]
    exact ho _ _ (.inr fun e => hk (U256.toBeBytes_inj e))

/-- SSTORE of `new` at the slot `key`, then a specification from the frame after it.

The frame after it keeps the words before the transaction. -/
theorem sstore_then_original (hfork : .berlin ≤ fork) {pc : Nat} {key new : U256}
    {rest : List U256} {gas : Nat} {S : TransactionState} {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 25000 * storageGasScale fork ≤ gas)
    (next : ∀ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' →
      S'.getStorageOriginal = S.getStorageOriginal →
      (S'.getAccountOptional message.currentTarget).isSome = true → ∀ g ss,
      gas ≤ g + 22100 * storageGasScale fork → ss.logs = substate.logs →
      Spec fork (At code message (pc + 1) rest memory g S' ss returnData) Q) :
    Spec fork (At code message pc (key :: new :: rest) memory gas S substate returnData) Q := by
  obtain ⟨S', hw, horig, h⟩ := sstore_writes_original (rest := rest) (memory := memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte hstatic hacc hgas
  exact Triple.seq h (Triple.of_gas_logs fun g ss hg hl =>
    next S' hw horig (by rw [hw.2.2.1]; exact hacc) g ss hg hl)

end Writes

end PqRegistrationsFv
