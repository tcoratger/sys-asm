module

public import DepositFv.Outcome

/-!
# How the two storages change, one step after the other

- A step that only reads keeps both storages.
- A write to one of the two addresses replaces one storage, as the two addresses differ.
- Each step keeps every other storage, the accounts and the codes.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (U256 Address)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {self : Address} {storages : Storages} {own registry : U256 → U256}
  {entry before after : TransactionState}

/-- A state that reads as another has the storage of that state. -/
theorem storageOf_of_readsAs (reads : TransactionState.ReadsAs after before) (target : Address) :
    storageOf after target = storageOf before target :=
  funext fun _ => by rw [storageOf, storageOf, (reads.1 target (by simp)).2.1]

/-- A state holds its own two storages. -/
theorem Leaves.refl (self : Address) (entry : TransactionState) :
    Leaves self (storagesOf entry self) entry entry :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A step that only reads keeps both storages. -/
theorem Leaves.readsAs (leaves : Leaves self storages entry before)
    (reads : TransactionState.ReadsAs after before) : Leaves self storages entry after := by
  obtain ⟨own, registry, others, accounts, codes⟩ := leaves
  exact ⟨(storageOf_of_readsAs reads self).trans own,
    (storageOf_of_readsAs reads REGISTRY_ADDRESS).trans registry,
    fun other key ne ne' => ((reads.1 other (by simp)).2.1 key).trans (others other key ne ne'),
    fun other => (reads.1 other (by simp)).1.trans (accounts other),
    fun codeHash => (reads.2 codeHash).trans (codes codeHash)⟩

/-- A write to the deposit contract replaces its storage, and keeps that of the registry. -/
theorem Leaves.writesOwn (leaves : Leaves self storages entry before)
    (apart : REGISTRY_ADDRESS ≠ self) (writes : WritesStorage self own before after) :
    Leaves self { storages with own } entry after := by
  obtain ⟨-, registry, others, accounts, codes⟩ := leaves
  exact ⟨funext writes.1, (funext fun _ => writes.2.1 _ _ apart).trans registry,
    fun other key ne ne' => (writes.2.1 other key ne).trans (others other key ne ne'),
    fun other => (writes.2.2.1 other).trans (accounts other),
    fun codeHash => (writes.2.2.2 codeHash).trans (codes codeHash)⟩

/-- A write to the registry replaces its storage, and keeps that of the deposit contract. -/
theorem Leaves.writesRegistry (leaves : Leaves self storages entry before)
    (apart : REGISTRY_ADDRESS ≠ self)
    (writes : WritesStorage REGISTRY_ADDRESS registry before after) :
    Leaves self { storages with registry } entry after := by
  obtain ⟨own, -, others, accounts, codes⟩ := leaves
  exact ⟨(funext fun _ => writes.2.1 _ _ apart.symm).trans own, funext writes.1,
    fun other key ne ne' => (writes.2.1 other key ne').trans (others other key ne ne'),
    fun other => (writes.2.2.1 other).trans (accounts other),
    fun codeHash => (writes.2.2.2 codeHash).trans (codes codeHash)⟩

/-- The state after holds the same code at an address. -/
theorem Leaves.getCode (leaves : Leaves self storages entry after) {address : Address}
    {held : ByteArray} (hcode : entry.getCode (entry.getAccount address).codeHash = .ok held) :
    after.getCode (after.getAccount address).codeHash = .ok held := by
  obtain ⟨-, -, -, accounts, codes⟩ := leaves
  rw [codes, TransactionState.getAccount, accounts]
  exact hcode

/-- With the storage of the registry of the start, only the deposit contract has written. -/
theorem Leaves.writesStorage (leaves : Leaves self storages entry after)
    (kept : storages.registry = storageOf entry REGISTRY_ADDRESS) :
    WritesStorage self storages.own entry after := by
  obtain ⟨own, registry, others, accounts, codes⟩ := leaves
  refine ⟨congrFun own, fun other key ne => ?_, accounts, codes⟩
  by_cases same : other = REGISTRY_ADDRESS
  · subst same
    have word := congrFun (registry.trans kept) (U256.fromBeBytes key)
    rwa [storageOf, storageOf, U256.toBeBytes_fromBeBytes] at word
  · exact others other key ne same

end DepositFv
