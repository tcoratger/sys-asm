module

public import PqRegistrationsFv.AnyGas
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# Reads and writes of storage over steps monotone in gas

- SLOAD and SSTORE of the request queues, as in EthLib, over steps monotone in gas.
- SSTORE in a static frame, or on a missing account, is stuck instead.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage sloadPrice_le)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {code : ByteArray} {message : Message fork}
  {memory : ByteArray} {substate : Substate} {returnData : ByteArray}

/-- From Berlin, SSTORE writes `new` at the slot `key`, over steps monotone in gas.

It keeps the words of storage before the transaction. -/
theorem sstore_writesG (hfork : .berlin ≤ fork) {pc : Nat} {key new : U256} {rest : List U256}
    {gas : Nat} {S : TransactionState} (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 25000 * storageGasScale fork ≤ gas) :
    ∃ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' ∧
      S'.getStorageOriginal = S.getStorageOriginal ∧
      HoareG fork (At code message pc (key :: new :: rest) memory gas S substate returnData)
        fun evm => ∃ g ss, gas ≤ g + 22100 * storageGasScale fork ∧ ss.logs = substate.logs ∧
          At code message (pc + 1) rest memory g S' ss returnData evm := by
  have hscale := one_le_storageGasScale fork
  have hcost := sstoreTotalCost_le hfork
    (S.getStorageOriginal message.currentTarget (U256.toBeBytes key))
    (S.getStorage message.currentTarget (U256.toBeBytes key)) new
    (AccessKind.of (U256.toBeBytes key) (substate.accessedStorageKeys.getD message.currentTarget ∅))
  obtain ⟨S', hs, ho, horig, ha, hc, -, h⟩ := sstore_of_accountG (code := code) (pc := pc)
    (gas := gas) (rest := rest) (key := key) (new := new) (memory := memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte hstatic rfl
    (by simp only [GasCosts.CALL_STIPEND]; omega) (by omega) hacc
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

/-- SSTORE, followed by a triple from the frame after it, or a stuck frame.

The frame after it keeps the words of storage before the transaction.

The write is stuck in a static frame, or when the account of the contract is missing. -/
theorem sstore_thenG (hfork : .berlin ≤ fork) {pc : Nat} {key new : U256} {rest : List U256}
    {gas : Nat} {S : TransactionState} {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hgas : 25000 * storageGasScale fork ≤ gas)
    (next : message.isStatic = false → ∀ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' →
      S'.getStorageOriginal = S.getStorageOriginal →
      (S'.getAccountOptional message.currentTarget).isSome = true → ∀ g ss,
      gas ≤ g + 22100 * storageGasScale fork → ss.logs = substate.logs →
      HoareG fork (At code message (pc + 1) rest memory g S' ss returnData)
        fun z => (z.running = false ∧ Q z) ∨ Stuck z) :
    HoareG fork (At code message pc (key :: new :: rest) memory gas S substate returnData)
      fun z => (z.running = false ∧ Q z) ∨ Stuck z := by
  by_cases bad : message.isStatic = true ∨ S.getAccountOptional message.currentTarget = none
  · exact (sstore_stuck hlt hbyte bad).consequence (fun _ h => h) fun _ h => .inr h
  have hstatic : message.isStatic = false := by
    cases h : message.isStatic
    · rfl
    · exact absurd (.inl h) bad
  have hacc : (S.getAccountOptional message.currentTarget).isSome = true :=
    Option.isSome_iff_ne_none.mpr fun h => bad (.inr h)
  obtain ⟨S', hw, horig, h⟩ := sstore_writesG (rest := rest) (memory := memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte hstatic hacc hgas
  exact Triple.seq h (Triple.of_gas_logs fun g ss hg hl =>
    next hstatic S' hw horig (by rw [hw.2.2.1]; exact hacc) g ss hg hl)

/-- From Berlin, SLOAD of the slot `key`, followed by a triple from the frame after it. -/
theorem sload_thenG (hfork : .berlin ≤ fork) {pc : Nat} {key : U256} {rest : List U256}
    {gas : Nat} {S : TransactionState} {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x54) (hgas : 2100 ≤ gas)
    (next : ∀ g ss, gas ≤ g + 2100 → ss.logs = substate.logs →
      HoareG fork (At code message (pc + 1) (storageOf S message.currentTarget key :: rest) memory
        g (S.recordStorageRead message.currentTarget (U256.toBeBytes key)) ss returnData) Q) :
    HoareG fork (At code message pc (key :: rest) memory gas S substate returnData) Q := by
  have hp := sloadPrice_le (AccessKind.of (U256.toBeBytes key)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  exact Triple.seq (sloadG hfork hlt hbyte rfl (Nat.le_trans hp hgas))
    (next _ _ (by omega) rfl)

end PqRegistrationsFv
