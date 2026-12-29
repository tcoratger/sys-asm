module

public import DepositFv.Checks
public import DepositFv.Leaves
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# How the code reads and writes its own storage

- A read of a slot changes no storage, and a write changes one slot.
- A write is stuck in a static frame, and at an address with no account.
- The count of a payment checks the inhibitor and the capacity, up to its write.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage sloadPrice_le)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc start gas : Nat}
  {role : Role} {stack : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray} {key new : U256}

/-! ## One read and one write -/

/-- SLOAD pushes the word of a slot, for at most 2,100 gas, and changes nothing that is read. -/
theorem sload_run (hfork : .berlin ≤ fork) (hlt : pc < code.size) (hbyte : code[pc] = 0x54)
    (hgas : 2100 ≤ gas) :
    HoareG fork (Known code message pc (key :: stack) size facts gas state substate returnData)
      (fun z => ∃ g after afterLogs, gas ≤ g + 2100 ∧ TransactionState.ReadsAs after state ∧
        afterLogs.logs = substate.logs ∧
        Known code message (pc + 1) (storageOf state message.currentTarget key :: stack) size facts
          g after afterLogs returnData z) := by
  have price := sloadPrice_le (AccessKind.of (U256.toBeBytes key)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.consequence (Known.of_atG fun _ => sloadG hfork hlt hbyte rfl (by omega))
    (fun _ h => h) fun z hz => ⟨_, _, _, ?_, (TransactionState.ReadsAs.refl state).recordStorageRead
      _ _, ?_, hz⟩
  · omega
  · rfl

/-- SSTORE writes one slot, for at most 22,100 gas before Glamsterdam and 110,500 from it.

The frame may write, and its account exists. -/
theorem sstore_run (hfork : .berlin ≤ fork) (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (notStatic : message.isStatic = false)
    (account : (state.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 25000 * storageGasScale fork ≤ gas) :
    HoareG fork (Known code message pc (key :: new :: stack) size facts gas state substate
        returnData)
      (fun z => ∃ g after afterLogs, gas ≤ g + 22100 * storageGasScale fork ∧
        WritesStorage message.currentTarget
          (setSlot (storageOf state message.currentTarget) key new) state after ∧
        afterLogs.logs = substate.logs ∧
        Known code message (pc + 1) stack size facts g after afterLogs returnData z) := by
  have scale := one_le_storageGasScale fork
  have cost := sstoreTotalCost_le hfork
    (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
    (state.getStorage message.currentTarget (U256.toBeBytes key)) new
    (AccessKind.of (U256.toBeBytes key) (substate.accessedStorageKeys.getD message.currentTarget ∅))
  rintro evm ⟨hat, sized, whole, holds⟩
  obtain ⟨after, written, others, -, accounts, codes, -, run⟩ := sstore_of_accountG (code := code)
    (pc := pc) (gas := gas) (rest := stack) (key := key) (new := new) (memory := evm.memory)
    (substate := substate) (returnData := returnData) hfork hlt hbyte notStatic rfl
    (by simp only [GasCosts.CALL_STIPEND]; omega) (by omega) account
  obtain ⟨z, reached, hat'⟩ := run evm hat
  have memory : z.memory = evm.memory := hat'.2.2.2.2.2.1
  refine ⟨z, reached, _, after, _, ?paid, ⟨fun slot => ?_, fun other slot ne =>
    others other slot (.inl ne), accounts, codes⟩, ?logs, (memory ▸ hat'),
    by rw [memory]; exact sized, whole, by rw [memory]; exact holds⟩
  case paid => omega
  case logs => rfl
  unfold storageOf setSlot
  split
  · subst slot
    exact written
  · rename_i ne
    exact others _ _ (.inr fun same => ne (U256.toBeBytes_inj same))

/-- SSTORE in a static frame, or at an address with no account, is stuck. -/
theorem sstore_known_stuck (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (bad : message.isStatic = true ∨ state.getAccountOptional message.currentTarget = none) :
    HoareG fork (Known code message pc (key :: new :: stack) size facts gas state substate
      returnData) Stuck :=
  fun evm known => sstore_stuck hlt hbyte bad evm known.1

/-! ## The count of a payment -/

/-- The word of the check of the capacity is zero exactly when the count is below it. -/
theorem capacityError_eq_zero {count : U256} :
    isZero (greaterThan 64#256 count) = 0 ↔ count.toNat < CAPACITY := by
  unfold isZero greaterThan CAPACITY
  split <;> simp_all

/-- The checks of the inhibitor and of the count of a role, up to the write of the new count. -/
theorem count_run (counts : CountAt code start role) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hgas : 4500 ≤ gas) :
    HoareG fork (Known code message start [] size facts gas state substate returnData)
      (Checked (storageOf state message.currentTarget INHIBITED_SLOT = 0 ∧
          (storageOf state message.currentTarget role.countSlot).toNat < CAPACITY)
        (fun z => ∃ g after afterLogs, gas ≤ g + 4500 ∧
          TransactionState.ReadsAs after state ∧ afterLogs.logs = substate.logs ∧
          Known code message (start + 23)
            [role.countSlot, storageOf state message.currentTarget role.countSlot + 1] size facts
            g after afterLogs returnData z)) := by
  have h := counts.block
  have h1 := counts.readSlot
  have h2 := counts.writeSlot
  block_stepG h COUNT
  refine Triple.seq (sload_run (Nat.le_trans (by decide) hfork)
    (by block_code h COUNT) (by block_code h COUNT) (by omega)) ?_
  refine Triple.exists_pre fun g1 => Triple.exists_pre fun state1 => Triple.exists_pre fun logs1 =>
    Triple.pure_pre fun left1 => Triple.pure_pre fun reads1 => Triple.pure_pre fun sameLogs1 => ?_
  rw [show start + 1 + 1 = start + 2 from rfl]
  block_stepG h COUNT
  refine Checked.seq (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · block_code h COUNT
  · block_code h COUNT
  rw [show start + 5 + 1 = start + 6 from rfl]
  block_stepG h COUNT [h1]
  refine Triple.seq (sload_run (Nat.le_trans (by decide) hfork)
    (by block_code h COUNT) (by block_code h COUNT) (by omega)) ?_
  refine Triple.exists_pre fun g2 => Triple.exists_pre fun state2 => Triple.exists_pre fun logs2 =>
    Triple.pure_pre fun left2 => Triple.pure_pre fun reads2 => Triple.pure_pre fun sameLogs2 => ?_
  rw [show start + 8 + 1 = start + 9 from rfl]
  iterate 5 block_stepG h COUNT
  rw [storageOf_of_readsAs reads1]
  refine Triple.consequence (Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega))
    (R := fun z => ∃ g after afterLogs, gas ≤ g + 4500 ∧
      TransactionState.ReadsAs after state ∧ afterLogs.logs = substate.logs ∧
      Known code message (start + 23)
        [role.countSlot, storageOf state message.currentTarget role.countSlot + 1] size facts
        g after afterLogs returnData z) fun _ => ?_) (fun _ h => h) fun _ hz => ?_
  · block_code h COUNT
  · block_code h COUNT
  · rw [show start + 17 + 1 = start + 18 from rfl]
    iterate 3 block_stepG h COUNT [h2]
    rw [show add 1#256 (storageOf state message.currentTarget role.countSlot) = _ from
      BitVec.add_comm _ _]
    refine Triple.of_imp fun z hz => ⟨_, _, _, ?_, reads2.trans reads1,
      sameLogs2.trans sameLogs1, hz⟩
    omega
  · rwa [capacityError_eq_zero] at hz

end DepositFv
