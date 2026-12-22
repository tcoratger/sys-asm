module

public import PqRegistrationsFv.Spec

/-!
# The system call keeps the queue bounded

The head of a queue is never past its tail after a system call, if it was not before.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (U256)
open EthLib.Execution.Blocks.RequestQueue (setSlot numDequeued)

/-- A system call keeps the head of the queue at or before its tail. -/
theorem queueBounded_afterSystemCall {max : Nat} {input : ByteArray} {read : U256 → U256}
    -- Before the call, the head is not past the tail.
    (h : QueueBounded read) :
    QueueBounded (afterSystemCall max input read) := by
  unfold QueueBounded at h ⊢
  -- The count taken fits between the head and the tail.
  have hn : numDequeued max read ≤ (read 3).toNat - (read 2).toNat := Nat.min_le_left _ _
  have h3 := (read 3).isLt
  unfold afterSystemCall afterDequeue
  by_cases hi : input.size = 0
  · by_cases he : (read 2).toNat + numDequeued max read = (read 3).toNat
    · have he' : (read 2#256).toNat + numDequeued max read = (read 3#256).toNat := he
      simp [hi, he', setSlot]
    · simp only [hi, he, setSlot, ↓reduceIte]
      simp only [show (2 : U256) ≠ 0 by decide, show (3 : U256) ≠ 0 by decide,
        show (3 : U256) ≠ 2 by decide, ↓reduceIte, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · simp [hi, setSlot]
    exact h

end PqRegistrationsFv
