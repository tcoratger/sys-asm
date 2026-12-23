module

public import PqRegistrationsFv.Spec

/-!
# The system call keeps the queue bounded

The head of a queue is never past its tail after a system call, if it was not before.

The same holds after a request is added, while the slots of the request do not wrap at `2^256`.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (U256 Address)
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

/-- A slot that no word of a request goes to keeps its value. -/
theorem foldl_setSlot_apply {l : List (U256 × Nat)} {f : Nat → U256} {read : U256 → U256}
    {slot : U256}
    -- No word goes to the slot.
    (h : ∀ p ∈ l, f p.2 ≠ slot) :
    l.foldl (fun r p => setSlot r (f p.2) p.1) read slot = read slot := by
  induction l generalizing read with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact ite_eq_right_iff.mpr fun e => absurd e.symm (h _ List.mem_cons_self)

/-- Adding a request keeps the head of the queue at or before its tail.

The tail must not wrap, and no word of the request may go to the slot of the head. -/
theorem queueBounded_insert {words : List U256} {read : U256 → U256}
    -- Before the request, the head is not past the tail.
    (h : QueueBounded read)
    -- The tail grows by one without wrapping at `2^256`.
    (htail : (read 3).toNat + 1 < 2 ^ 256)
    -- No word of the request goes to slot 2, which holds the head.
    (hslot : ∀ j < words.length,
      4 + read 3 * BitVec.ofNat 256 words.length + BitVec.ofNat 256 j ≠ 2) :
    QueueBounded (insert words read) := by
  unfold QueueBounded at h ⊢
  unfold insert
  simp only [setSlot, show (2 : U256) ≠ 3 by decide, ↓reduceIte]
  rw [foldl_setSlot_apply (f := fun j => 4 + read 3 * BitVec.ofNat 256 words.length +
    BitVec.ofNat 256 j) fun p hp => hslot p.2 (List.snd_lt_of_mem_zipIdx hp)]
  rw [BitVec.toNat_add, show BitVec.toNat (1 : U256) = 1 from rfl, Nat.mod_eq_of_lt htail]
  omega

/-- Adding a request whose slots and new tail fit below `2^256` keeps the head before the tail. -/
theorem queueBounded_insert_of_fit {words : List U256} {read : U256 → U256}
    -- Before the request, the head is not past the tail.
    (h : QueueBounded read)
    -- The request has at least one word.
    (hne : words ≠ [])
    -- The slots up to the end of the request, after the tail, are below `2^256`.
    (hfit : 4 + ((read 3).toNat + 1) * words.length ≤ 2 ^ 256) :
    QueueBounded (insert words read) := by
  have hlen : 0 < words.length := List.length_pos_iff.mpr hne
  have hlen' : words.length < 2 ^ 256 := by
    have : words.length ≤ ((read 3).toNat + 1) * words.length :=
      Nat.le_mul_of_pos_left words.length (Nat.succ_pos _)
    omega
  refine queueBounded_insert h ?_ fun j hj e => ?_
  · have := Nat.le_mul_of_pos_right ((read 3).toNat + 1) hlen
    omega
  · -- The slot is `4 + tail * n + j` with no wrap, so at least 4.
    have hmul : (read 3).toNat * words.length + j < ((read 3).toNat + 1) * words.length := by
      rw [Nat.succ_mul]
      omega
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen', Nat.mod_eq_of_lt (by omega : j < 2 ^ 256),
      show BitVec.toNat (4 : U256) = 4 from rfl, show BitVec.toNat (2 : U256) = 2 from rfl,
      Nat.mod_eq_of_lt (by omega : (read 3).toNat * words.length < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : 4 + (read 3).toNat * words.length < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : 4 + (read 3).toNat * words.length + j < 2 ^ 256)] at this
    omega

/-- A validator request that the contract adds keeps the head of the queue before its tail. -/
theorem queueBounded_addValidator {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, and gives the storage after it.
    (hadd : addValidator verdict chainId caller value input read = some (store, data))
    -- Before the call, the head is not past the tail.
    (h : QueueBounded read)
    -- The five slots of the request, after the tail, are below `2^256`.
    (hfit : 4 + ((read 3).toNat + 1) * 5 ≤ 2 ^ 256) :
    -- After the call, the head is still not past the tail.
    QueueBounded store := by
  unfold addValidator at hadd
  simp only at hadd
  repeat' split at hadd
  all_goals first
    | cases hadd
      exact queueBounded_insert_of_fit h (by simp [validatorWords]) (by simpa [validatorWords])
    | exact absurd hadd (by simp)

/-- A builder request that the contract adds keeps the head of the queue before its tail. -/
theorem queueBounded_addBuilder {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, and gives the storage after it.
    (hadd : addBuilder verdict chainId caller value input read = some (store, data))
    -- Before the call, the head is not past the tail.
    (h : QueueBounded read)
    -- The four slots of the request, after the tail, are below `2^256`.
    (hfit : 4 + ((read 3).toNat + 1) * 4 ≤ 2 ^ 256) :
    -- After the call, the head is still not past the tail.
    QueueBounded store := by
  unfold addBuilder at hadd
  simp only at hadd
  split at hadd
  · cases hadd
    exact queueBounded_insert_of_fit h (by simp [builderWords]) (by simpa [builderWords])
  · exact absurd hadd (by simp)

end PqRegistrationsFv
