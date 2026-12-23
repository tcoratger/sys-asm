module

public import PqRegistrationsFv.Spec

/-!
# The queue of the EIP is first in, first out

- A test of the design of EIP-8483 itself, on the functions that transcribe it.
- An accepted request goes last in the queue, and every earlier request stays intact.
- The system call of a block takes requests from the head, in order, and the rest stay.
- When it takes the whole queue, the head and the tail go back to 0.
- Over any run from an empty storage, the blocks take each accepted request once, in order.
- Each block takes as many requests as the EIP says: the queue, up to 1,024.
- Each record has a fixed size, so the bytes that a block returns give back its list of records.
- The record that a block returns is the data that the request logged,
  with the validator sweep threshold little-endian.
- The headline results read only what the blocks return, the logs and the queue left:
  over a run, the returned records, then those still queued, are the logged data, in order.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (U256 Address)
open EthLib.Execution.Blocks.RequestQueue (setSlot taken numDequeued)

/-! ## The queue as a list of requests -/

/-- The slot of the word `j` of the request at the index `i`, when each request has `width` words.

It is `4 + i * width + j`, as a word. -/
def requestSlot (width i j : Nat) : U256 :=
  4 + BitVec.ofNat 256 i * BitVec.ofNat 256 width + BitVec.ofNat 256 j

/-- The words of the request at the index `i` of the storage, in order. -/
def requestAt (width : Nat) (read : U256 → U256) (i : Nat) : List U256 :=
  (List.range width).map fun j => read (requestSlot width i j)

/-- The requests in the queue, from the head (slot 2) to just before the tail (slot 3). -/
def queueOf (width : Nat) (read : U256 → U256) : List (List U256) :=
  (List.range ((read 3).toNat - (read 2).toNat)).map fun k =>
    requestAt width read ((read 2).toNat + k)

/-- The slots of the requests up to the tail are below `2^256`, so no slot wraps around. -/
def QueueFits (width : Nat) (read : U256 → U256) : Prop :=
  4 + (read 3).toNat * width ≤ 2 ^ 256

/-- The bytes of a list of byte arrays, one after the other. -/
def concatBytes (parts : List ByteArray) : ByteArray :=
  parts.foldl (· ++ ·) .empty

/-- The requests that a system call takes, read as the EIP reads them.

With no input, they are the requests from the head, in order, as many as it dequeues.

With an input, it takes none. -/
def takenRequests (width max : Nat) (input : ByteArray) (read : U256 → U256) :
    List (List U256) :=
  if input.size = 0 then
    (List.range (numDequeued max read)).map fun k => requestAt width read ((read 2).toNat + k)
  else []

/-! ## Arithmetic of the slots -/

/-- A slot below `2^256` reads as its number. -/
theorem toNat_requestSlot {width i j : Nat} (h : 4 + i * width + j < 2 ^ 256) :
    (requestSlot width i j).toNat = 4 + i * width + j := by
  unfold requestSlot
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, show BitVec.toNat (4 : U256) = 4 from rfl,
    Nat.mod_eq_of_lt (show i * width < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show 4 + i * width < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 256 by omega), Nat.mod_eq_of_lt h]

/-- Two slots below `2^256` are equal only when their numbers are. -/
theorem requestSlot_ne {width i j i' j' : Nat} (h : 4 + i * width + j < 2 ^ 256)
    (h' : 4 + i' * width + j' < 2 ^ 256) (hne : i * width + j ≠ i' * width + j') :
    requestSlot width i j ≠ requestSlot width i' j' := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_requestSlot h, toNat_requestSlot h'] at this
  omega

/-- A slot below `2^256` is none of the slots 0 to 3. -/
theorem requestSlot_ne_small {width i j : Nat} (h : 4 + i * width + j < 2 ^ 256) {k : U256}
    (hk : k.toNat < 4) : requestSlot width i j ≠ k := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_requestSlot h] at this
  omega

/-! ## Writes of a list of words -/

/-- A write keeps every other slot. -/
theorem setSlot_ne {read : U256 → U256} {key value s : U256} (h : s ≠ key) :
    setSlot read key value s = read s := by
  unfold setSlot
  exact ite_eq_right_iff.mpr fun e => absurd e h

/-- A write sets its slot. -/
theorem setSlot_eq {read : U256 → U256} {key value : U256} :
    setSlot read key value key = value := by
  simp [setSlot]

/-- Writes of words at consecutive slots leave a slot that none of them names. -/
theorem foldl_setSlot_of_ne (start : U256) (s : U256) :
    ∀ (words : List U256) (k : Nat) (read : U256 → U256),
      (∀ j < words.length, s ≠ start + BitVec.ofNat 256 (k + j)) →
      (words.zipIdx k).foldl (fun r (word, j) => setSlot r (start + BitVec.ofNat 256 j) word)
        read s = read s
  | [], _, _, _ => rfl
  | word :: words, k, read, h => by
    rw [List.zipIdx_cons, List.foldl_cons,
      foldl_setSlot_of_ne start s words (k + 1) _ fun j hj => by
        rw [show k + 1 + j = k + (j + 1) by omega]
        exact h (j + 1) (by simp; omega)]
    exact setSlot_ne (by simpa using h 0 (by simp))

/-- Writes of words at consecutive slots put each word in its own slot. -/
theorem foldl_setSlot_at (start : U256) :
    ∀ (words : List U256) (k : Nat) (read : U256 → U256) (j : Nat) (hj : j < words.length),
      k + words.length ≤ 2 ^ 256 →
      (words.zipIdx k).foldl (fun r (word, j) => setSlot r (start + BitVec.ofNat 256 j) word)
        read (start + BitVec.ofNat 256 (k + j)) = words[j]
  | [], _, _, _, hj, _ => absurd hj (by simp)
  | word :: words, k, read, j, hj, hfit => by
    rw [List.zipIdx_cons, List.foldl_cons]
    cases j with
    | zero =>
      rw [foldl_setSlot_of_ne start _ words (k + 1) _ fun j' hj' e => ?_]
      · simp [setSlot]
      · have := congrArg BitVec.toNat (by simpa using congrArg (fun x => x - start) e :
          BitVec.ofNat 256 k = BitVec.ofNat 256 (k + 1 + j'))
        simp only [List.length_cons] at hfit
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact foldl_setSlot_at start words (k + 1) _ j (by simpa using hj)
        (by simp only [List.length_cons] at hfit; omega)

/-! ## An insertion -/

section Insert

variable {width : Nat} {words : List U256} {read : U256 → U256}

/-- The first slot of an insertion is the slot of the word 0 of the request at the tail. -/
theorem insert_start (j : Nat) (hlen : words.length = width) :
    4 + read 3 * BitVec.ofNat 256 words.length + BitVec.ofNat 256 (0 + j) =
      requestSlot width (read 3).toNat j := by
  rw [requestSlot, hlen, Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An insertion puts its words in the slots of the request at the tail. -/
theorem insert_tail (hlen : words.length = width) (hw : 0 < width)
    (hfit : 4 + ((read 3).toNat + 1) * width ≤ 2 ^ 256) {j : Nat} (hj : j < width) :
    insert words read (requestSlot width (read 3).toNat j) = words[j]'(by omega) := by
  have hslot : 4 + (read 3).toNat * width + j < 2 ^ 256 := by
    rw [Nat.add_mul] at hfit
    omega
  unfold insert
  simp only
  rw [setSlot_ne (requestSlot_ne_small hslot (by decide)), ← insert_start j hlen]
  exact foldl_setSlot_at _ words 0 read j (by omega) (by
    have : (read 3).toNat * width + width ≤ 2 ^ 256 := by rw [Nat.add_mul] at hfit; omega
    rcases Nat.eq_zero_or_pos (read 3).toNat with h0 | h0
    · rw [h0] at this
      omega
    · have : width ≤ (read 3).toNat * width := Nat.le_mul_of_pos_left _ h0
      omega)

/-- An insertion keeps a slot that is neither the tail slot nor a slot of the new request. -/
theorem insert_keep (hlen : words.length = width) {s : U256} (h3 : s ≠ 3)
    (hs : ∀ j < width, s ≠ requestSlot width (read 3).toNat j) :
    insert words read s = read s := by
  unfold insert
  simp only
  rw [setSlot_ne h3]
  exact foldl_setSlot_of_ne _ s words 0 read fun j hj => by
    rw [insert_start j hlen]
    exact hs j (by omega)

/-- An earlier request of the queue stays as it was. -/
theorem insert_earlier (hlen : words.length = width)
    (hfit : 4 + ((read 3).toNat + 1) * width ≤ 2 ^ 256) {i j : Nat} (hi : i < (read 3).toNat)
    (hj : j < width) :
    insert words read (requestSlot width i j) = read (requestSlot width i j) := by
  have hiw : i * width + j < (read 3).toNat * width := by
    have : (i + 1) * width ≤ (read 3).toNat * width := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this
    omega
  have h3w : (read 3).toNat * width + width ≤ 2 ^ 256 - 4 := by rw [Nat.add_mul] at hfit; omega
  refine insert_keep hlen (requestSlot_ne_small (by omega) (by decide)) fun j' hj' =>
    requestSlot_ne (by omega) (by omega) (by omega)

/-- An insertion moves the tail one further, and keeps the head. -/
theorem insert_counters (hlen : words.length = width) (hw : 0 < width)
    (hfit : 4 + ((read 3).toNat + 1) * width ≤ 2 ^ 256) :
    (insert words read 3).toNat = (read 3).toNat + 1 ∧ insert words read 2 = read 2 := by
  have hlt : (read 3).toNat + 1 < 2 ^ 256 := by
    have : (read 3).toNat + 1 ≤ ((read 3).toNat + 1) * width := Nat.le_mul_of_pos_right _ hw
    omega
  constructor
  · unfold insert
    simp only [setSlot, ↓reduceIte, BitVec.toNat_add]
    rw [show BitVec.toNat (1 : U256) = 1 from rfl, Nat.mod_eq_of_lt hlt]
  · have h3w : (read 3).toNat * width + width ≤ 2 ^ 256 - 4 := by rw [Nat.add_mul] at hfit; omega
    exact insert_keep hlen (by decide) fun j hj e =>
      requestSlot_ne_small (width := width) (i := (read 3).toNat) (j := j) (by omega)
        (k := 2) (by decide) e.symm

/-- **An insertion adds its request last, and keeps every request before it.** -/
theorem queueOf_insert (hlen : words.length = width) (hw : 0 < width)
    (hbounded : QueueBounded read) (hfit : 4 + ((read 3).toNat + 1) * width ≤ 2 ^ 256) :
    queueOf width (insert words read) = queueOf width read ++ [words] := by
  obtain ⟨h3, h2⟩ := insert_counters hlen hw hfit
  unfold queueOf
  rw [h3, h2, show (read 3).toNat + 1 - (read 2).toNat = (read 3).toNat - (read 2).toNat + 1 by
    unfold QueueBounded at hbounded; omega, List.range_succ, List.map_append]
  unfold QueueBounded at hbounded
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    unfold requestAt
    exact List.map_congr_left fun j hj =>
      insert_earlier hlen hfit (by omega) (List.mem_range.mp hj)
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [show (read 2).toNat + ((read 3).toNat - (read 2).toNat) = (read 3).toNat by omega]
    unfold requestAt
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact insert_tail hlen hw hfit (by simpa using h1)

end Insert

/-! ## The system call -/

section SystemCall

variable {width max : Nat} {read : U256 → U256}

/-- The system call with no input keeps the words of every request up to the tail. -/
theorem afterSystemCall_request (hfits : QueueFits width read) {i j : Nat}
    (hi : i < (read 3).toNat) (hj : j < width) :
    afterSystemCall max .empty read (requestSlot width i j) = read (requestSlot width i j) := by
  have hslot : 4 + i * width + j < 2 ^ 256 := by
    have : (i + 1) * width ≤ (read 3).toNat * width := Nat.mul_le_mul_right _ hi
    unfold QueueFits at hfits
    rw [Nat.add_mul] at this
    omega
  have h0 := requestSlot_ne_small hslot (k := 0) (by decide)
  have h2 := requestSlot_ne_small hslot (k := 2) (by decide)
  have h3 := requestSlot_ne_small hslot (k := 3) (by decide)
  unfold afterSystemCall afterDequeue
  simp only [ByteArray.size_empty, ↓reduceIte]
  rw [setSlot_ne h0]
  split
  · rw [setSlot_ne h3, setSlot_ne h2]
  · rw [setSlot_ne h2]

/-- The system call with no input keeps every request up to the tail. -/
theorem requestAt_afterSystemCall (hfits : QueueFits width read) {i : Nat}
    (hi : i < (read 3).toNat) :
    requestAt width (afterSystemCall max .empty read) i = requestAt width read i :=
  List.map_congr_left fun _ hj => afterSystemCall_request hfits hi (List.mem_range.mp hj)

/-- **The system call with no input removes the requests it takes from the head.**

The rest of the queue stays, in order. -/
theorem queueOf_afterSystemCall (hbounded : QueueBounded read) (hfits : QueueFits width read) :
    queueOf width (afterSystemCall max .empty read) = (queueOf width read).drop max := by
  unfold QueueBounded at hbounded
  have hn : numDequeued max read = min ((read 3).toNat - (read 2).toNat) max := rfl
  have hlt : (read 3).toNat < 2 ^ 256 := (read 3).isLt
  by_cases hnext : (read 2).toNat + numDequeued max read = (read 3).toNat
  · -- The block takes the whole queue, so both counters go back to 0.
    have h3 : afterSystemCall max .empty read 3 = 0 := by
      unfold afterSystemCall afterDequeue
      simp only [ByteArray.size_empty, ↓reduceIte, hnext]
      rw [setSlot_ne (by decide), setSlot_eq]
    have h2 : afterSystemCall max .empty read 2 = 0 := by
      unfold afterSystemCall afterDequeue
      simp only [ByteArray.size_empty, ↓reduceIte, hnext]
      rw [setSlot_ne (by decide), setSlot_ne (by decide), setSlot_eq]
    unfold queueOf
    rw [h3, h2]
    simp only [Nat.sub_self, List.range_zero, List.map_nil]
    exact (List.drop_eq_nil_of_le (by rw [List.length_map, List.length_range]; omega)).symm
  · -- The block takes `max` requests, and the head moves past them.
    have h3 : afterSystemCall max .empty read 3 = read 3 := by
      unfold afterSystemCall afterDequeue
      simp only [ByteArray.size_empty, ↓reduceIte, hnext]
      rw [setSlot_ne (by decide), setSlot_ne (by decide)]
    have h2 : (afterSystemCall max .empty read 2).toNat = (read 2).toNat + max := by
      unfold afterSystemCall afterDequeue
      simp only [ByteArray.size_empty, ↓reduceIte, hnext]
      rw [setSlot_ne (by decide), setSlot_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    unfold queueOf
    rw [h3, h2]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    simp only [List.length_map, List.length_range] at hk1
    rw [requestAt_afterSystemCall hfits (by omega), Nat.add_assoc]

/-- An index past the head is the head word plus that many. -/
theorem head_add (k : Nat) :
    read 2 + BitVec.ofNat 256 k = BitVec.ofNat 256 ((read 2).toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod]

/-- **The system call with no input returns the records of the requests it takes, in order.**

They are the first `max` requests of the queue, or all of them when the queue holds fewer.

Each record depends only on the words of its request. -/
theorem systemCallOutput_eq {record : (U256 → U256) → U256 → ByteArray}
    {recordOf : List U256 → ByteArray}
    (hrecord : ∀ i, record read (BitVec.ofNat 256 i) = recordOf (requestAt width read i)) :
    systemCallOutput max record .empty read =
      concatBytes (((queueOf width read).take max).map recordOf) := by
  unfold systemCallOutput taken concatBytes queueOf
  simp only [ByteArray.size_empty, ↓reduceIte]
  rw [← List.map_take, List.take_range, List.map_map, List.foldl_map]
  have hn : numDequeued max read = min max ((read 3).toNat - (read 2).toNat) := Nat.min_comm _ _
  rw [hn]
  congr 1
  funext acc k
  rw [head_add, hrecord]
  rfl

/-- The system call with no input takes the first `max` requests of the queue, or all of them. -/
theorem takenRequests_empty :
    takenRequests width max .empty read = (queueOf width read).take max := by
  unfold takenRequests queueOf
  simp only [ByteArray.size_empty, ↓reduceIte]
  rw [← List.map_take, List.take_range]
  have hn : numDequeued max read = min max ((read 3).toNat - (read 2).toNat) := Nat.min_comm _ _
  rw [hn]

/-- **When the system call takes the whole queue, the head and the tail go back to 0.** -/
theorem afterSystemCall_reset
    -- The head is not past the tail.
    (hbounded : QueueBounded read)
    -- The block takes every request of the queue.
    (hall : numDequeued max read = (read 3).toNat - (read 2).toNat) :
    -- The head and the tail are 0 after it.
    afterSystemCall max .empty read 2 = 0 ∧ afterSystemCall max .empty read 3 = 0 := by
  unfold QueueBounded at hbounded
  have hnext : (read 2).toNat + numDequeued max read = (read 3).toNat := by omega
  unfold afterSystemCall afterDequeue
  simp only [ByteArray.size_empty, ↓reduceIte, hnext]
  exact ⟨by rw [setSlot_ne (by decide), setSlot_ne (by decide), setSlot_eq],
    by rw [setSlot_ne (by decide), setSlot_eq]⟩

/-- The system call with no input clears the inhibitor. -/
theorem afterSystemCall_clears : afterSystemCall max .empty read 0 = 0 := by
  unfold afterSystemCall
  simp only [ByteArray.size_empty, ↓reduceIte]
  exact setSlot_eq

/-- **The system call with an input sets the inhibitor and returns nothing.**

It changes no other slot. -/
theorem afterSystemCall_inhibits {record : (U256 → U256) → U256 → ByteArray} {input : ByteArray}
    -- The system call has an input.
    (hinput : input.size ≠ 0) :
    -- The inhibitor slot holds the inhibitor after it.
    afterSystemCall max input read 0 = INHIBITOR ∧
      -- Every other slot keeps its word, so the queue stays.
      (∀ s, s ≠ 0 → afterSystemCall max input read s = read s) ∧
      -- It returns nothing.
      systemCallOutput max record input read = .empty := by
  unfold afterSystemCall systemCallOutput
  simp only [hinput, ↓reduceIte]
  exact ⟨setSlot_eq, fun _ hs => setSlot_ne hs, by simp⟩

/-- The system call keeps the head at or before the tail, and never moves the tail further. -/
theorem afterSystemCall_bounded {input : ByteArray} (hbounded : QueueBounded read) :
    QueueBounded (afterSystemCall max input read) ∧
      (afterSystemCall max input read 3).toNat ≤ (read 3).toNat := by
  unfold QueueBounded at *
  have hlt : (read 3).toNat < 2 ^ 256 := (read 3).isLt
  unfold afterSystemCall afterDequeue
  by_cases hsize : input.size = 0
  · simp only [hsize, ↓reduceIte]
    by_cases hnext : (read 2).toNat + numDequeued max read = (read 3).toNat
    · simp only [hnext, ↓reduceIte]
      rw [setSlot_ne (by decide), setSlot_ne (by decide), setSlot_eq, setSlot_ne (by decide),
        setSlot_eq]
      simp
    · simp only [hnext, ↓reduceIte]
      generalize hX : BitVec.ofNat 256 ((read 2).toNat + numDequeued max read) = X
      have e2 : setSlot (setSlot read 2 X) 0 0 2 = X := by
        rw [setSlot_ne (by decide), setSlot_eq]
      have e3 : setSlot (setSlot read 2 X) 0 0 3 = read 3 := by
        rw [setSlot_ne (by decide), setSlot_ne (by decide)]
      have hn : numDequeued max read ≤ (read 3).toNat - (read 2).toNat := Nat.min_le_left _ _
      rw [e2, e3, ← hX, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [hsize, ↓reduceIte]
    rw [setSlot_ne (by decide), setSlot_ne (by decide)]
    omega

end SystemCall

/-! ## Bytes one after the other -/

/-- Folding appends from a start gives the start, then the fold from no bytes. -/
theorem foldl_append_start :
    ∀ (parts : List ByteArray) (start : ByteArray),
      parts.foldl (· ++ ·) start = start ++ parts.foldl (· ++ ·) .empty
  | [], _ => ByteArray.append_empty.symm
  | part :: parts, start => by
    rw [List.foldl_cons, List.foldl_cons, foldl_append_start parts (start ++ part),
      foldl_append_start parts (.empty ++ part), ByteArray.empty_append, ByteArray.append_assoc]

/-- The bytes of two lists are those of the first, then those of the second. -/
theorem concatBytes_append (a b : List ByteArray) :
    concatBytes (a ++ b) = concatBytes a ++ concatBytes b := by
  unfold concatBytes
  rw [List.foldl_append, foldl_append_start]

/-- The bytes of one byte array are its bytes. -/
theorem concatBytes_singleton (b : ByteArray) : concatBytes [b] = b := by
  simp [concatBytes, ByteArray.empty_append]

/-- The bytes cut into pieces of `size` bytes, from the start.

A last piece may be shorter. -/
def chunks (size : Nat) (bytes : ByteArray) : List ByteArray :=
  if 0 < size ∧ 0 < bytes.size then
    bytes.extract 0 size :: chunks size (bytes.extract size bytes.size)
  else []
termination_by bytes.size
decreasing_by simp only [ByteArray.size_extract]; omega

/-- **Pieces of one size, put one after the other, are cut back into the same pieces.** -/
theorem chunks_concatBytes {size : Nat} (hsize : 0 < size) :
    ∀ parts : List ByteArray, (∀ part ∈ parts, part.size = size) →
      chunks size (concatBytes parts) = parts
  | [], _ => by
    rw [chunks]
    simp [concatBytes]
  | part :: parts, hparts => by
    have hp := hparts part List.mem_cons_self
    have hrest := chunks_concatBytes hsize parts fun q hq => hparts q (List.mem_cons_of_mem _ hq)
    have hcons : concatBytes (part :: parts) = part ++ concatBytes parts := by
      rw [show part :: parts = [part] ++ parts from rfl, concatBytes_append, concatBytes_singleton]
    have hpos : 0 < (part ++ concatBytes parts).size := by
      rw [ByteArray.size_append]
      omega
    rw [hcons, chunks]
    simp only [hsize, hpos, and_self, ↓reduceIte]
    rw [ByteArray.extract_append_eq_left hp.symm,
      ByteArray.extract_append_eq_right hp.symm (by rw [ByteArray.size_append]), hrest]

/-! ## Runs of calls and blocks -/

/-- A call to a registration contract from an address other than the system address. -/
structure Call where
  /-- What the verifier answers to its calldata. -/
  verdict : ByteArray → Bool
  /-- The chain ID, as a word. -/
  chainId : U256
  /-- The address that calls. -/
  caller : Address
  /-- The value of the call. -/
  value : U256
  /-- The input of the call. -/
  input : ByteArray

/-- An event that may change a queue: a call, or the system call of a block with its input. -/
inductive Event where
  /-- A call that adds a request, or reverts. -/
  | add (call : Call)
  /-- The system call of a block, with its input. -/
  | block (input : ByteArray)

/-- What a run has done so far. -/
structure History where
  /-- The storage of the contract. -/
  storage : U256 → U256
  /-- What each system call returned, in order. -/
  outputs : List ByteArray
  /-- For each system call, in order, the words of the requests it took.

  They are those at the indices from the head to the head plus the number it dequeues,
  in the storage before the call, which its output serializes. -/
  taken : List (List (List U256))
  /-- For each system call, in order, its input and the number of requests queued before it. -/
  blocks : List (ByteArray × Nat)
  /-- The words of each request that a call added, in order. -/
  accepted : List (List U256)
  /-- The data of the log of each call that added a request, in order. -/
  logs : List ByteArray

/-- A registration contract, as its queue sees it. -/
structure Contract where
  /-- The number of words of a request. -/
  width : Nat
  /-- What a call adds: the storage after it and the data of its log, or nothing. -/
  add : Call → (U256 → U256) → Option ((U256 → U256) × ByteArray)
  /-- The words of the request that a call adds. -/
  words : Call → List U256
  /-- The record of the request at an index of the storage. -/
  record : (U256 → U256) → U256 → ByteArray

/-- One event of a run, under the functions of the EIP. -/
def Contract.step (c : Contract) (h : History) : Event → History
  | .add call =>
    match c.add call h.storage with
    | some (store, data) =>
      { h with
        storage := store
        accepted := h.accepted ++ [c.words call]
        logs := h.logs ++ [data] }
    | none => h
  | .block input =>
    { h with
      storage := afterSystemCall MAX_REQUESTS_PER_BLOCK input h.storage
      outputs := h.outputs ++ [systemCallOutput MAX_REQUESTS_PER_BLOCK c.record input h.storage]
      taken := h.taken ++ [takenRequests c.width MAX_REQUESTS_PER_BLOCK input h.storage]
      blocks := h.blocks ++ [(input, (h.storage 3).toNat - (h.storage 2).toNat)] }

/-- A run of events from the empty storage, where every word is 0. -/
def Contract.run (c : Contract) (events : List Event) : History :=
  events.foldl c.step ⟨fun _ => 0, [], [], [], [], []⟩

/-- What a run keeps true after `k` events, with the record of a request as `recordOf`. -/
def Contract.Invariant (c : Contract) (recordOf : List U256 → ByteArray) (k : Nat)
    (h : History) : Prop :=
  QueueBounded h.storage ∧ (h.storage 3).toNat ≤ k ∧
    h.taken.flatten ++ queueOf c.width h.storage = h.accepted ∧
    h.taken.map List.length = h.blocks.map (fun block =>
      if block.1.size = 0 then min block.2 MAX_REQUESTS_PER_BLOCK else 0) ∧
    h.outputs = h.taken.map fun requests => concatBytes (requests.map recordOf)

section Run

variable {c : Contract} {recordOf : List U256 → ByteArray}

/-- A system call with an empty input is the one with no input. -/
theorem afterSystemCall_of_size {max : Nat} {input : ByteArray} {read : U256 → U256}
    (hsize : input.size = 0) :
    afterSystemCall max input read = afterSystemCall max .empty read := by
  simp [afterSystemCall, hsize]

/-- A system call with an empty input returns what the one with no input does. -/
theorem systemCallOutput_of_size {max : Nat} {record : (U256 → U256) → U256 → ByteArray}
    {input : ByteArray} {read : U256 → U256} (hsize : input.size = 0) :
    systemCallOutput max record input read = systemCallOutput max record .empty read := by
  simp [systemCallOutput, hsize]

/-- A system call with an empty input takes what the one with no input does. -/
theorem takenRequests_of_size {width max : Nat} {input : ByteArray} {read : U256 → U256}
    (hsize : input.size = 0) :
    takenRequests width max input read = takenRequests width max .empty read := by
  simp [takenRequests, hsize]

/-- A system call with an input takes no request. -/
theorem takenRequests_of_ne {width max : Nat} {input : ByteArray} {read : U256 → U256}
    (hsize : input.size ≠ 0) : takenRequests width max input read = [] := by
  simp [takenRequests, hsize]

/-- The queue reads only the head, the tail and the slots of the requests up to the tail. -/
theorem queueOf_congr {width : Nat} {read read' : U256 → U256} (h2 : read' 2 = read 2)
    (h3 : read' 3 = read 3)
    (hslots : ∀ i < (read 3).toNat, ∀ j < width,
      read' (requestSlot width i j) = read (requestSlot width i j)) :
    queueOf width read' = queueOf width read := by
  unfold queueOf
  rw [h2, h3]
  refine List.map_congr_left fun k hk => List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp hk
  exact hslots _ (by omega) j (List.mem_range.mp hj)

/-- One event keeps the invariant, as long as one more request fits. -/
theorem Contract.step_invariant (hw : 0 < c.width) (hlen : ∀ call, (c.words call).length = c.width)
    (hadd : ∀ call read store data, c.add call read = some (store, data) →
      store = insert (c.words call) read)
    (hrecord : ∀ read i, c.record read (BitVec.ofNat 256 i) = recordOf (requestAt c.width read i))
    {k : Nat} {h : History} (event : Event) (hinv : c.Invariant recordOf k h)
    (hfit : 4 + (k + 1) * c.width ≤ 2 ^ 256) :
    c.Invariant recordOf (k + 1) (c.step h event) := by
  obtain ⟨hbounded, htail, hqueue, hcount, hout⟩ := hinv
  have hfit' : 4 + ((h.storage 3).toNat + 1) * c.width ≤ 2 ^ 256 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hfit
  have hfits : QueueFits c.width h.storage := by
    unfold QueueFits
    have : (h.storage 3).toNat * c.width ≤ ((h.storage 3).toNat + 1) * c.width :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  cases event with
  | add call =>
    rcases hcall : c.add call h.storage with _ | ⟨store, data⟩
    · simp only [Contract.step, hcall]
      exact ⟨hbounded, by omega, hqueue, hcount, hout⟩
    · simp only [Contract.step, hcall, Contract.Invariant]
      have hstore := hadd call h.storage store data hcall
      subst hstore
      obtain ⟨h3, h2⟩ := insert_counters (hlen call) hw hfit'
      refine ⟨?_, ?_, ?_, hcount, hout⟩
      · unfold QueueBounded at *
        rw [h3, h2]
        omega
      · rw [h3]
        omega
      · rw [queueOf_insert (hlen call) hw hbounded hfit', ← List.append_assoc, hqueue]
  | block input =>
    simp only [Contract.step, Contract.Invariant]
    obtain ⟨hb, ht⟩ := afterSystemCall_bounded (max := MAX_REQUESTS_PER_BLOCK) (input := input)
      hbounded
    refine ⟨hb, by omega, ?_⟩
    by_cases hsize : input.size = 0
    · rw [afterSystemCall_of_size hsize, systemCallOutput_of_size hsize,
        takenRequests_of_size hsize, takenRequests_empty,
        queueOf_afterSystemCall hbounded hfits, systemCallOutput_eq (hrecord h.storage)]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.flatten_append, List.flatten_singleton, List.append_assoc,
          List.take_append_drop, hqueue]
      · simp only [List.map_append, List.map_cons, List.map_nil, hcount, hsize, ↓reduceIte,
          List.length_take, queueOf, List.length_map, List.length_range]
        congr 2
        omega
      · simp only [List.map_append, List.map_cons, List.map_nil, hout]
    · obtain ⟨-, hkeep, hempty⟩ := afterSystemCall_inhibits
        (max := MAX_REQUESTS_PER_BLOCK) (record := c.record) (read := h.storage) hsize
      rw [hempty, takenRequests_of_ne hsize]
      refine ⟨?_, by simp only [List.map_append, List.map_cons, List.map_nil, hcount, hsize,
        ↓reduceIte, List.length_nil], by
          simp only [List.map_append, List.map_cons, List.map_nil, hout]
          rfl⟩
      rw [List.flatten_append, List.flatten_singleton, List.append_nil,
        queueOf_congr (hkeep 2 (by decide)) (hkeep 3 (by decide)) fun i hi j hj => by
          have hslot : 4 + i * c.width + j < 2 ^ 256 := by
            have : (i + 1) * c.width ≤ (h.storage 3).toNat * c.width := Nat.mul_le_mul_right _ hi
            unfold QueueFits at hfits
            rw [Nat.add_mul] at this
            omega
          exact hkeep _ (requestSlot_ne_small hslot (by decide)), hqueue]

/-- A run of events keeps the invariant, as long as one request per event fits. -/
theorem Contract.foldl_invariant (hw : 0 < c.width)
    (hlen : ∀ call, (c.words call).length = c.width)
    (hadd : ∀ call read store data, c.add call read = some (store, data) →
      store = insert (c.words call) read)
    (hrecord : ∀ read i, c.record read (BitVec.ofNat 256 i) = recordOf (requestAt c.width read i)) :
    ∀ (events : List Event) (k : Nat) (h : History), c.Invariant recordOf k h →
      4 + (k + events.length) * c.width ≤ 2 ^ 256 →
      c.Invariant recordOf (k + events.length) (events.foldl c.step h)
  | [], k, h, hinv, _ => hinv
  | event :: events, k, h, hinv, hfit => by
    rw [List.foldl_cons, List.length_cons, show k + (events.length + 1) = k + 1 + events.length by
      omega]
    refine Contract.foldl_invariant hw hlen hadd hrecord events (k + 1) _
      (c.step_invariant hw hlen hadd hrecord event hinv ?_) (by
        simp only [List.length_cons] at hfit
        rw [show k + 1 + events.length = k + (events.length + 1) by omega]
        exact hfit)
    simp only [List.length_cons] at hfit
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hfit

/-- **Over a run from the empty storage, the queue is first in, first out.**

The requests that the blocks took, then those still in the queue, are the requests that the calls
added, in the order of the calls.

Each block with no input took the queue, up to 1,024 requests, and a block with input took none.

Each block returned the records of the requests it took, in order. -/
theorem Contract.fifo (hw : 0 < c.width) (hlen : ∀ call, (c.words call).length = c.width)
    (hadd : ∀ call read store data, c.add call read = some (store, data) →
      store = insert (c.words call) read)
    (hrecord : ∀ read i, c.record read (BitVec.ofNat 256 i) = recordOf (requestAt c.width read i))
    (events : List Event) (hfit : 4 + events.length * c.width ≤ 2 ^ 256) :
    (c.run events).taken.flatten ++ queueOf c.width (c.run events).storage =
        (c.run events).accepted ∧
      (c.run events).taken.map List.length = (c.run events).blocks.map (fun block =>
        if block.1.size = 0 then min block.2 MAX_REQUESTS_PER_BLOCK else 0) ∧
      (c.run events).outputs =
        (c.run events).taken.map fun requests => concatBytes (requests.map recordOf) :=
  (c.foldl_invariant hw hlen hadd hrecord events 0 ⟨fun _ => 0, [], [], [], [], []⟩
    ⟨by simp [QueueBounded], by simp, by simp [queueOf], rfl, rfl⟩ (by simpa using hfit)).2.2

/-- Over a run from the empty storage, the head of the queue is never past its tail. -/
theorem Contract.bounded (hw : 0 < c.width) (hlen : ∀ call, (c.words call).length = c.width)
    (hadd : ∀ call read store data, c.add call read = some (store, data) →
      store = insert (c.words call) read)
    (hrecord : ∀ read i, c.record read (BitVec.ofNat 256 i) = recordOf (requestAt c.width read i))
    (events : List Event) (hfit : 4 + events.length * c.width ≤ 2 ^ 256) :
    QueueBounded (c.run events).storage :=
  (c.foldl_invariant hw hlen hadd hrecord events 0 ⟨fun _ => 0, [], [], [], [], []⟩
    ⟨by simp [QueueBounded], by simp, by simp [queueOf], rfl, rfl⟩ (by simpa using hfit)).1

/-- When every record has `size` bytes, the outputs cut into records are those of the requests
that the blocks took, in order. -/
theorem Contract.outputs_chunks {size : Nat} (hsize : 0 < size)
    (hrecordSize : ∀ words, (recordOf words).size = size) {h : History}
    (hout : h.outputs = h.taken.map fun requests => concatBytes (requests.map recordOf)) :
    h.outputs.flatMap (chunks size) = h.taken.flatten.map recordOf := by
  rw [hout, List.flatMap_map, List.map_flatten, List.flatten_eq_flatMap, List.flatMap_map]
  congr 1
  funext requests
  exact chunks_concatBytes hsize _ fun part hpart => by
    obtain ⟨words, -, rfl⟩ := List.mem_map.mp hpart
    exact hrecordSize words

/-- Each added request has the record that its log gives, by `toRecord`, over any run. -/
theorem Contract.foldl_logs {toRecord : ByteArray → ByteArray}
    (hcontent : ∀ call read store data, c.add call read = some (store, data) →
      recordOf (c.words call) = toRecord data) :
    ∀ (events : List Event) (h : History), h.accepted.map recordOf = h.logs.map toRecord →
      (events.foldl c.step h).accepted.map recordOf = (events.foldl c.step h).logs.map toRecord
  | [], _, hh => hh
  | event :: events, h, hh => by
    rw [List.foldl_cons]
    refine Contract.foldl_logs hcontent events _ ?_
    cases event with
    | add call =>
      rcases hcall : c.add call h.storage with _ | ⟨store, data⟩
      · simp only [Contract.step, hcall]
        exact hh
      · simp only [Contract.step, hcall, List.map_append, List.map_cons, List.map_nil, hh,
          hcontent call h.storage store data hcall]
    | block input =>
      simp only [Contract.step]
      exact hh

/-- **Over a run from the empty storage, the blocks return what the requesters logged, in order.**

Each request's record is what its log gives by `toRecord`, and has `size` bytes.

The outputs cut into records, then the records still in the queue, are those of the logs. -/
theorem Contract.fifo_logs {toRecord : ByteArray → ByteArray} {size : Nat} (hw : 0 < c.width)
    (hlen : ∀ call, (c.words call).length = c.width)
    (hadd : ∀ call read store data, c.add call read = some (store, data) →
      store = insert (c.words call) read)
    (hrecord : ∀ read i, c.record read (BitVec.ofNat 256 i) = recordOf (requestAt c.width read i))
    (hcontent : ∀ call read store data, c.add call read = some (store, data) →
      recordOf (c.words call) = toRecord data)
    (hsize : 0 < size) (hrecordSize : ∀ words, (recordOf words).size = size)
    (events : List Event) (hfit : 4 + events.length * c.width ≤ 2 ^ 256) :
    (c.run events).outputs.flatMap (chunks size) ++
        (queueOf c.width (c.run events).storage).map recordOf =
      (c.run events).logs.map toRecord := by
  obtain ⟨hqueue, -, hout⟩ := c.fifo hw hlen hadd hrecord events hfit
  rw [Contract.outputs_chunks hsize hrecordSize hout, ← List.map_append, hqueue]
  exact c.foldl_logs hcontent events _ rfl

end Run

/-! ## The validator queue -/

/-- The record of a validator request, from its five words. -/
def validatorRecordOf (words : List U256) : ByteArray :=
  validatorRecord (fun slot => words.getD (slot.toNat - 4) 0) 0

/-- The validator contract, as its queue sees it. -/
def validatorContract : Contract where
  width := 5
  add call := addValidator call.verdict call.chainId call.caller call.value call.input
  words call := validatorRequestWords call.caller call.input
  record := validatorRecord

/-- **A validator record has 150 bytes, whatever the storage holds.** -/
theorem size_validatorRecord (read : U256 → U256) (index : U256) :
    (validatorRecord read index).size = 150 := by
  simp [validatorRecord, EthLib.Execution.Evm.size_wordBytes]

/-- The record of a validator request reads only the five words of that request. -/
theorem validatorRecord_ofNat (read : U256 → U256) (i : Nat) :
    validatorRecord read (BitVec.ofNat 256 i) = validatorRecordOf (requestAt 5 read i) := by
  have e (k : Nat) : requestSlot 5 i k = 4 + 5 * BitVec.ofNat 256 i + BitVec.ofNat 256 k := by
    rw [requestSlot, BitVec.mul_comm]
    rfl
  have e0 : (4 + 5 * BitVec.ofNat 256 i : U256) = requestSlot 5 i 0 := by
    rw [e]
    exact (BitVec.add_zero _).symm
  have e1 : (4 + 5 * BitVec.ofNat 256 i + 1 : U256) = requestSlot 5 i 1 := (e 1).symm
  have e2 : (4 + 5 * BitVec.ofNat 256 i + 2 : U256) = requestSlot 5 i 2 := (e 2).symm
  have e3 : (4 + 5 * BitVec.ofNat 256 i + 3 : U256) = requestSlot 5 i 3 := (e 3).symm
  have e4 : (4 + 5 * BitVec.ofNat 256 i + 4 : U256) = requestSlot 5 i 4 := (e 4).symm
  unfold validatorRecordOf validatorRecord
  dsimp only
  rw [e1, e2, e3, e4, e0]
  rfl

/-- A call that the validator contract accepts inserts the five words of its request. -/
theorem addValidator_insert {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    (hadd : addValidator verdict chainId caller value input read = some (store, data)) :
    store = insert (validatorRequestWords caller input) read := by
  unfold addValidator at hadd
  simp only at hadd
  repeat' split at hadd
  all_goals first
    | (cases hadd; simp_all [validatorRequestWords])
    | exact absurd hadd (by simp)

/-- **A validator request that the contract adds goes last, and every earlier one stays.**

The head of the queue does not move. -/
theorem queueOf_addValidator {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, and gives the storage after it.
    (hadd : addValidator verdict chainId caller value input read = some (store, data))
    -- Before the call, the head is not past the tail.
    (hbounded : QueueBounded read)
    -- The five slots of the request, after the tail, are below `2^256`.
    (hfit : 4 + ((read 3).toNat + 1) * 5 ≤ 2 ^ 256) :
    -- The queue after the call is the queue before it, then the words of the new request.
    queueOf 5 store = queueOf 5 read ++ [validatorRequestWords caller input] ∧
      -- The head stays.
      store 2 = read 2 := by
  obtain rfl := addValidator_insert hadd
  have hlen : (validatorRequestWords caller input).length = 5 := rfl
  exact ⟨queueOf_insert hlen (by decide) hbounded hfit, (insert_counters hlen (by decide) hfit).2⟩

/-- **A block takes the first validator requests of the queue, in order, and returns them.**

It takes at most 1,024, and the rest of the queue stays, in order. -/
theorem drain_validator {read : U256 → U256}
    -- The head is not past the tail.
    (hbounded : QueueBounded read)
    -- The slots of the requests up to the tail are below `2^256`.
    (hfits : QueueFits 5 read) :
    -- The block returns the records of the first 1,024 requests, or of all when fewer.
    systemCallOutput MAX_REQUESTS_PER_BLOCK validatorRecord .empty read =
        concatBytes (((queueOf 5 read).take MAX_REQUESTS_PER_BLOCK).map validatorRecordOf) ∧
      -- The queue after the block is the rest, in order.
      queueOf 5 (afterSystemCall MAX_REQUESTS_PER_BLOCK .empty read) =
        (queueOf 5 read).drop MAX_REQUESTS_PER_BLOCK :=
  ⟨systemCallOutput_eq (validatorRecord_ofNat read), queueOf_afterSystemCall hbounded hfits⟩

/-- While the inhibitor holds, the validator contract adds no request. -/
theorem addValidator_inhibited {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input : ByteArray} {read : U256 → U256} (h : read 0 = INHIBITOR) :
    addValidator verdict chainId caller value input read = none := by
  unfold addValidator
  rw [h]
  simp

/-- **Over any run from the empty storage, the validator queue is first in, first out.**

The blocks take each added request once, in the order of the calls, and the rest wait.

No request is lost, repeated or reordered, and no block takes fewer than the EIP says.

The theorem below on the logs states this with only what the blocks return. -/
theorem fifo_validator (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 5 ≤ 2 ^ 256) :
    -- The requests that the blocks took, in order, then those still in the queue,
    (validatorContract.run events).taken.flatten ++
          queueOf 5 (validatorContract.run events).storage =
        -- are the requests that the calls added, in order.
        (validatorContract.run events).accepted ∧
      -- A block with no input took the queue, up to 1,024 requests; one with input took none.
      (validatorContract.run events).taken.map List.length =
        (validatorContract.run events).blocks.map (fun block =>
          if block.1.size = 0 then min block.2 MAX_REQUESTS_PER_BLOCK else 0) ∧
      -- Each block returned the records of the requests it took, in order.
      (validatorContract.run events).outputs =
        (validatorContract.run events).taken.map fun requests =>
          concatBytes (requests.map validatorRecordOf) :=
  validatorContract.fifo (by decide) (fun _ => rfl) (fun _ _ _ _ h => addValidator_insert h)
    validatorRecord_ofNat events hfit

/-- Over any run from the empty storage, the head of the validator queue is never past its tail. -/
theorem queueBounded_validator (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 5 ≤ 2 ^ 256) :
    QueueBounded (validatorContract.run events).storage :=
  validatorContract.bounded (by decide) (fun _ => rfl) (fun _ _ _ _ h => addValidator_insert h)
    validatorRecord_ofNat events hfit

/-! ## The builder queue -/

/-- The record of a builder request, from its four words. -/
def builderRecordOf (words : List U256) : ByteArray :=
  builderRecord (fun slot => words.getD (slot.toNat - 4) 0) 0

/-- The words of the builder request of a call. -/
def builderRequestWords (caller : Address) (input : ByteArray) : List U256 :=
  builderWords caller (input.extract 0 48) (input.extract 48 88)

/-- The builder contract, as its queue sees it. -/
def builderContract : Contract where
  width := 4
  add call := addBuilder call.verdict call.chainId call.caller call.value call.input
  words call := builderRequestWords call.caller call.input
  record := builderRecord

/-- **A builder record has 108 bytes, whatever the storage holds.** -/
theorem size_builderRecord (read : U256 → U256) (index : U256) :
    (builderRecord read index).size = 108 := by
  simp [builderRecord, EthLib.Execution.Evm.size_wordBytes]

/-- The record of a builder request reads only the four words of that request. -/
theorem builderRecord_ofNat (read : U256 → U256) (i : Nat) :
    builderRecord read (BitVec.ofNat 256 i) = builderRecordOf (requestAt 4 read i) := by
  have e (k : Nat) : requestSlot 4 i k = 4 + 4 * BitVec.ofNat 256 i + BitVec.ofNat 256 k := by
    rw [requestSlot, BitVec.mul_comm]
    rfl
  have e0 : (4 + 4 * BitVec.ofNat 256 i : U256) = requestSlot 4 i 0 := by
    rw [e]
    exact (BitVec.add_zero _).symm
  have e1 : (4 + 4 * BitVec.ofNat 256 i + 1 : U256) = requestSlot 4 i 1 := (e 1).symm
  have e2 : (4 + 4 * BitVec.ofNat 256 i + 2 : U256) = requestSlot 4 i 2 := (e 2).symm
  have e3 : (4 + 4 * BitVec.ofNat 256 i + 3 : U256) = requestSlot 4 i 3 := (e 3).symm
  unfold builderRecordOf builderRecord
  dsimp only
  rw [e1, e2, e3, e0]
  rfl

/-- A call that the builder contract accepts inserts the four words of its request. -/
theorem addBuilder_insert {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    (hadd : addBuilder verdict chainId caller value input read = some (store, data)) :
    store = insert (builderRequestWords caller input) read := by
  unfold addBuilder at hadd
  simp only at hadd
  split at hadd
  · cases hadd
    rfl
  · exact absurd hadd (by simp)

/-- **A builder request that the contract adds goes last, and every earlier one stays.**

The head of the queue does not move. -/
theorem queueOf_addBuilder {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, and gives the storage after it.
    (hadd : addBuilder verdict chainId caller value input read = some (store, data))
    -- Before the call, the head is not past the tail.
    (hbounded : QueueBounded read)
    -- The four slots of the request, after the tail, are below `2^256`.
    (hfit : 4 + ((read 3).toNat + 1) * 4 ≤ 2 ^ 256) :
    -- The queue after the call is the queue before it, then the words of the new request.
    queueOf 4 store = queueOf 4 read ++ [builderRequestWords caller input] ∧
      -- The head stays.
      store 2 = read 2 := by
  obtain rfl := addBuilder_insert hadd
  have hlen : (builderRequestWords caller input).length = 4 := rfl
  exact ⟨queueOf_insert hlen (by decide) hbounded hfit, (insert_counters hlen (by decide) hfit).2⟩

/-- **A block takes the first builder requests of the queue, in order, and returns them.**

It takes at most 1,024, and the rest of the queue stays, in order. -/
theorem drain_builder {read : U256 → U256}
    -- The head is not past the tail.
    (hbounded : QueueBounded read)
    -- The slots of the requests up to the tail are below `2^256`.
    (hfits : QueueFits 4 read) :
    -- The block returns the records of the first 1,024 requests, or of all when fewer.
    systemCallOutput MAX_REQUESTS_PER_BLOCK builderRecord .empty read =
        concatBytes (((queueOf 4 read).take MAX_REQUESTS_PER_BLOCK).map builderRecordOf) ∧
      -- The queue after the block is the rest, in order.
      queueOf 4 (afterSystemCall MAX_REQUESTS_PER_BLOCK .empty read) =
        (queueOf 4 read).drop MAX_REQUESTS_PER_BLOCK :=
  ⟨systemCallOutput_eq (builderRecord_ofNat read), queueOf_afterSystemCall hbounded hfits⟩

/-- While the inhibitor holds, the builder contract adds no request. -/
theorem addBuilder_inhibited {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input : ByteArray} {read : U256 → U256} (h : read 0 = INHIBITOR) :
    addBuilder verdict chainId caller value input read = none := by
  unfold addBuilder
  rw [h]
  simp

/-- **Over any run from the empty storage, the builder queue is first in, first out.**

The blocks take each added request once, in the order of the calls, and the rest wait.

No request is lost, repeated or reordered, and no block takes fewer than the EIP says.

The theorem below on the logs states this with only what the blocks return. -/
theorem fifo_builder (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 4 ≤ 2 ^ 256) :
    -- The requests that the blocks took, in order, then those still in the queue,
    (builderContract.run events).taken.flatten ++
          queueOf 4 (builderContract.run events).storage =
        -- are the requests that the calls added, in order.
        (builderContract.run events).accepted ∧
      -- A block with no input took the queue, up to 1,024 requests; one with input took none.
      (builderContract.run events).taken.map List.length =
        (builderContract.run events).blocks.map (fun block =>
          if block.1.size = 0 then min block.2 MAX_REQUESTS_PER_BLOCK else 0) ∧
      -- Each block returned the records of the requests it took, in order.
      (builderContract.run events).outputs =
        (builderContract.run events).taken.map fun requests =>
          concatBytes (requests.map builderRecordOf) :=
  builderContract.fifo (by decide) (fun _ => rfl) (fun _ _ _ _ h => addBuilder_insert h)
    builderRecord_ofNat events hfit

/-- Over any run from the empty storage, the head of the builder queue is never past its tail. -/
theorem queueBounded_builder (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 4 ≤ 2 ^ 256) :
    QueueBounded (builderContract.run events).storage :=
  builderContract.bounded (by decide) (fun _ => rfl) (fun _ _ _ _ h => addBuilder_insert h)
    builderRecord_ofNat events hfit

/-! ## The records carry what the requester sent -/

open EthLib.Execution.Evm (wordBytes loadWord)

/-- The bytes of the word of the first 32 bytes of a block are those bytes. -/
theorem wordBytes_loadWord_extract {b : ByteArray} (s : Nat) (h : s + 32 ≤ b.size) :
    wordBytes (loadWord b s 32) = b.extract s (s + 32) := by
  have e := ByteArray.extract_zero_size (b := wordBytes (loadWord b s 32))
  rw [EthLib.Execution.Evm.size_wordBytes] at e
  rw [← e, EthLib.Execution.Evm.Logic.extract_wordBytes_loadWord (Nat.le_refl _) h]

/-- An address takes 20 bytes. -/
theorem size_addressBytes (address : Address) : (addressBytes address).size = 20 := by
  simp [addressBytes, EthLib.Execution.Evm.size_wordBytes]

/-- **The record of a builder request is what the requester sent: its address, key and PQ data.**

It is the data of the log of the call. -/
theorem builderRecordOf_requestWords (caller : Address) {input : ByteArray}
    (hsize : 88 ≤ input.size) :
    builderRecordOf (builderRequestWords caller input) =
      builderLog caller (input.extract 0 48) (input.extract 48 88) := by
  have hrec : builderRecordOf (builderRequestWords caller input) =
      (wordBytes caller.toU256).extract 12 32 ++
        wordBytes (loadWord (input.extract 0 48) 0 32) ++
        (wordBytes (loadWord ((input.extract 0 48).extract 32 48 ++
          (input.extract 48 88).extract 0 16) 0 32)).extract 0 16 ++
        (wordBytes (loadWord ((input.extract 0 48).extract 32 48 ++
          (input.extract 48 88).extract 0 16) 0 32)).extract 16 32 ++
        (wordBytes (loadWord ((input.extract 48 88).extract 16 40 ++ zeros 8) 0 32)).extract 0 24 :=
    rfl
  rw [hrec, wordBytes_loadWord_extract 0 (by simp; omega),
    wordBytes_loadWord_extract 0 (by simp; omega),
    wordBytes_loadWord_extract 0 (by simp [zeros]; omega)]
  unfold builderLog addressBytes
  simp only [ByteArray.extract_extract, ByteArray.extract_append, ByteArray.size_extract]
  have h48 : min 48 input.size = 48 := Nat.min_eq_left (by omega)
  have h88 : min 88 input.size = 88 := Nat.min_eq_left (by omega)
  apply ByteArray.ext
  simp [h48, h88, Array.extract_append_extract]

/-- The record of the five words of a validator request gives back its fields.

They are the address, the key, the PQ data, then the sweep threshold in reverse byte order. -/
theorem validatorRecordOf_words (caller : Address) {input sweep : ByteArray}
    (hsize : 128 ≤ input.size) (hsweep : sweep.size = 2) :
    validatorRecordOf (validatorWords caller (input.extract 0 48) (input.extract 48 128) sweep) =
      addressBytes caller ++ input.extract 0 48 ++ input.extract 48 128 ++
        ⟨sweep.data.reverse⟩ := by
  have hrec : validatorRecordOf
      (validatorWords caller (input.extract 0 48) (input.extract 48 128) sweep) =
      (wordBytes (loadWord (sweep ++ zeros 10 ++ addressBytes caller) 0 32)).extract 12 32 ++
        wordBytes (loadWord (input.extract 0 48) 0 32) ++
        (wordBytes (loadWord ((input.extract 0 48).extract 32 48 ++
          (input.extract 48 128).extract 0 16) 0 32)).extract 0 16 ++
        (wordBytes (loadWord ((input.extract 0 48).extract 32 48 ++
          (input.extract 48 128).extract 0 16) 0 32)).extract 16 32 ++
        wordBytes (loadWord (input.extract 48 128) 16 32) ++
        wordBytes (loadWord (input.extract 48 128) 48 32) ++
        ⟨((wordBytes (loadWord (sweep ++ zeros 10 ++ addressBytes caller) 0 32)).extract
          0 2).data.reverse⟩ :=
    rfl
  have haddr := size_addressBytes caller
  rw [hrec, wordBytes_loadWord_extract 0 (by simp [zeros, hsweep, haddr]),
    wordBytes_loadWord_extract 0 (by simp; omega), wordBytes_loadWord_extract 0 (by simp; omega),
    wordBytes_loadWord_extract 16 (by simp; omega), wordBytes_loadWord_extract 48 (by simp; omega)]
  have h48 : min 48 input.size = 48 := Nat.min_eq_left (by omega)
  have h128 : min 128 input.size = 128 := Nat.min_eq_left (by omega)
  apply ByteArray.ext
  have a1 : sweep.data.extract 12 2 = #[] := by simp; omega
  have a2 : (addressBytes caller).data.extract 0 20 = (addressBytes caller).data := by
    rw [← haddr]
    exact Array.extract_size
  have a3 : sweep.data.extract 0 2 = sweep.data := by
    rw [← hsweep]
    exact Array.extract_size
  simp [h48, hsweep, zeros, Array.extract_append_extract, ByteArray.extract_append, a1, a2, a3]

/-- The record of the words of a validator request is its log, with the last two bytes reversed. -/
theorem validatorRecordOf_log (caller : Address) {input sweep : ByteArray}
    (hsize : 128 ≤ input.size) (hsweep : sweep.size = 2) :
    validatorRecordOf (validatorWords caller (input.extract 0 48) (input.extract 48 128) sweep) =
      (validatorLog caller (input.extract 0 48) (input.extract 48 128) sweep).extract 0 148 ++
        ⟨((validatorLog caller (input.extract 0 48) (input.extract 48 128) sweep).extract
          148 150).data.reverse⟩ := by
  have hfields :
      (addressBytes caller ++ input.extract 0 48 ++ input.extract 48 128).size = 148 := by
    simp [size_addressBytes]
    omega
  rw [validatorRecordOf_words caller hsize hsweep, validatorLog,
    ByteArray.extract_append_eq_left hfields.symm,
    ByteArray.extract_append_eq_right hfields.symm (by rw [hfields, hsweep])]

/-- The record that a validator log gives: its first 148 bytes, then its last two reversed.

The sweep threshold is big-endian in the log and little-endian in the record. -/
def validatorRecordOfLog (data : ByteArray) : ByteArray :=
  data.extract 0 148 ++ ⟨(data.extract 148 150).data.reverse⟩

/-- **The record of an added validator request is the data of its log, with the sweep threshold
little-endian.**

The log has 150 bytes: the address, the key, the PQ data, then the sweep threshold big-endian.

The record keeps the first 148 bytes and reverses the last two. -/
theorem validatorRecordOf_added {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, with the log data `data`.
    (hadd : addValidator verdict chainId caller value input read = some (store, data)) :
    -- The record of its words is the log data, with its last two bytes in reverse order.
    validatorRecordOf (validatorRequestWords caller input) = validatorRecordOfLog data := by
  unfold validatorRecordOfLog
  unfold addValidator at hadd
  simp only at hadd
  split at hadd
  · exact absurd hadd (by simp)
  · split at hadd
    · rename_i hsz
      split at hadd
      · exact absurd hadd (by simp)
      · split at hadd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hadd
          obtain ⟨-, rfl⟩ := hadd
          simp only [validatorRequestWords, hsz, ↓reduceIte]
          exact validatorRecordOf_log caller (by omega) (by simp; omega)
        · exact absurd hadd (by simp)
    · rename_i hsz
      split at hadd
      · rename_i hsz'
        split at hadd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hadd
          obtain ⟨-, rfl⟩ := hadd
          simp only [validatorRequestWords, hsz, ↓reduceIte]
          exact validatorRecordOf_log caller (by omega) (by simp [zeros])
        · exact absurd hadd (by simp)
      · exact absurd hadd (by simp)

/-- **The record of an added builder request is the data of its log.**

It is the address, the key and the PQ data: what the requester sent. -/
theorem builderRecordOf_added {verdict : ByteArray → Bool} {chainId value : U256}
    {caller : Address} {input data : ByteArray} {read store : U256 → U256}
    -- The call adds a request, with the log data `data`.
    (hadd : addBuilder verdict chainId caller value input read = some (store, data)) :
    -- The record of its words is the log data.
    builderRecordOf (builderRequestWords caller input) = data := by
  unfold addBuilder at hadd
  simp only at hadd
  split at hadd
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hadd
    obtain ⟨-, rfl⟩ := hadd
    exact builderRecordOf_requestWords caller (by omega)
  · exact absurd hadd (by simp)

/-- **Over any run from the empty storage, the validator blocks return what the requesters logged.**

This is the headline result: it reads only the outputs, the logs and the queue left.

Each request comes back once, in the order of the calls, with its sweep threshold little-endian. -/
theorem fifo_validator_logs (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 5 ≤ 2 ^ 256) :
    -- What the blocks returned, cut into records of 150 bytes, then the records still queued,
    (validatorContract.run events).outputs.flatMap (chunks 150) ++
        (queueOf 5 (validatorContract.run events).storage).map validatorRecordOf =
      -- are the logs of the calls that added a request, in order, as records.
      (validatorContract.run events).logs.map validatorRecordOfLog :=
  validatorContract.fifo_logs (by decide) (fun _ => rfl) (fun _ _ _ _ h => addValidator_insert h)
    validatorRecord_ofNat (fun _ _ _ _ h => validatorRecordOf_added h) (by decide)
    (fun _ => size_validatorRecord _ _) events hfit

/-- **Over any run from the empty storage, the builder blocks return what the requesters logged.**

This is the headline result: it reads only the outputs, the logs and the queue left.

Each request comes back once, in the order of the calls, byte for byte. -/
theorem fifo_builder_logs (events : List Event)
    -- The run has few enough events that every slot of a request stays below `2^256`.
    (hfit : 4 + events.length * 4 ≤ 2 ^ 256) :
    -- What the blocks returned, cut into records of 108 bytes, then the records still queued,
    (builderContract.run events).outputs.flatMap (chunks 108) ++
        (queueOf 4 (builderContract.run events).storage).map builderRecordOf =
      -- are the logs of the calls that added a request, in order.
      (builderContract.run events).logs := by
  have h := builderContract.fifo_logs (toRecord := id) (by decide) (fun _ => rfl)
    (fun _ _ _ _ h => addBuilder_insert h) builderRecord_ofNat
    (fun _ _ _ _ h => builderRecordOf_added h) (by decide) (fun _ => size_builderRecord _ _)
    events hfit
  rwa [List.map_id] at h

end PqRegistrationsFv
