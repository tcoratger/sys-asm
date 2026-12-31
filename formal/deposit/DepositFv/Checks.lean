module

public import DepositFv.Copies
public import DepositFv.Outcome
public import DepositFv.Payment

/-!
# The run of the checks of a deposit, up to the call of the verifier

- The code checks the size and the payment, then hashes the signed message.
- It writes the calldata of the verifier, and checks that the answer is the word 1.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc start gas : Nat}
  {role : Role} {stack : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

/-! ## A jump to the revert -/

/-- A frame that stopped by a revert with no output. -/
def Reverted (z : Evm fork Nat) : Prop :=
  z.running = false ∧ z.error = some .revert ∧ z.output = .empty

/-- The block that reverts does so with no output, from any small stack and any memory. -/
theorem reject_run (rejects : RejectsAt code) (hfork : .shapella ≤ fork)
    (hstack : stack.length ≤ 1000) (hgas : 5 ≤ gas) :
    HoareG fork (Known code message reject stack size facts gas state substate returnData)
      Reverted := by
  have h := rejects.block
  refine Triple.seq (Known.of_atG fun _ => jumpdestG ?_ ?_ ?_) ?_
  · block_code h REJECT
  · block_code h REJECT
  · omega
  refine Triple.seq (Known.of_atG fun _ => push0G hfork ?_ ?_ ?_ ?_) ?_
  · block_code h REJECT
  · block_code h REJECT
  · omega
  · first | omega | (simp only [STACK_LIMIT]; omega)
  rw [show reject + 1 + 1 = reject + 2 from rfl]
  refine Triple.seq (Known.of_atG fun _ => push0G hfork ?_ ?_ ?_ ?_) ?_
  · block_code h REJECT
  · block_code h REJECT
  · omega
  · first
    | (simp only [List.length_cons]; omega)
    | (simp only [List.length_cons, STACK_LIMIT]; omega)
  rw [show reject + 2 + 1 = reject + 3 from rfl]
  rintro evm ⟨hat, -⟩
  refine (Triple.consequence (revertG (start := 0) (size := 0) (Nat.le_trans (by decide) hfork)
    ?_ ?_ (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_) evm hat
  · block_code h REJECT
  · block_code h REJECT
  rintro z ⟨hrun, -, herr, hout, -⟩
  exact ⟨hrun, by simpa using herr, by rw [hout]; simp [memoryReadBytes]⟩

/-- A check of the code: the frame goes on as `next` says when `passed` holds, else it reverts. -/
def Checked (passed : Prop) (next : Evm fork Nat → Prop) (z : Evm fork Nat) : Prop :=
  (passed ∧ next z) ∨ (¬passed ∧ Reverted z)

/-- Two checks in a row are one check of both conditions. -/
theorem Checked.seq {first second : Prop} {P Q R : Evm fork Nat → Prop}
    (h : HoareG fork P (Checked first Q)) (h' : first → HoareG fork Q (Checked second R)) :
    HoareG fork P (Checked (first ∧ second) R) := by
  refine Triple.seq h (Triple.cases (Triple.pure_pre fun passed => ?_) ?_)
  · refine Triple.consequence (h' passed) (fun _ h => h) fun z hz => ?_
    rcases hz with ⟨ok, hz⟩ | ⟨bad, hz⟩
    · exact .inl ⟨⟨passed, ok⟩, hz⟩
    · exact .inr ⟨fun both => bad both.2, hz⟩
  · exact Triple.of_imp fun z hz => .inr ⟨fun both => hz.1 both.1, hz.2⟩

/-- A check goes on with steps that check nothing. -/
theorem Checked.next {passed : Prop} {P Q R : Evm fork Nat → Prop}
    (h : HoareG fork P (Checked passed Q)) (h' : passed → HoareG fork Q R) :
    HoareG fork P (Checked passed R) := by
  refine Triple.seq h (Triple.cases (Triple.pure_pre fun ok => ?_)
    (Triple.of_imp fun _ hz => .inr hz))
  exact Triple.consequence (h' ok) (fun _ h => h) fun _ hz => .inl ⟨ok, hz⟩

/-- A conditional jump to the revert is a check that its word is zero. -/
theorem jump_or_reject (rejects : RejectsAt code) (hfork : .shapella ≤ fork)
    {condition : U256} (hlt : pc < code.size) (hbyte : code[pc] = 0x57)
    (hstack : stack.length ≤ 1000) (hgas : 15 ≤ gas) :
    HoareG fork (Known code message pc (BitVec.ofNat 256 reject :: condition :: stack) size facts
        gas state substate returnData)
      (Checked (condition = 0) (Known code message (pc + 1) stack size facts (gas - 10) state
        substate returnData)) := by
  by_cases hzero : condition = 0
  · exact Triple.consequence (Known.of_atG fun _ => jumpi_of_eq_zeroG hlt hbyte (by omega) hzero)
      (fun _ h => h) fun _ h => .inl ⟨hzero, h⟩
  · refine Triple.seq (Known.of_atG fun _ => jumpi_takenG hlt hbyte (by omega) hzero ?_) ?_
    · exact rejects.block.valid_zero (by decide) (by decide +kernel)
    · rw [rejects.block.toNat_ofNat_zero (by decide +kernel)]
      exact Triple.consequence (reject_run rejects hfork hstack (by omega)) (fun _ h => h)
        fun _ h => .inr ⟨hzero, h⟩

/-! ## The payment -/

/-- The check of a payment, up to the first read of storage. -/
theorem payment_run {amountAt : Nat} (pays : PayAt code start amountAt) (rejects : RejectsAt code)
    (hfork : .shapella ≤ fork) (hstack : stack.length ≤ 900) (hgas : 200 ≤ gas) :
    HoareG fork (Known code message start stack size facts gas state substate returnData)
      (Checked (paymentError message.value (amountWord message.calldata amountAt) = 0)
        (fun z => ∃ g, gas ≤ g + 200 ∧
          Known code message (start + 83) stack size facts g state substate returnData z)) := by
  have h := pays.block
  have h1 := pays.offset
  have offset : (BitVec.ofNat 256 amountAt).toNat = amountAt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pays.small]
  iterate 47 block_stepG h PAY [h1]
  rw [offset]
  refine Triple.consequence (jump_or_reject rejects hfork ?_ ?_ (by omega) (by omega))
    (fun _ h => h) fun _ hz => hz.imp (And.imp_right fun known => ⟨_, by omega, known⟩) id
  · block_code h PAY
  · block_code h PAY

/-! ## The digest of a configuration -/

/-- The code hashes a configuration, and stores the digest past the calldata of the verifier.

Memory is empty, or holds the word that the registry returned before. -/
theorem digest_run (digests : DigestAt code start role) (hfork : .shapella ≤ fork)
    (hsize : size = 0 ∨ size = 2816)
    -- The block writes two ranges, and keeps the facts outside them.
    (low : Spares 0 172 facts) (high : Spares 2656 32 facts) (hgas : 600 ≤ gas) :
    HoareG fork (Known code message start [] size facts gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 600 ∧ Known code message (start + 54) [] (max size 2688)
        ((2656, wordBytes (configDigest role (chainIdWord message)
          (readBytes message.calldata 1 role.configSize))) :: facts)
        g state substate returnData z) := by
  have h := digests.block
  have h1 := digests.domain
  have h2 := digests.configSize
  have h3 := digests.preimageSize
  rcases hsize with rfl | rfl <;> cases role <;>
      simp only [Role.configSize, Nat.reduceAdd] at h2 h3 <;>
    iterate 13 block_stepS h low DIGEST [h1, h2, h3]
  all_goals
    iterate 2 block_stepS h high DIGEST
    refine Triple.of_imp fun z hz => ⟨_, by omega, hz.mono fun fact hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [configDigest, digestInput, ByteArray.append_assoc]
      exact List.mem_cons_self
    · exact .tail _ (.tail _ (.tail _ (.tail _ hf)))

/-! ## The call of the verifier -/

/-- The stack of the call of the verifier, below the gas that it sends. -/
abbrev verifierStack : List U256 :=
  [BitVec.ofNat 256 0x0435cdb9d078c10dd7bf49838f916c1a260c8483, 0, 2596, 0, 32]

/-- The calldata of the verifier, as the code writes it for the hash of a message. -/
def verifierBytes (input : ByteArray) (proofAt : Nat) (digest : U256) : ByteArray :=
  verifyCalldata (readBytes input 1 40) (wordBytes digest ++ zeros 8)
    (readBytes input proofAt PROOF_SIZE)

/-- The word of the selector starts with the selector of the verifier. -/
theorem selector_word : memoryReadBytes (wordBytes
      0xde8f50a100000000000000000000000000000000000000000000000000000000#256) 0 4 =
    VERIFY_SELECTOR := by
  rw [verifySelector_eq]
  decide +kernel

/-- The bytes that the code writes, one write after the other, are the calldata of the verifier. -/
theorem verifierBytes_eq (input : ByteArray) (proofAt : Nat) (digest : U256) :
    verifierBytes input proofAt digest =
      memoryReadBytes (wordBytes
          0xde8f50a100000000000000000000000000000000000000000000000000000000#256) 0 4 ++
        (wordBytes 96#256 ++ (wordBytes 192#256 ++ (wordBytes 288#256 ++ (wordBytes 40#256 ++
          (readBytes input 1 40 ++ (memoryReadBytes (wordBytes 0) 8 24 ++
            (wordBytes 40#256 ++ (wordBytes digest ++ (wordBytes 0 ++ (wordBytes 2264#256 ++
              (readBytes input proofAt 2264 ++
                memoryReadBytes (wordBytes 0) 24 8))))))))))) := by
  rw [selector_word, wordBytes_zero, memoryReadBytes_zeros (by decide),
    memoryReadBytes_zeros (by decide)]
  simp only [verifierBytes, verifyCalldata, abiBytes, PROOF_SIZE, ByteArray.size_append,
    size_bufferRead, size_wordBytes, size_zeros, ByteArray.append_assoc, zeros_append,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceSub]

/-- The code writes the calldata of the verifier from memory offset 0. -/
theorem calldata_run {proofAt : Nat} (verifies : VerifyAt code start proofAt)
    (hfork : .shapella ≤ fork) (hsize : 2688 ≤ size) (hgas : 1000 ≤ gas) {digest : U256}
    -- The block writes one range, and keeps the facts outside it.
    (spares : Spares 0 2596 facts) :
    HoareG fork (Known code message start [] size ((2656, wordBytes digest) :: facts) gas state
        substate returnData)
      (fun z => ∃ g, gas ≤ g + 1000 ∧ Known code message (start + 133) verifierStack size
        ((0, verifierBytes message.calldata proofAt digest) :: (2656, wordBytes digest) :: facts)
        g state substate returnData z) := by
  have h := verifies.block
  have h1 := verifies.offset
  have offset : (BitVec.ofNat 256 proofAt).toNat = proofAt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt verifies.small]
  rw [verifierBytes_eq]
  iterate 47 block_stepS h spares VERIFY [h1]
  rw [offset]
  refine Triple.of_imp fun z hz => ⟨_, ?_, (hz.readFacts (start := 0) (length := 2596)
    (by evm_read)).mono fun fact hf => ?_⟩
  · omega
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (i := 13) (by simpa using hf))

/-! ## After the call -/

/-- The word of the check that a call succeeded and returned a number of bytes. -/
abbrev callError (length flag : U256) (returned : ByteArray) : U256 :=
  bitwiseOr (bitwiseXor length (BitVec.ofNat 256 returned.size)) (isZero flag)

/-- The code goes on when the call succeeded, and returned exactly the word 1. -/
theorem answer_run {proofAt : Nat} (verifies : VerifyAt code start proofAt)
    (rejects : RejectsAt code) (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {flag word : U256} :
    HoareG fork (Known code message (start + 135) [flag] size ((0, wordBytes word) :: facts) gas
        state substate returnData)
      (Checked (bitwiseOr (bitwiseXor 1#256 word) (callError 32#256 flag returnData) = 0)
        (fun z => ∃ g, gas ≤ g + 100 ∧ Known code message (start + 151) [] size facts g state
          substate returnData z)) := by
  have h := verifies.block
  block_stepG h VERIFY
  refine Triple.seq (Known.of_atG fun _ => returndatasizeG (Nat.le_trans (by decide) hfork)
    (by block_code h VERIFY) (by block_code h VERIFY) (by omega)
    (by simp [STACK_LIMIT])) ?_
  rw [show start + 136 + 1 = start + 137 from rfl]
  iterate 9 block_stepG h VERIFY
  refine Checked.next (jump_or_reject rejects hfork ?_ ?_ (by simp) (by omega)) fun _ =>
    Triple.of_imp fun z hz => ⟨_, ?_, hz.mono fun _ hf => .tail _ hf⟩
  · block_code h VERIFY
  · block_code h VERIFY
  · omega

end DepositFv
