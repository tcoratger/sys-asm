module

public import DepositFv.Input
public import DepositFv.RegistryBlocks
public import DepositFv.RegistryCalls
public import DepositFv.Running
public import SystemRegistryFv.Maps

/-!
# The blocks that call the verifier and the registry, under any gas meter

- A run that does not fail quietly passes the checks of a block, and each call answered as asked.
- A static call changes nothing that the code reads.
- The write to the registry needs a grant, and sets one word.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (wordBytes_injective valueSlot authoritySlot)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {entry state : TransactionState} {entrySubstate substate : Substate}
  {m s : Evm fork M} {pc start size : Nat} {role : Role} {facts : List (Nat × ByteArray)}
  {storages : Storages} {returnData verifierCode : ByteArray}

/-- A byte of the code that decodes to an opcode of the fork is that opcode. -/
theorem ofByte_of_byte {found byte : UInt8} {op : Op} (same : found = byte)
    (decoded : Op.decode byte = some op) (active : op.since ≤ fork) :
    Op.ofByte fork found = some op :=
  same ▸ ofByte_of_decode decoded active

/-- The word of two checks is zero exactly when both words are. -/
theorem bitwiseOr_eq_zero {a b : U256} : bitwiseOr a b = 0 ↔ a = 0 ∧ b = 0 :=
  BitVec.or_eq_zero_iff

/-- The word of the check of a call is zero exactly when the call succeeded with that size. -/
theorem callError_eq_zero {length flag : U256} {returned : ByteArray} :
    callError length flag returned = 0 ↔ BitVec.ofNat 256 returned.size = length ∧ flag ≠ 0 := by
  rw [bitwiseOr_eq_zero, SystemRegistryFv.Input.xor_eq_zero, eq_comm, isZero]
  by_cases h : flag = 0 <;> simp [h]

/-- The calldata of the verifier has 2,596 bytes. -/
theorem size_verifierBytes (input : ByteArray) (proofAt : Nat) (digest : U256) :
    (verifierBytes input proofAt digest).size = 2596 := by
  rw [verifierBytes_eq, selector_word, verifySelector_eq]
  simp only [ByteArray.size_append, size_wordBytes, size_bufferRead]
  decide +kernel

/-- The first 32 bytes of a word are the word. -/
theorem extract_wordBytes (word : U256) : (wordBytes word).extract 0 32 = wordBytes word := by
  conv_lhs => rw [← size_wordBytes word]
  exact ByteArray.extract_zero_size

/-! ## The payment and the digest -/

/-- A run that passes the check of a payment was paid the amount that its input asks. -/
theorem Running.paid {amountAt : Nat} (hfork : .shapella ≤ fork)
    (pays : PayAt CODE start amountAt)
    (running : Running message entry entrySubstate s start [] size facts storages)
    (hok : ¬QuietFail s) :
    Paid (readBytes message.calldata amountAt 8) message.value ∧
      Running message entry entrySubstate s (start + PAY_SIZE) [] size facts storages :=
  (running.check (k := 200) pays.resume (fun _ _ _ _ enough =>
    payment_run pays rejects_code hfork (by decide) enough) hok).imp_left
      (paymentError_readBytes _ _ _).mp

/-- A run past the hash of a configuration holds the digest in memory. -/
theorem Running.digested (hfork : .shapella ≤ fork) (digests : DigestAt CODE start role)
    (hsize : size = 0 ∨ size = 2816) (low : Spares 0 172 facts) (high : Spares 2656 32 facts)
    (running : Running message entry entrySubstate s start [] size facts storages)
    (hok : ¬QuietFail s) :
    Running message entry entrySubstate s (start + DIGEST_SIZE) [] (max size 2688)
      ((2656, wordBytes (configDigest role (chainIdWord message)
        (readBytes message.calldata 1 role.configSize))) :: facts) storages :=
  running.run (k := 600) digests.resume
    (fun _ _ _ _ enough => digest_run digests hfork hsize low high enough) hok

/-! ## The verifier -/

/-- **A run that passes the block of the verifier had a proof that the verifier accepts.** -/
theorem Running.verified {proofAt : Nat} (hfork : .shapella ≤ fork)
    (verifies : VerifyAt CODE start proofAt)
    -- The verifier holds a code that is no delegation, and no precompile answers there.
    (hverifier : entry.getCode (entry.getAccount VERIFIER_ADDRESS).codeHash = .ok verifierCode)
    (hplain : delegatedAddress verifierCode = none)
    (hfree : NoPrecompileAt message VERIFIER_ADDRESS)
    -- The contract may have counted a payment before.
    (stored : storages = storagesOf entry message.currentTarget ∨
      ∃ role, storages = (storagesOf entry message.currentTarget).count role)
    (hsize : size = 2688 ∨ size = 2816) (spares : Spares 0 2596 facts) {digest : U256}
    (running : Running message entry entrySubstate s start [] size
      ((2656, wordBytes digest) :: facts) storages) (hok : ¬QuietFail s) :
    VerifierAccepts M message entry verifierCode (verifierBytes message.calldata proofAt digest) ∧
      Running message entry entrySubstate s (start + VERIFY_SIZE) [] size
        ((2656, wordBytes digest) :: facts) storages := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  have h := verifies.block
  obtain ⟨m1, state, substate, returnData, known1, ⟨within1, hs1⟩, leaves, logs⟩ :=
    running.run (k := 1000) (verifies.resume 0 (by simp))
      (fun state substate returnData gas enough =>
        calldata_run verifies hfork (by omega) enough spares) hok
  obtain ⟨m2, left, known2, within2, hs2⟩ := gas_run_meter
    (by block_code h VERIFY) (by block_code h VERIFY) known1 within1 hs1 hok
  rw [show start + 133 + 1 = start + 134 from rfl] at known2
  have hcode := leaves.getCode hverifier
  obtain ⟨m3, output, flag, after, afterLogs, returned, at3, answer, runs3⟩ := call_known_meter
    (op := .staticcall) (address := VERIFIER_ADDRESS) (i := 0) (isz := 2596) (o := 0) (osz := 32)
    (rest := []) (Nat.le_trans (by decide) hfork) rfl (.inr rfl)
    (by block_code h VERIFY)
    (ofByte_of_byte (byte := 0xfa)
      (by block_code h VERIFY) rfl
      (Nat.le_trans (by decide) hfork))
    (by decide +kernel) List.mem_cons_self
    (by rw [size_verifierBytes]; rfl) hcode hplain known2 within2 hs2 hok
  obtain ⟨word, known3, wordOf⟩ := known_word_of_callMemory (known2 0).2.1
    (by rcases hsize with rfl | rfl <;> rfl) (known2 0).2.2.2 at3
  -- Memory does not grow, and the output spares the facts past the calldata.
  have grown : size + (extendMemory size [(0, 2596), ((0 : U256), 32#256)]).expandBy = size := by
    rcases hsize with rfl | rfl <;> decide
  have known3 : KnownAny CODE message (start + 135) [flag] size
      ((0, wordBytes word) :: (2656, wordBytes digest) :: facts) after afterLogs returned m3 := by
    rw [grown] at known3
    refine fun g => (known3 g).mono fun fact hf => ?_
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_self
    · refine .tail _ (List.mem_filter.mpr ⟨.tail _ hf, ?_⟩)
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [Apart]
      · have := spares fact hf
        simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
        simp only [BitVec.reduceToNat] at *
        omega
  -- The check of the answer.
  obtain ⟨accepted, m4, known4, runs4⟩ := checked_next (verifies.resume 135 (by simp))
    (fun gas enough => answer_run verifies rejects_code hfork enough) known3 runs3 hok
  rw [bitwiseOr_eq_zero, SystemRegistryFv.Input.xor_eq_zero, callError_eq_zero] at accepted
  obtain ⟨rfl, returnedSize, flagSet⟩ := accepted
  obtain ⟨caller, msg, child, answered, rfl, lt⟩ := answer.resolve_left flagSet
  obtain ⟨reads, readsAfter, sameLogs⟩ := answered.static paris hcode
  refine ⟨?_, m4, after, afterLogs, returned, known4, runs4, leaves.readsAs readsAfter,
    sameLogs.trans logs⟩
  have enough : 32 ≤ child.output.size := by
    rw [answered.returned] at returnedSize
    have := congrArg BitVec.toNat returnedSize
    simp only [BitVec.toNat_ofNat] at this
    omega
  have before := leaves.readsAs reads
  obtain ⟨meter, held, ended, run, rfl⟩ := answered.ends (by rw [answered.sent.target]; rfl)
  refine ⟨msg, caller.state, _, meter, held, ended, answered.sent, lt,
    answered.sent.precompileAddress_eq_none hfree, ⟨storages, stored, before.writesStorage ?_⟩,
    run, answered.ok, by rw [← answered.returned]; exact returnedSize, (wordOf enough).symm⟩
  rcases stored with rfl | ⟨role, rfl⟩ <;> rfl

end DepositFv
