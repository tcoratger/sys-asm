module

public import DepositFv.HandlerSafety
public import DepositFv.LiveCalls

/-!
# The runs of the code under one counter, when the contract accepts the request

- With enough gas, each check passes, each call succeeds, and the code stops with no error.
- Each block asks for some gas to run, and for what the code after it needs once the block is paid.
- So the proof of a handler is a chain of its blocks, and gives one bound of gas.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (wordBytes_injective valueSlot)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {entry : TransactionState} {pc pc' start size size' k spent need rest limit : Nat}
  {stack stack' : List U256} {facts facts' : List (Nat × ByteArray)} {role : Role}
  {storages storages' : Storages} {passed : Prop} {verifierCode : ByteArray}

/-! ## A code that completes -/

/-- **The code stops with no error**, from each frame at an offset with `need` gas or more.

The frame knows its stack and some ranges of memory, and holds the two storages. -/
def Completes (M : Type) [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (entry : TransactionState) (pc : Nat) (stack : List U256) (size : Nat)
    (facts : List (Nat × ByteArray)) (storages : Storages) (need : Nat) : Prop :=
  ∀ state substate returnData gas, Leaves message.currentTarget storages entry state →
    need ≤ gas → gas < 2 ^ 256 →
    SpecOn fork (Answering M) (Asked M)
      (Known CODE message pc stack size facts gas state substate returnData) fun z => z.error = none

/-- More gas, and more known ranges of memory, keep a code that completes. -/
theorem Completes.mono (next : Completes M message entry pc stack size facts' storages rest)
    (enough : rest ≤ need) (known : ∀ fact ∈ facts', fact ∈ facts) :
    Completes M message entry pc stack size facts storages need :=
  fun state substate returnData gas leaves covers fits =>
    (next state substate returnData gas leaves (Nat.le_trans enough covers) fits).consequence
      (fun _ h => h.mono known) fun _ h => h

/-- A frame whose next step passes its check, to a code that completes, stops with no error. -/
private theorem Completes.after_step {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (ok : passed)
    (h : HoareG fork (Known CODE message pc stack size facts gas state substate returnData)
      (Checked passed fun z => ∃ g after afterLogs, gas ≤ g + spent ∧
        Leaves message.currentTarget storages' entry after ∧
        Known CODE message pc' stack' size' facts' g after afterLogs returnData z))
    (next : Completes M message entry pc' stack' size' facts' storages' rest)
    (enough : rest + spent ≤ gas) (fits : gas < 2 ^ 256) :
    SpecOn fork (Answering M) (Asked M)
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => z.error = none := by
  refine on_seq (HoareOn.of_hoare h.toHoare) (fun _ hp => (at_gas hp.1).symm ▸ fits) ?_
  rintro m (⟨-, g, after, afterLogs, left, leaves, known⟩ | ⟨bad, -⟩) small
  · rw [at_gas known.1] at small
    exact ⟨_, known, next after afterLogs returnData g leaves (by omega) small⟩
  · exact absurd ok bad

/-- A step of the code that passes its check leads to a code that completes. -/
theorem Completes.step (ok : passed)
    -- The step runs from every state with these storages, under every counter with `k` gas.
    (h : ∀ state substate returnData gas, Leaves message.currentTarget storages entry state →
      k ≤ gas → HoareG fork (Known CODE message pc stack size facts gas state substate returnData)
        (Checked passed fun z => ∃ g after afterLogs, gas ≤ g + spent ∧
          Leaves message.currentTarget storages' entry after ∧
          Known CODE message pc' stack' size' facts' g after afterLogs returnData z))
    (next : Completes M message entry pc' stack' size' facts' storages' rest) :
    Completes M message entry pc stack size facts storages (max k (rest + spent)) :=
  fun state substate returnData gas leaves covers fits =>
    next.after_step ok (h state substate returnData gas leaves (by omega)) (by omega) fits

/-- A frame whose next check keeps the state, and passes, stops with no error. -/
theorem Completes.after_check {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (ok : passed)
    (h : HoareG fork (Known CODE message pc stack size facts gas state substate returnData)
      (Checked passed fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z))
    (leaves : Leaves message.currentTarget storages entry state)
    (next : Completes M message entry pc' stack' size' facts' storages rest)
    (enough : rest + spent ≤ gas) (fits : gas < 2 ^ 256) :
    SpecOn fork (Answering M) (Asked M)
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => z.error = none :=
  next.after_step ok (Triple.consequence h (fun _ h => h) fun _ hz =>
    hz.imp (And.imp_right fun ⟨g, left, known⟩ => ⟨g, _, _, left, leaves, known⟩) id) enough fits

/-- A check that keeps the state, and passes, leads to a code that completes. -/
theorem Completes.check (ok : passed)
    (h : ∀ state substate returnData gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      (Checked passed fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z))
    (next : Completes M message entry pc' stack' size' facts' storages rest) :
    Completes M message entry pc stack size facts storages (max k (rest + spent)) :=
  fun state substate returnData gas leaves covers fits =>
    next.after_check ok (h state substate returnData gas (by omega)) leaves (by omega) fits

/-- Steps that check nothing and keep the state lead to a code that completes. -/
theorem Completes.run
    (h : ∀ state substate returnData gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z)
    (next : Completes M message entry pc' stack' size' facts' storages rest) :
    Completes M message entry pc stack size facts storages (max k (rest + spent)) :=
  next.check trivial fun state substate returnData gas enough =>
    Triple.consequence (h state substate returnData gas enough) (fun _ h => h) fun _ hz =>
      .inl ⟨trivial, hz⟩

/-- A code whose last steps stop with no error completes. -/
theorem Completes.ends
    (h : ∀ state substate returnData gas, need ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => z.running = false ∧ z.error = none) :
    Completes M message entry pc stack size facts storages need :=
  fun state substate returnData gas _ enough _ =>
    HoareOn.of_hoare (h state substate returnData gas enough).toHoare

/-! ## What every request needs -/

/-- What a run needs for its calls and its writes to succeed, besides the request. -/
structure Ready (M : Type) [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (entry : TransactionState) (verifierCode : ByteArray) : Prop where
  /-- A fork with PUSH0. -/
  hfork : .shapella ≤ fork
  /-- The verifier and the registry are where the contract calls them. -/
  installed : Installed message entry verifierCode
  /-- The account of the contract exists. -/
  present : (entry.getAccountOptional message.currentTarget).isSome = true
  /-- One more frame is not too deep. -/
  depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT
  /-- The registry answers each call that its specification accepts. -/
  registry : RegistryRuns M fork
  /-- A message starts with its gas as the gas left. -/
  full : ∀ gas reservoir : Nat, GasMeter.gasLeft (GasMeter.start (Meter := M) gas reservoir) = gas

/-! ## The blocks with no call -/

/-- A payment that is right passes its block. -/
theorem Completes.paid {amountAt : Nat} (hfork : .shapella ≤ fork)
    (pays : PayAt CODE start amountAt)
    (paid : Paid (readBytes message.calldata amountAt 8) message.value)
    (next : Completes M message entry (start + PAY_SIZE) [] size facts storages rest) :
    Completes M message entry start [] size facts storages (max 200 (rest + 200)) :=
  next.check ((paymentError_readBytes _ _ _).mpr paid) fun _ _ _ _ enough =>
    payment_run pays rejects_code hfork (by decide) enough

/-- A configuration is hashed to its digest in memory. -/
theorem Completes.digested (hfork : .shapella ≤ fork) (digests : DigestAt CODE start role)
    (hsize : size = 0 ∨ size = 2816) (low : Spares 0 172 facts) (high : Spares 2656 32 facts)
    (next : Completes M message entry (start + DIGEST_SIZE) [] (max size 2688)
      ((2656, wordBytes (configDigest role (chainIdWord message)
        (readBytes message.calldata 1 role.configSize))) :: facts) storages rest) :
    Completes M message entry start [] size facts storages (max 600 (rest + 600)) :=
  next.run fun _ _ _ _ enough => digest_run digests hfork hsize low high enough

/-- A write to the storage of the contract succeeds, in a frame that may write. -/
theorem Completes.sstore (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false)
    (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x55) {key new : U256}
    (next : Completes M message entry (pc + 1) stack size facts
      { storages with own := setSlot storages.own key new } rest) :
    Completes M message entry pc (key :: new :: stack) size facts storages
      (max (25000 * storageGasScale fork) (rest + 22100 * storageGasScale fork)) := by
  refine next.step trivial fun state substate returnData gas leaves enough => ?_
  refine Triple.consequence (sstore_run (Nat.le_trans (by decide) ready.hfork) hlt hbyte notStatic
    (by rw [leaves.accounts]; exact ready.present) enough) (fun _ h => h) ?_
  rintro z ⟨g, after, afterLogs, left, writes, -, known⟩
  rw [leaves.own] at writes
  exact .inl ⟨trivial, g, after, afterLogs, left,
    leaves.writesOwn ready.installed.apart writes, known⟩

/-- A payment that the role admits is counted. -/
theorem Completes.counted (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false)
    (counts : CountAt CODE start role) (admits : storages.Admits role)
    (next : Completes M message entry (start + COUNT_SIZE) [] size facts (storages.count role)
      rest) :
    Completes M message entry start [] size facts storages (max 4500
      (max (25000 * storageGasScale fork) (rest + 22100 * storageGasScale fork) + 4500)) := by
  have h := counts.block
  refine Completes.step admits (fun state substate returnData gas leaves enough =>
    Triple.consequence (count_run counts rejects_code ready.hfork enough) (fun _ h => h)
      fun z hz => ?_)
    (Completes.sstore ready notStatic
      (by block_code h COUNT) (by block_code h COUNT) next)
  rw [leaves.own] at hz
  exact hz.imp (And.imp_right fun ⟨g, after, afterLogs, left, reads, _, known⟩ =>
    ⟨g, after, afterLogs, left, leaves.readsAs reads, known⟩) id

/-- A key whose word is 0 passes the check of a free key. -/
theorem Completes.unused (hfork : .shapella ≤ fork) (block : UnusedAt CODE start) {word : U256}
    (free : word = 0)
    (next : Completes M message entry (start + UNUSED_SIZE) [] size
      ((2784, wordBytes word) :: facts) storages rest) :
    Completes M message entry start [] size ((2784, wordBytes word) :: facts) storages
      (max 100 (rest + 100)) :=
  next.check free fun _ _ _ _ enough => unused_run block rejects_code hfork enough

/-- A key whose word is 1 passes the check of a used key. -/
theorem Completes.used (hfork : .shapella ≤ fork) (block : UsedAt CODE start) {word : U256}
    (used : word = OCCUPIED)
    (next : Completes M message entry (start + USED_SIZE) [] size
      ((2784, wordBytes word) :: facts) storages rest) :
    Completes M message entry start [] size ((2784, wordBytes word) :: facts) storages
      (max 100 (rest + 100)) :=
  next.check (SystemRegistryFv.Input.xor_eq_zero.mpr used.symm) fun _ _ _ _ enough =>
    used_run block rejects_code hfork enough

/-- A record completes, in a frame that may write. -/
theorem Completes.recorded {length : Nat} (hfork : .shapella ≤ fork)
    (records : RecordAt CODE start length) (notStatic : message.isStatic = false) :
    Completes M message entry start [] 2816 [] storages 1500 :=
  .ends fun _ _ _ _ enough => Triple.consequence
    (record_run records hfork (by decide) enough) (fun _ h => h)
      fun _ h => have h := h.resolve_right (by simp [notStatic])
        ⟨h.1, h.2.2.1⟩

/-- STOP completes. -/
theorem Completes.stopped (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x00) :
    Completes M message entry pc stack size facts storages 0 :=
  .ends fun _ _ _ _ _ => Triple.consequence (stop_run hlt hbyte) (fun _ h => h)
    fun _ h => ⟨h.1, h.2.1⟩

/-! ## The blocks with a call -/

/-- The word that a call writes to memory is the word that the callee returned. -/
private theorem word_eq_of_output {word answer : U256}
    (h : 32 ≤ (wordBytes answer).size → wordBytes word = (wordBytes answer).extract 0 32) :
    word = answer :=
  wordBytes_injective ((h (Nat.le_of_eq (size_wordBytes answer).symm)).trans
    (extract_wordBytes answer))

/-- The check of a call passes when it succeeded and returned one word. -/
private theorem callError_wordBytes (word : U256) : callError 32#256 1 (wordBytes word) = 0 :=
  callError_eq_zero.mpr ⟨by rw [size_wordBytes], by decide⟩

/-- **A proof that the verifier accepts passes the block of the verifier.** -/
theorem Completes.verified {proofAt : Nat} (ready : Ready M message entry verifierCode)
    (verifies : VerifyAt CODE start proofAt)
    (hsize : size = 2688 ∨ size = 2816) (spares : Spares 0 2596 facts) {digest : U256}
    (answers : VerifierAnswers M fork verifierCode limit
      (verifierBytes message.calldata proofAt digest))
    (next : Completes M message entry (start + VERIFY_SIZE) [] size
      ((2656, wordBytes digest) :: facts) storages rest) :
    Completes M message entry start [] size ((2656, wordBytes digest) :: facts) storages
      (max (limit + limit / 63 + 5000) (rest + limit + 5000)) := by
  intro state substate returnData gas leaves covers fits
  obtain ⟨hfork, installed, -, hdepth, -, full⟩ := ready
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  have h := verifies.block
  have hcode := leaves.getCode installed.verifier
  refine on_seq (HoareOn.of_hoare (calldata_run verifies hfork (by omega) (by omega)
    spares).toHoare) (fun _ hp => (at_gas hp.1).symm ▸ fits) ?_
  rintro m1 ⟨g1, left1, known1⟩ small1
  rw [at_gas known1.1] at small1
  refine ⟨_, known1, on_seq (HoareOn.of_hoare (gas_run
    (by block_code h VERIFY) (by block_code h VERIFY) (by omega)
    (by simp [STACK_LIMIT])))
    (fun _ hp => (at_gas hp.1).symm ▸ small1) fun m2 known2 _ => ⟨_, known2.1, ?_⟩⟩
  rw [show start + 133 + 1 = start + 134 from rfl]
  have growth : (extendMemory m2.memory.size [((0 : U256), (2596 : U256)), (0, 32)]).cost = 0 := by
    rw [known2.2.1]; rcases hsize with rfl | rfl <;> decide
  refine on_seq (call_run (kind := .staticcall) (op := .staticcall) (byte := 0xfa)
    (address := VERIFIER_ADDRESS) (i := 0) (isz := 2596) (o := 0) (osz := 32) (rest := [])
    (need := limit) (output := wordBytes 1)
    (effect := fun after => TransactionState.ReadsAs after state) hfork (.inr ⟨rfl, rfl⟩)
    (by block_code h VERIFY) (by block_code h VERIFY)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) (by decide +kernel)
    (known2.2.2.2 _ List.mem_cons_self) (by rw [size_verifierBytes]; rfl) hcode installed.plain
    hdepth (by rw [growth]; omega) (by omega) ?serves) (fun _ hp => by rw [at_gas hp]; omega) ?_
  case serves =>
    intro msg sent enough sub empty more covers fits
    replace sent := sent.covers covers
    obtain ⟨ended, run, ok, output, left⟩ := answers more
      (calledState state message VERIFIER_ADDRESS) sub (GasMeter.start more.gas more.reservoir)
      (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) sent.code (by rw [sent.target]; rfl)
      sent.calldata sent.value (by rw [sent.isStatic]; rfl)
      (sent.precompileAddress_eq_none installed.verifierFree) fits
      (by rw [full]; exact Nat.le_trans enough covers.1)
    rw [full] at left
    exact ⟨ended, run, served_static paris sent hcode empty run ok output left⟩
  rintro m3 ⟨g3, after, afterLogs, left3, reads, -, at3⟩ small3
  rw [growth] at left3
  rw [at_gas at3] at small3
  obtain ⟨word, known3, wordOf⟩ := known_word_of_callMemory known2.2.1
    (by rcases hsize with rfl | rfl <;> rfl) known2.2.2.2 (at_every_counter at3)
  obtain rfl : word = 1 := word_eq_of_output wordOf
  clear wordOf
  have grown : size + (extendMemory size [(0, 2596), ((0 : U256), 32#256)]).expandBy = size := by
    rcases hsize with rfl | rfl <;> decide
  rw [grown] at known3
  -- The output spares the facts past the calldata.
  have known3 : Known CODE message (start + 135) [1] size
      ((0, wordBytes 1) :: (2656, wordBytes digest) :: facts) g3 after afterLogs (wordBytes 1)
        m3 := by
    refine (known3.own at3.2.2.2.2.2.2.1).mono fun fact hf => ?_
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
  exact ⟨_, known3, next.after_check
    (bitwiseOr_eq_zero.mpr ⟨SystemRegistryFv.Input.xor_eq_zero.mpr rfl, callError_wordBytes 1⟩)
    (answer_run verifies rejects_code hfork (by omega)) (leaves.readsAs reads) (by omega) small3⟩

/-- **The block of the read holds the word of the key in memory.** -/
theorem Completes.looked (ready : Ready M message entry verifierCode)
    (lookups : LookupAt CODE start role)
    (hsize : size = 0 ∨ size = 2688)
    (next : Completes M message entry (start + LOOKUP_SIZE) [] 2816
      (readFacts message.calldata role storages) storages rest) :
    Completes M message entry start [] size facts storages (max 8000 (rest + 8000)) := by
  refine Completes.mono (facts' := []) ?_ (Nat.le_refl _) (by simp)
  intro state substate returnData gas leaves covers fits
  obtain ⟨hfork, installed, -, hdepth, runs, -⟩ := ready
  have h := lookups.block
  have hcode := leaves.getCode installed.registry
  refine on_seq (HoareOn.of_hoare (lookup_run lookups hfork hsize (by omega)).toHoare)
    (fun _ hp => (at_gas hp.1).symm ▸ fits) ?_
  rintro m1 ⟨g1, left1, known1⟩ small1
  rw [at_gas known1.1] at small1
  refine ⟨_, known1, on_seq (HoareOn.of_hoare (gas_run
    (by block_code h LOOKUP) (by block_code h LOOKUP) (by omega)
    (by simp [STACK_LIMIT])))
    (fun _ hp => (at_gas hp.1).symm ▸ small1) fun m2 known2 _ => ⟨_, known2.1, ?_⟩⟩
  rw [show start + 103 + 1 = start + 104 from rfl]
  have growth : (extendMemory m2.memory.size [((0 : U256), (36 : U256)), (2784, 32)]).cost ≤
      300 := by
    rw [known2.2.1]; rcases hsize with rfl | rfl <;> decide
  refine on_seq (call_run (kind := .staticcall) (op := .staticcall) (byte := 0xfa)
    (address := REGISTRY_ADDRESS) (i := 0) (isz := 36) (o := 2784) (osz := 32) (rest := [])
    (need := 3000) hfork (.inr ⟨rfl, rfl⟩)
    (by block_code h LOOKUP) (by block_code h LOOKUP)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) (by decide +kernel)
    (known2.2.2.2 _ List.mem_cons_self) (by rw [size_readInput]; rfl) hcode
    SystemRegistryFv.delegatedAddress_CODE hdepth (by omega) (by omega)
    fun msg sent enough sub empty =>
      serves_read hfork runs hcode installed.registryFree sent enough empty)
    (fun _ hp => by rw [at_gas hp]; omega) ?_
  rintro m3 ⟨g3, after, afterLogs, left3, reads, -, at3⟩ small3
  rw [at_gas at3] at small3
  obtain ⟨word, known3, wordOf⟩ := known_word_of_callMemory known2.2.1
    (by rcases hsize with rfl | rfl <;> rfl) known2.2.2.2 (at_every_counter at3)
  have held := word_eq_of_output wordOf
  rw [leaves.registry] at held
  subst held
  clear wordOf
  have grown : max size 2656 +
      (extendMemory (max size 2656) [((0 : U256), 36), ((2784 : U256), 32#256)]).expandBy =
        2816 := by
    rcases hsize with rfl | rfl <;> decide
  rw [grown] at known3
  refine ⟨_, (known3.own at3.2.2.2.2.2.2.1).mono (fewer := readFacts message.calldata role storages)
    fun fact hf => ?_, next.after_check (callError_wordBytes _)
      (looked_run lookups rejects_code hfork (by omega)) (leaves.readsAs reads) (by omega) small3⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact List.mem_cons_self
  · rw [List.mem_singleton.mp hf]
    refine .tail _ (List.mem_filter.mpr ⟨.tail _ List.mem_cons_self, ?_⟩)
    simp only [Apart, size_wordBytes, BitVec.reduceToNat]
    rfl

/-- **A grant of the contract passes the block of the write**, which sets the word of the key. -/
theorem Completes.wrote (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false)
    (writes : WriteAt CODE start) (grants : storages.Grants message.currentTarget)
    {key word : U256} (held : (2624, wordBytes key) ∈ facts)
    (next : Completes M message entry (start + WRITE_SIZE) [] 2816 []
      { storages with registry := setSlot storages.registry (valueSlot key) word } rest) :
    Completes M message entry start [word] 2816 facts storages
      (max (26000 * storageGasScale fork + 12000)
        (rest + 25000 * storageGasScale fork + 12000)) := by
  refine Completes.mono (facts' := [(2624, wordBytes key)]) ?_ (Nat.le_refl _) (by simpa using held)
  intro state substate returnData gas leaves covers fits
  obtain ⟨hfork, installed, -, hdepth, runs, -⟩ := ready
  have h := writes.block
  have scale := one_le_storageGasScale fork
  have hcode := leaves.getCode installed.registry
  refine on_seq (HoareOn.of_hoare (writeInput_run writes hfork (by decide) (by omega)).toHoare)
    (fun _ hp => (at_gas hp.1).symm ▸ fits) ?_
  rintro m1 ⟨g1, left1, known1⟩ small1
  rw [at_gas known1.1] at small1
  -- The check that the registry has a code.
  refine ⟨_, known1, on_seq (HoareOn.of_hoare (codeSize_run writes hfork (by omega) hcode (by
    rw [SystemRegistryFv.CODE, NatCode.size_ofNat]; decide)).toHoare)
    (fun _ hp => (at_gas hp.1).symm ▸ small1) ?_⟩
  rintro m2 ⟨g2, left2, known2⟩ small2
  rw [at_gas known2.1] at small2
  replace leaves := leaves.readsAs
    ((TransactionState.ReadsAs.refl state).recordAccountRead REGISTRY_ADDRESS)
  replace hcode := leaves.getCode installed.registry
  refine ⟨_, known2, on_seq (HoareOn.of_hoare (gas_run
    (by block_code h WRITE) (by block_code h WRITE) (by omega)
    (by simp [STACK_LIMIT])))
    (fun _ hp => (at_gas hp.1).symm ▸ small2) fun m3 known3 _ => ⟨_, known3.1, ?_⟩⟩
  rw [show start + 63 + 1 = start + 64 from rfl]
  have growth : (extendMemory m3.memory.size [((0 : U256), (68 : U256)), (0, 0)]).cost = 0 := by
    rw [known3.2.1]; decide
  refine on_seq (call_run (kind := .call) (op := .call) (byte := 0xf1)
    (address := REGISTRY_ADDRESS) (i := 0) (isz := 68) (o := 0) (osz := 0) (rest := [])
    (need := writeGas fork) hfork (.inl ⟨rfl, rfl⟩)
    (by block_code h WRITE) (by block_code h WRITE)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) (by decide +kernel)
    (known3.2.2.2 _ List.mem_cons_self) (by rw [size_writeInput]; rfl) hcode
    SystemRegistryFv.delegatedAddress_CODE hdepth (by rw [growth]; unfold writeGas; omega)
    (by omega) fun msg sent enough sub empty => serves_write runs hcode installed.registryFree
      notStatic (by rw [leaves.registry]; exact grants) sent enough empty)
    (fun _ hp => by rw [at_gas hp]; omega) ?_
  rintro m4 ⟨g4, after, afterLogs, left4, written, -, at4⟩ small4
  rw [at_gas at4] at small4
  rw [growth] at left4
  unfold writeGas at left4
  rw [leaves.registry] at written
  have known4 := (known_size_of_callMemory known3.2.1 (by decide) known3.2.2.2
    (at_every_counter at4)).own at4.2.2.2.2.2.2.1
  exact ⟨_, known4, next.after_check (by decide)
    (written_run writes rejects_code hfork (by omega))
    (leaves.writesRegistry installed.apart written)
    (by omega) small4⟩

/-! ## The handlers of the requests -/

/-- The gas that covers any handler, for a verifier within `limit` gas. -/
def handlerGas (fork : Fork) (limit : Nat) : Nat :=
  limit + limit / 63 + 52000 * storageGasScale fork + 59000

/-- An input of the right size passes the check of a handler. -/
theorem Completes.sized (hfork : .shapella ≤ fork) {label length after : Nat} {tag : U256}
    (known : (label, length, after) ∈ sizeChecks) (hsize : message.calldata.size = length)
    (next : Completes M message entry after [] 0 [] storages rest) :
    Completes M message entry label [tag] 0 [] storages (max 100 (rest + 100)) :=
  next.check (SystemRegistryFv.Input.xor_eq_zero.mpr (by rw [hsize])) fun _ _ _ _ enough =>
    size_run hfork known enough

/-- **The handler of the deposits completes**, for a deposit that the contract accepts. -/
private theorem deposit_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false)
    (hsize : message.calldata.size = 1 + role.configSize + 8 + PROOF_SIZE)
    (accepted : (Request.deposit role (readBytes message.calldata 1 role.configSize)
      (readBytes message.calldata (1 + role.configSize) 8)
      (readBytes message.calldata (1 + role.configSize + 8) PROOF_SIZE)).Accepted
        (contextOf message (VerifierAnswers M fork verifierCode limit)) storages) {tag : U256} :
    Completes M message entry (depositAt role) [tag] 0 [] storages (handlerGas fork limit) := by
  have wide : 40 ≤ role.configSize := by cases role <;> decide
  have scale := one_le_storageGasScale fork
  obtain ⟨paid, admits, answers, free, grants⟩ := accepted
  rw [keyOf_readBytes _ wide] at free
  rw [← verifierBytes_readBytes _ _ _ _ wide] at answers
  refine Completes.mono (Completes.sized ready.hfork
    (length := 1 + role.configSize + 8 + PROOF_SIZE) (after := depositAt role + 11)
    (by cases role <;> simp [sizeChecks, depositAt, Role.configSize, PROOF_SIZE]) hsize <|
    .paid ready.hfork (deposit_pay role) paid <|
    .counted ready notStatic (deposit_count role) admits <|
    .digested ready.hfork (deposit_digest role) (.inl rfl) (spares_nil _ _) (spares_nil _ _) <|
    .verified ready (deposit_verify role) (.inl rfl) (spares_nil _ _) answers <|
    .looked ready (deposit_lookup role) (.inr rfl) <|
    .unused ready.hfork (deposit_unused role) free <|
    .run (fun _ _ _ _ enough => deposit_word_run enough) <|
    .wrote (storages := storages.count role) ready notStatic (deposit_write role) grants
      (.tail _ List.mem_cons_self) <|
    .recorded ready.hfork (deposit_record role) notStatic) ?_ fun _ h => h
  simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
  omega

/-- **The handler of the top-ups completes**, for a top-up that the contract accepts. -/
private theorem topUp_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false) (hsize : message.calldata.size = 49)
    (accepted : (Request.topUp role (readBytes message.calldata 1 40)
      (readBytes message.calldata 41 8)).Accepted
        (contextOf message (VerifierAnswers M fork verifierCode limit)) storages) {tag : U256} :
    Completes M message entry (topUpAt role) [tag] 0 [] storages (handlerGas fork limit) := by
  have scale := one_le_storageGasScale fork
  obtain ⟨paid, admits, used⟩ := accepted
  refine Completes.mono (Completes.sized ready.hfork (length := 49) (after := topUpAt role + 10)
    (by cases role <;> simp [sizeChecks, topUpAt]) hsize <|
    .paid ready.hfork (topUp_pay role) paid <|
    .counted ready notStatic (topUp_count role) admits <|
    .looked ready (topUp_lookup role) (.inl rfl) <|
    .used ready.hfork (topUp_used role) used <|
    .mono (.recorded ready.hfork (topUp_record role) notStatic) (Nat.le_refl _) (by simp))
    ?_ fun _ h => h
  simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
  omega

/-- **The handler of the reservations completes**, for one that the contract accepts. -/
private theorem preregister_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false) (hsize : message.calldata.size = 109 + PROOF_SIZE)
    (accepted : (Request.preregister (readBytes message.calldata 1 108)
      (readBytes message.calldata 109 PROOF_SIZE)).Accepted
        (contextOf message (VerifierAnswers M fork verifierCode limit)) storages) {tag : U256} :
    Completes M message entry preregister [tag] 0 [] storages (handlerGas fork limit) := by
  have scale := one_le_storageGasScale fork
  obtain ⟨noValue, opened, free, above, answers, grants⟩ := accepted
  rw [keyOf_readBytes _ (by decide)] at free
  rw [← verifierBytes_readBytes _ _ _ _ (by decide)] at answers
  refine Completes.mono (Completes.sized ready.hfork (length := 2373) (after := preregister + 11)
    (by simp [sizeChecks]) hsize <|
    -- The inhibitor and the value.
    .step (k := 2300) (spent := 2300) (pc' := preregister + 19) (stack' := []) (size' := 0)
      (facts' := []) (storages' := storages)
      (bitwiseOr_eq_zero.mpr (And.intro opened noValue)) (fun state substate returnData gas leaves
        enough => Triple.consequence (preregister_open_run ready.hfork enough) (fun _ h => h)
          fun z hz => ?opened) <|
    .looked ready preregister_lookup (.inl rfl) <|
    .unused ready.hfork preregister_unused free <|
    .digested ready.hfork preregister_digest (.inr rfl) (by simp [Spares, Apart])
      (by simp [Spares, Apart, size_wordBytes]) <|
    .check (digestError_eq_zero.mpr above)
      (fun _ _ _ _ enough => preregister_digest_run ready.hfork enough) <|
    .verified ready preregister_verify (.inr rfl) (by simp [Spares, Apart]) answers <|
    .run (fun _ _ _ _ enough => preregister_word_run enough) <|
    .wrote ready notStatic preregister_write grants (.tail _ (.tail _ List.mem_cons_self)) <|
    .recorded ready.hfork preregister_record notStatic) ?enough fun _ h => h
  case opened =>
    rw [leaves.own] at hz
    exact hz.imp (And.imp_right fun ⟨g, after, afterLogs, left, reads, _, known⟩ =>
      ⟨g, after, afterLogs, left, leaves.readsAs reads, known⟩) id
  case enough =>
    simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
    omega

/-- **The handler of the finalizations completes**, for one that the contract accepts. -/
private theorem finalize_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false) (hsize : message.calldata.size = 117)
    (accepted : (Request.finalize (readBytes message.calldata 1 108)
      (readBytes message.calldata 109 8)).Accepted
        (contextOf message (VerifierAnswers M fork verifierCode limit)) storages) {tag : U256} :
    Completes M message entry finalize [tag] 0 [] storages (handlerGas fork limit) := by
  have scale := one_le_storageGasScale fork
  obtain ⟨paid, admits, above, same, grants⟩ := accepted
  rw [keyOf_readBytes _ (by decide)] at same
  refine Completes.mono (Completes.sized ready.hfork (length := 117) (after := finalize + 10)
    (by simp [sizeChecks]) hsize <|
    .paid ready.hfork finalize_pay paid <|
    .counted ready notStatic finalize_count admits <|
    .looked ready finalize_lookup (.inl rfl) <|
    .digested ready.hfork finalize_digest (.inr rfl) (by simp [Spares, Apart])
      (by simp [Spares, Apart, size_wordBytes]) <|
    .check (And.intro (digestError_eq_zero.mpr (same ▸ above))
        (SystemRegistryFv.Input.xor_eq_zero.mpr same.symm))
      (fun _ _ _ _ enough => finalize_digest_run ready.hfork enough) <|
    .wrote (storages := storages.count .validator) ready notStatic finalize_write grants
      (.tail _ (.tail _ List.mem_cons_self)) <|
    .mono (.ends (need := 1500) fun _ _ _ _ enough => Triple.consequence
      (finalize_record_run (size := 2816) ready.hfork (by decide) enough)
        (fun _ h => h) fun _ h => have h := h.resolve_right (by simp [notStatic])
          ⟨h.1, h.2.2.1⟩) (Nat.le_refl _) (by simp)) ?_ fun _ h => h
  simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
  omega

/-- **The reset of the counts completes**, for the system caller with no value. -/
private theorem resetCounts_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false)
    (accepted : message.value = 0 ∧ message.caller = SYSTEM_ADDRESS) :
    Completes M message entry resetCounts [] 0 [] storages (handlerGas fork limit) := by
  have scale := one_le_storageGasScale fork
  refine Completes.mono (Completes.check (systemError_eq_zero.mpr accepted)
      (fun _ _ _ _ enough => reset_run ready.hfork enough) <|
    .sstore ready notStatic (by code_fact) (by code_fact) <|
    .run (fun _ _ _ _ enough => reset_second_run ready.hfork enough) <|
    .sstore ready notStatic (by code_fact) (by code_fact) <|
    .stopped (by code_fact) (by code_fact)) ?_ fun _ h => h
  simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
  omega

/-- **The handler of the inhibitor completes**, for the system caller with no value. -/
private theorem setInhibited_completes (ready : Ready M message entry verifierCode)
    (notStatic : message.isStatic = false) (hsize : message.calldata.size = 2)
    (flag : (byteAtOrZero message.calldata 1).toNat ≤ 1)
    (accepted : message.value = 0 ∧ message.caller = SYSTEM_ADDRESS) {tag : U256} :
    Completes M message entry setInhibited [tag] 0 [] storages (handlerGas fork limit) := by
  have scale := one_le_storageGasScale fork
  have small : lessThan 1#256 (BitVec.ofNat 256 (byteAtOrZero message.calldata 1).toNat) = 0 := by
    unfold lessThan
    simp
    omega
  refine Completes.mono (Completes.sized ready.hfork (length := 2) (after := setInhibited + 10)
    (by simp [sizeChecks]) hsize <|
    .check (And.intro (systemError_eq_zero.mpr accepted) small)
      (fun _ _ _ _ enough => setInhibited_run ready.hfork enough) <|
    .sstore ready notStatic (by code_fact) (by code_fact) <|
    .stopped (by code_fact) (by code_fact)) ?_ fun _ h => h
  simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
  omega

/-- **The handler of a capacity completes**, for a call with no value. -/
private theorem capacity_completes (hfork : .shapella ≤ fork) (hsize : message.calldata.size = 1)
    (noValue : message.value = 0) {tag : U256} :
    Completes M message entry (capacityAt role) [tag] 0 [] storages (handlerGas fork limit) := by
  refine Completes.mono (Completes.sized hfork (length := 1) (after := capacityAt role + 10)
    (by cases role <;> simp [sizeChecks, capacityAt]) hsize <|
    .step (k := 5000) (spent := 5000) (pc' := returnWord)
      (stack' := [capacityWord (storages.own INHIBITED_SLOT) (storages.own role.countSlot)])
      (size' := 0) (facts' := []) (storages' := storages) noValue
      (fun state substate returnData gas leaves enough => Triple.consequence
        (capacity_run hfork enough) (fun _ h => h) fun z hz => ?read) <|
    .ends (need := 100) fun _ _ _ _ enough => Triple.consequence (returnWord_run hfork enough)
      (fun _ h => h) fun _ h => ⟨h.1, h.2.1⟩) ?enough fun _ h => h
  case read =>
    rw [leaves.own] at hz
    exact hz.imp (And.imp_right fun ⟨g, after, afterLogs, left, reads, _, known⟩ =>
      ⟨g, after, afterLogs, left, leaves.readsAs reads, known⟩) id
  case enough =>
    simp only [handlerGas, ← Nat.add_max_add_right, Nat.max_le]
    omega

/-! ## The frame -/

/-- An input with a tag of the code goes to a handler that completes. -/
theorem Completes.dispatched (hfork : .shapella ≤ fork)
    (hdata : message.calldata.size < 2 ^ 256) (hsome : message.calldata.size ≠ 0) {label : Nat}
    (known : (byteAtOrZero message.calldata 0, label) ∈ handlers)
    (next : Completes M message entry label
      [BitVec.ofNat 256 (byteAtOrZero message.calldata 0).toNat] 0 [] storages rest) :
    Completes M message entry 0 [] 0 [] storages (rest + 400) :=
  .mono (.run (fun _ _ _ _ enough => tag_run hfork hdata hsome enough)
    (.run (fun _ _ _ _ enough => tagged_run known enough) next)) (by omega) fun _ h => h

/-- **The code completes from its start**, for a request that the contract accepts. -/
theorem frame_completes {request : Request} (ready : Ready M message entry verifierCode)
    (decoded : decode message.calldata = some request)
    (accepted : request.Accepted (contextOf message (VerifierAnswers M fork verifierCode limit))
      storages)
    (writable : request.writes = true → message.isStatic = false) :
    Completes M message entry 0 [] 0 [] storages (handlerGas fork limit + 400) := by
  have hfork := ready.hfork
  rcases decode_cases decoded with ⟨role, tag, hsize⟩ | ⟨role, tag, hsize⟩ | ⟨tag, hsize⟩ |
    ⟨tag, hsize⟩ | ⟨tag, hsize, flag⟩ | ⟨role, tag, hsize⟩ | hempty
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_deposit tag hsize))
    have large : role.configSize ≤ 108 := by cases role <;> decide
    refine .dispatched hfork (by rw [hsize, PROOF_SIZE]; omega) (by omega) (label := depositAt role)
      ?_ (deposit_completes ready (writable rfl) hsize accepted)
    rw [tag]
    cases role <;> simp [handlers, depositTag, depositAt]
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_topUp tag hsize))
    refine .dispatched hfork (by omega) (by omega) (label := topUpAt role) ?_
      (topUp_completes ready (writable rfl) hsize accepted)
    rw [tag]
    cases role <;> simp [handlers, topUpTag, topUpAt]
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_preregister tag hsize))
    exact .dispatched hfork (by rw [hsize]; decide) (by omega) (by rw [tag]; simp [handlers])
      (preregister_completes ready (writable rfl) hsize accepted)
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_finalize tag hsize))
    exact .dispatched hfork (by omega) (by omega) (by rw [tag]; simp [handlers])
      (finalize_completes ready (writable rfl) hsize accepted)
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_setInhibited tag hsize flag))
    exact .dispatched hfork (by omega) (by omega) (by rw [tag]; simp [handlers])
      (setInhibited_completes ready (writable rfl) hsize flag accepted)
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_capacity role tag hsize))
    refine .dispatched hfork (by omega) (by omega) (label := capacityAt role) ?_
      (capacity_completes hfork hsize accepted)
    rw [tag]
    cases role <;> simp [handlers, capacityTag, capacityAt]
  · obtain rfl := Option.some.inj (decoded.symm.trans (decode_resetCounts hempty))
    exact .mono (.run (fun _ _ _ _ enough => dispatch_empty_run hempty enough)
      (resetCounts_completes (limit := limit) ready (writable rfl) accepted)) (by omega)
      fun _ h => h

end DepositFv
