module

public import PqRegistrationsFv.Input
public import PqRegistrationsFv.Spec
public import PqRegistrationsFv.StateGas

/-!
# A call that adds a request to the validator queue

- A registration passes the check of the proof of possession, then stores five words and logs.
- A consolidation skips the check, and stores its words with a zero sweep threshold.
- Under the hypotheses of the theorem, every other call reverts with no output and no write.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer
  storageOf_recordStorageRead)
open EthLib.Execution.Blocks.RequestQueue (setSlot setSlot_congr sstore_then sload_then)
open PqRegistrationsFv.Input (ofNat_eq_ofNat xor_size loadWord_eq_of_extract callerBytes
  storageOf_readsMore writesStorage_readsMore)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The data of the log: the caller, then the first 130 bytes of input. -/
abbrev logBytes (message : Message fork) : ByteArray :=
  memoryReadBytes (wordBytes (bitwiseShl 96#256 message.caller.toU256)) 0 20 ++
    ⟨(bufferRead message.calldata 0 130).toArray⟩

/-- The data of the log has 150 bytes. -/
theorem size_logBytes : (logBytes message).size = 150 := by
  simp only [logBytes, ByteArray.size_append]
  rw [size_memoryReadBytes (by rw [size_wordBytes]; decide)]
  simp [bufferRead_length]

/-- From memory of 0 or 2,624 bytes, the caller and the input reach memory before the log. -/
theorem log_memory {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256}
    (hs : s = 0 ∨ s = 2624) (hfork : .shapella ≤ fork) (hgas : 100 ≤ g) :
    Hoare fork (Known CODE message 323 [t] s [] g S ss returnData)
      fun evm => ∃ s' c, 150 ≤ s' ∧ c ≤ 100 ∧
        Known CODE message 338 [0, 150#256, t] s' [(0, logBytes message)] (g - c) S ss returnData
          evm := by
  rcases hs with rfl | rfl
  · iterate 4 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (mstore_known (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by pop_mem; omega)) ?_
    pop_mem
    iterate 3 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (calldatacopy_known (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by pop_mem; omega)) ?_
    pop_mem
    evm_tidyK
    iterate 2 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.of_imp fun evm hk => ⟨_, _, by decide, ?_, hk.readFacts (start := 0)
      (length := 150) (by pop_read) |>.mono fun f hf => by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
    decide
  · iterate 8 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (calldatacopy_known_of_fit (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by decide) (by pop_mem; omega)) ?_
    pop_mem
    iterate 2 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.of_imp fun evm hk => ⟨_, _, by decide, ?_, hk.readFacts (start := 0)
      (length := 150) (by pop_read) |>.mono fun f hf => by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
    decide

/-- LOG0 appends a log of the 150 bytes at the start of memory. -/
theorem log_at {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256} {bytes : ByteArray}
    {facts : List (Nat × ByteArray)} (hb : bytes.size = 150) (hs : 150 ≤ s)
    (hstatic : message.isStatic = false) (hgas : 1575 ≤ g) :
    Hoare fork (Known CODE message 338 [0, 150#256, t] s ((0, bytes) :: facts) g S ss returnData)
      fun evm => ∃ ss' M, ss'.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := bytes } ∧
        At CODE message 339 [t] M (g - 1575) S ss' returnData evm := by
  rintro evm ⟨hat, hsize, -, hall⟩
  have hle : extendMemory evm.memory.size [((0 : U256), 150#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hsize]; simp only [BitVec.reduceToNat]; omega)
  obtain ⟨after, hreach, hat'⟩ := Logic.log (n := 0) (words := []) (rest := [t]) rfl
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by decide) hstatic (by
      rw [hle]
      simp only [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
        GasCosts.OPCODE_LOG_TOPIC, BitVec.reduceToNat, Fin.val_zero]
      omega) evm hat
  have hd := (hall _ List.mem_cons_self).2
  dsimp only at hd
  rw [hb] at hd
  simp only [hle, memoryExtend_zero, logCost, GasCosts.OPCODE_LOG_BASE,
    GasCosts.OPCODE_LOG_DATA_PER_BYTE, GasCosts.OPCODE_LOG_TOPIC, BitVec.reduceToNat, Fin.val_zero,
    show BitVec.toNat (0 : U256) = 0 from rfl, hd, List.map_nil, Nat.add_zero, Nat.mul_zero,
    Nat.reduceAdd, Nat.reduceMul] at hat'
  exact ⟨after, hreach, _, _, rfl, hat'⟩

/-- The enqueue stores the five words, logs the request, moves the tail and stops. -/
theorem tail {S : TransactionState} {ss : Substate} {memory : ByteArray} {g : Nat} {sw : U256}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hmem : memory.size = 0 ∨ memory.size = 2624)
    (hgas : 135500 * storageGasScale fork + 4000 ≤ g) :
    Spec fork (At CODE message 275 [sw] memory g S ss returnData) fun evm =>
      evm.error = none ∧ evm.output = .empty ∧
        WritesStorage message.currentTarget
          (insert [bitwiseOr message.caller.toU256 sw, loadWord message.calldata 0 32,
            loadWord message.calldata 32 32, loadWord message.calldata 64 32,
            loadWord message.calldata 96 32] (storageOf S message.currentTarget)) S evm.state ∧
        evm.substate.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := logBytes message } ∧
        evm.state.getStorageOriginal = S.getStorageOriginal ∧
        g ≤ evm.gas + (135500 * storageGasScale fork + 4000) := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc (by omega)
    fun S1 hw1 ho1 hacc1 g1 ss1 hg1 hl1 => ?_
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc1 (by omega)
    fun S2 hw2 ho2 hacc2 g2 ss2 hg2 hl2 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc2 (by omega)
    fun S3 hw3 ho3 hacc3 g3 ss3 hg3 hl3 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc3 (by omega)
    fun S4 hw4 ho4 hacc4 g4 ss4 hg4 hl4 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc4 (by omega)
    fun S5 hw5 ho5 hacc5 g5 ss5 hg5 hl5 => ?_
  -- The log, from memory of either size.
  refine Triple.seq (Triple.consequence (log_memory (message := message) (S := S5) (ss := ss5)
      (g := g5) (t := storageOf S message.currentTarget 3#256) (returnData := returnData)
      (s := memory.size) hmem hfork (by omega))
    (fun evm hat => ⟨hat.2.2.2.2.2.1 ▸ hat, by rw [hat.2.2.2.2.2.1],
      by rcases hmem with h | h <;> rw [h], fun _ hf => by cases hf⟩) fun _ h => h) ?_
  refine Triple.exists_pre fun s' => Triple.exists_pre fun c => Triple.pure_pre fun hs' =>
    Triple.pure_pre fun hc => Triple.seq (log_at size_logBytes
      hs' hstatic (by omega)) ?_
  refine Triple.exists_pre fun ss6 => Triple.exists_pre fun M => Triple.pure_pre fun hl6 => ?_
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc5 (by omega)
    fun S6 hw6 ho6 hacc6 g6 ss7 hg6 hl7 => ?_
  refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, hgas', hst, hss⟩
  refine ⟨by simpa using herr, hout, ?_, ?_, ?_, by omega⟩
  · rw [hst]
    rw [funext hw1.1] at hw2
    rw [funext hw2.1] at hw3
    rw [funext hw3.1] at hw4
    rw [funext hw4.1] at hw5
    rw [funext hw5.1] at hw6
    have hw := (((((((WritesStorage.recordStorageRead _ S _ _).trans hw1).trans hw2).trans
      hw3).trans hw4).trans hw5).trans hw6)
    refine cast (congrArg (fun f => WritesStorage message.currentTarget f S S6) ?_) hw
    simp only [insert, List.zipIdx, List.foldl_cons, List.foldl_nil,
      storageOf_recordStorageRead, List.length_cons, List.length_nil, Nat.reduceAdd, add, mul,
      show (3#256 : U256) = 3 from rfl]
    generalize storageOf S message.currentTarget 3 = t
    refine setSlot_congr (setSlot_congr (setSlot_congr (setSlot_congr (setSlot_congr
      (setSlot_congr rfl ?_ rfl) ?_ rfl) ?_ rfl) ?_ rfl) ?_ rfl) rfl ?_ <;> bv_omega
  · rw [hss, hl7, hl6, hl5, hl4, hl3, hl2, hl1, hl0]
  · rw [hst, ho6, ho5, ho4, ho3, ho2, ho1]
    rfl

/-- PUSH0, PUSH0 and REVERT at the revert label revert with no output, from any memory. -/
theorem revert_at {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {stack : List U256} (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hstack : stack.length + 2 < STACK_LIMIT) (hgas : 5 ≤ g) :
    Spec fork (At CODE message 0x21f stack memory g S ss returnData) (Answer state none) := by
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.seq (push0 (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by omega)) ?_
  refine Triple.seq (push0 (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Spec.consequence (revert_none (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]))
    (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  exact ⟨hst ▸ hreads, by simpa using herr, hout⟩

/-- A call from another address with no value, while the queue is enabled, reaches byte 72. -/
theorem head (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value = 0)
    (hinh : storageOf state message.currentTarget 0 ≠ INHIBITOR) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    Hoare fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      ∃ g ss, g ≤ gas ∧ gas ≤ g + 2200 ∧ ss.logs = substate.logs ∧
        At CODE message 72 [] .empty g
          (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData evm := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) rfl
    (by omega)) ?_
  generalize (if AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅) = .cold then 2100 else 100) = price
    at hp ⊢
  have hne : equal
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256
      (state.getStorage message.currentTarget (U256.toBeBytes 0)) = 0 :=
    ite_eq_right fun e => hinh (show state.getStorage _ _ = INHIBITOR from
      e.symm.trans (by decide))
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun evm h => ⟨_, _, ?_, ?_, ?_, h⟩
  · omega
  · omega
  · rfl

/-- A call from another address with some value reverts. -/
theorem revert_value (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value ≠ 0)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) (Answer state none) := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 8 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at (.refl _) hfork (by simp [STACK_LIMIT]) (by omega)

/-- A call from another address with no value reverts while the queue is disabled. -/
theorem revert_inhibitor (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value = 0)
    (hinh : storageOf state message.currentTarget 0 = INHIBITOR) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) (Answer state none) := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) rfl
    (by omega)) ?_
  generalize (if AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅) = .cold then 2100 else 100) = price
    at hp ⊢
  have hne : equal
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256
      (state.getStorage message.currentTarget (U256.toBeBytes 0)) ≠ 0 := by
    rw [show state.getStorage message.currentTarget (U256.toBeBytes 0) = INHIBITOR from hinh]
    decide
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at ((TransactionState.ReadsAs.refl _).recordStorageRead _ _) hfork
    (by simp [STACK_LIMIT]) (by omega)

/-- The comparison of the size of the input with a number below `2^256`. -/
theorem equal_size {k : Nat} (hk : k < 2 ^ 256) (hdata : message.calldata.size < 2 ^ 256) :
    equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 message.calldata.size) = 0 ↔
      message.calldata.size ≠ k := by
  unfold equal
  by_cases e : message.calldata.size = k
  · rw [ite_eq_left (by rw [e])]
    simp [e]
  · rw [ite_eq_right fun h => e ((ofNat_eq_ofNat hk hdata).mp h).symm]
    simp [e]

/-- An input of neither 2,394 nor 128 bytes reverts. -/
theorem revert_size {S : TransactionState} {ss : Substate} {g : Nat}
    (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hdata : message.calldata.size < 2 ^ 256) (h2394 : message.calldata.size ≠ 2394)
    (h128 : message.calldata.size ≠ 128) (hgas : 100 ≤ g) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) (Answer state none) := by
  have h1 := (equal_size (by decide) hdata).mpr h2394
  have h2 : bitwiseXor 128#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
    fun e => h128 ((xor_size (by decide) hdata).mp e)
  iterate 10 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- A consolidation whose PQ data does not start with 32 zero bytes reverts. -/
theorem revert_consolidation {S : TransactionState} {ss : Substate} {g : Nat}
    (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 128) (hword : loadWord message.calldata 48 32 ≠ 0)
    (hgas : 100 ≤ g) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) (Answer state none) := by
  have hdata : message.calldata.size < 2 ^ 256 := by omega
  have h1 := (equal_size (k := 2394) (by decide) hdata).mpr (by omega)
  have h2 := (xor_size (k := 128) (by decide) hdata).mpr hsize
  iterate 14 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- A consolidation whose PQ data starts with 32 zero bytes reaches the enqueue, as a triple.

Its sweep threshold is zero. -/
theorem to_enqueueH {S : TransactionState} {ss : Substate} {g : Nat}
    (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 128) (hword : loadWord message.calldata 48 32 = 0)
    (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 275 [0] .empty (g - 74) S ss returnData) := by
  have hdata : message.calldata.size < 2 ^ 256 := by omega
  have h1 := (equal_size (k := 2394) (by decide) hdata).mpr (by omega)
  have h2 := (xor_size (k := 128) (by decide) hdata).mpr hsize
  iterate 17 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A consolidation whose PQ data starts with 32 zero bytes reaches the enqueue with no sweep. -/
theorem to_enqueue {S : TransactionState} {ss : Substate} {g : Nat} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 128) (hword : loadWord message.calldata 48 32 = 0)
    (hgas : 100 ≤ g)
    (next : Spec fork (At CODE message 275 [0] .empty (g - 74) S ss returnData) Q) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) Q :=
  Triple.seq (to_enqueueH hfork hsize hword hgas) next

/-- A registration whose PQ data does not start with 32 zero bytes reaches the check. -/
theorem to_check {S : TransactionState} {ss : Substate} {g : Nat}
    (hsize : message.calldata.size = 2394) (hword : loadWord message.calldata 48 32 ≠ 0)
    (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 109 [] .empty (g - 44) S ss returnData) := by
  have hdata : message.calldata.size < 2 ^ 256 := by omega
  have h1 : equal 2394#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 := by
    rw [hsize]
    decide
  have h2 : isZero (loadWord message.calldata 48 32) = 0 := ite_eq_right hword
  iterate 11 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A registration whose PQ data starts with 32 zero bytes reverts. -/
theorem revert_registration {S : TransactionState} {ss : Substate} {g : Nat}
    (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 2394) (hword : loadWord message.calldata 48 32 = 0)
    (hgas : 100 ≤ g) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) (Answer state none) := by
  have h1 : equal 2394#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 := by
    rw [hsize]
    decide
  have h2 : isZero (loadWord message.calldata 48 32) ≠ 0 := by
    rw [hword]
    decide
  iterate 11 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that fails reverts. -/
theorem revert_check {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (herr : err ≠ 0) (hgas : 100 ≤ g) :
    Spec fork (At CODE message 262 [err] memory g S ss returnData) (Answer state none) := by
  iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that passes reads the sweep threshold and reaches the enqueue, as a triple. -/
theorem check_passesH {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hfork : .shapella ≤ fork) (herr : err = 0) (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 262 [err] memory g S ss returnData)
      (At CODE message 275
        [bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))] memory
        (g - 31) S ss returnData) := by
  iterate 8 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A check that passes reads the sweep threshold and reaches the enqueue. -/
theorem check_passes {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} {Q : Evm fork Nat → Prop} (hfork : .shapella ≤ fork) (herr : err = 0)
    (hgas : 100 ≤ g)
    (next : Spec fork (At CODE message 275
      [bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))] memory
      (g - 31) S ss returnData) Q) :
    Spec fork (At CODE message 262 [err] memory g S ss returnData) Q :=
  Triple.seq (check_passesH hfork herr hgas) next

/-! ## The request of the EIP -/

/-- The big-endian number of the bytes of an address is the address. -/
theorem ofBE_addressBytes (c : Address) :
    EthLib.Base.ByteOrder.ofBE (addressBytes c).data.toList = c.toU256.toNat := by
  have hw := loadWord_wordBytes c.toU256
  unfold loadWord at hw
  rw [show (32 : Nat) = (wordBytes c.toU256).size from (size_wordBytes _).symm,
    bufferRead_zero_size] at hw
  have hlt := EthLib.Base.ByteOrder.ofBE_lt (wordBytes c.toU256).data.toList
  have hv := congrArg BitVec.toNat hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [size_wordBytes] using hlt)] at hv
  have hsplit : wordBytes c.toU256 =
      (wordBytes c.toU256).extract 0 12 ++ (wordBytes c.toU256).extract 12 32 := by
    rw [← ByteArray.extract_eq_extract_append_extract 12 (by omega) (by omega),
      show (32 : Nat) = (wordBytes c.toU256).size from (size_wordBytes _).symm,
      ByteArray.extract_zero_size]
  rw [hsplit] at hv
  simp only [ByteArray.data_append, Array.toList_append, EthLib.Base.ByteOrder.ofBE_append] at hv
  have h1 := EthLib.Base.ByteOrder.ofBE_lt ((wordBytes c.toU256).extract 12 32).data.toList
  have hc := EthLib.Base.Address.toNat_toU256_lt c
  have hlen : ((wordBytes c.toU256).extract 12 32).data.toList.length = 20 := by
    simp [size_wordBytes]
  rw [hlen] at hv h1
  rw [addressBytes]
  omega

/-- The word of the caller and a sweep threshold in its top two bytes. -/
theorem word_first (c : Address) {sw : U256} {sweep : ByteArray} (hs : sweep.size = 2)
    (hsw : sw.toNat = EthLib.Base.ByteOrder.ofBE sweep.data.toList * 2 ^ 240) :
    bitwiseOr c.toU256 sw = loadWord (sweep ++ zeros 10 ++ addressBytes c) 0 32 := by
  have hc := EthLib.Base.Address.toNat_toU256_lt c
  have ha := ofBE_addressBytes c
  have hsl := EthLib.Base.ByteOrder.ofBE_lt sweep.data.toList
  have hlen : sweep.data.toList.length = 2 := by simpa using hs
  rw [hlen] at hsl
  have hB : (sweep ++ zeros 10 ++ addressBytes c).size = 32 := by
    simp [hs, addressBytes, size_wordBytes]
  apply BitVec.eq_of_toNat_eq
  unfold loadWord bitwiseOr
  rw [← hB, bufferRead_zero_size, BitVec.toNat_or, hsw, BitVec.toNat_ofNat]
  simp only [ByteArray.data_append, Array.toList_append, EthLib.Base.ByteOrder.ofBE_append, ha,
    zeros]
  have hz : EthLib.Base.ByteOrder.ofBE (List.replicate 10 (0 : UInt8)) = 0 := by decide
  have hl : (addressBytes c).data.toList.length = 20 := by simp [addressBytes, size_wordBytes]
  simp only [Array.toList_replicate, List.length_replicate, hz, hl, Nat.add_zero]
  generalize EthLib.Base.ByteOrder.ofBE sweep.data.toList = k at *
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_eq]
  omega

/-- The four words of input after the first, as the EIP slices them. -/
theorem words_tail (hsize : 128 ≤ message.calldata.size) :
    [loadWord message.calldata 0 32, loadWord message.calldata 32 32,
      loadWord message.calldata 64 32, loadWord message.calldata 96 32] =
    [loadWord (message.calldata.extract 0 48) 0 32,
      loadWord ((message.calldata.extract 0 48).extract 32 48 ++
        (message.calldata.extract 48 128).extract 0 16) 0 32,
      loadWord (message.calldata.extract 48 128) 16 32,
      loadWord (message.calldata.extract 48 128) 48 32] := by
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine loadWord_eq_of_extract (by omega) ?_ ?_
  all_goals first
    | (simp only [ByteArray.size_extract, ByteArray.size_append]; omega)
    | (simp only [ByteArray.extract_extract, ByteArray.extract_append_extract, Nat.reduceAdd,
        Nat.min_def, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte])

/-- The sweep threshold in the top two bytes of a word read from byte 128. -/
theorem sweep_word (hsize : 130 ≤ message.calldata.size) :
    (bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))).toNat =
      EthLib.Base.ByteOrder.ofBE (message.calldata.extract 128 130).data.toList * 2 ^ 240 := by
  have hs : (message.calldata.extract 128 130).data.toList = bufferRead message.calldata 128 2 := by
    have := congrArg (fun b : ByteArray => b.data.toList) (read_eq_extract (start := 128)
      (size := 2) (data := message.calldata) (by omega))
    simpa using this.symm
  have hr : bufferRead message.calldata 128 32 =
      bufferRead message.calldata 128 2 ++ bufferRead message.calldata 130 30 :=
    bufferRead_add _ _ 2 30
  have h1 := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.calldata 128 2)
  have h2 := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.calldata 130 30)
  rw [bufferRead_length] at h1 h2
  rw [hs]
  unfold bitwiseShl bitwiseShr loadWord
  simp only [BitVec.reduceToNat, Nat.reduceLT, ↓reduceIte]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hr,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  generalize EthLib.Base.ByteOrder.ofBE (bufferRead message.calldata 128 2) = a at *
  generalize EthLib.Base.ByteOrder.ofBE (bufferRead message.calldata 130 30) = b at *
  omega

/-- The five words a registration stores are those of the EIP. -/
theorem words_registration (hsize : message.calldata.size = 2394) :
    [bitwiseOr message.caller.toU256
        (bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))),
      loadWord message.calldata 0 32, loadWord message.calldata 32 32,
      loadWord message.calldata 64 32, loadWord message.calldata 96 32] =
    validatorWords message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 128) (message.calldata.extract 128 130) := by
  rw [validatorWords, word_first _ (by simp; omega) (sweep_word (by omega)),
    words_tail (by omega)]

/-- The five words a consolidation stores are those of the EIP. -/
theorem words_consolidation (hsize : message.calldata.size = 128) :
    [bitwiseOr message.caller.toU256 0,
      loadWord message.calldata 0 32, loadWord message.calldata 32 32,
      loadWord message.calldata 64 32, loadWord message.calldata 96 32] =
    validatorWords message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 128) (zeros 2) := by
  rw [validatorWords, word_first _ (sweep := zeros 2) rfl (by decide),
    words_tail (by omega)]

/-- Bytes from a list then bytes from a list are the bytes of the joined list. -/
theorem mk_append (a b : List UInt8) :
    (⟨(a ++ b).toArray⟩ : ByteArray) = ⟨a.toArray⟩ ++ ⟨b.toArray⟩ := by
  apply ByteArray.ext
  simp

/-- The data of the log of a registration is that of the EIP. -/
theorem log_registration (hsize : message.calldata.size = 2394) :
    logBytes message = validatorLog message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 128) (message.calldata.extract 128 130) := by
  rw [logBytes, validatorLog, callerBytes, read_eq_extract (by omega)]
  simp only [ByteArray.append_assoc]
  rw [← ByteArray.extract_eq_extract_append_extract 128 (by omega) (by omega),
    ← ByteArray.extract_eq_extract_append_extract 48 (by omega) (by omega)]

/-- The data of the log of a consolidation is that of the EIP. -/
theorem log_consolidation (hsize : message.calldata.size = 128) :
    logBytes message = validatorLog message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 128) (zeros 2) := by
  rw [logBytes, validatorLog, callerBytes, show 130 = 128 + 2 from rfl, bufferRead_add,
    mk_append, read_eq_extract (by omega), bufferRead_of_size_le _ (by omega)]
  simp only [ByteArray.append_assoc]
  rw [← ByteArray.append_assoc (a := message.calldata.extract 0 48),
    ← ByteArray.extract_eq_extract_append_extract 48 (by omega) (by omega)]
  simp only [zeros, Nat.zero_add]
  rfl

/-- A word read from 32 bytes is zero exactly when the bytes are. -/
theorem loadWord_eq_zero_iff (data : ByteArray) (start : Nat) :
    loadWord data start 32 = 0 ↔ bufferRead data start 32 = List.replicate 32 0 := by
  have hlen := bufferRead_length data start 32
  have hlt := EthLib.Base.ByteOrder.ofBE_lt (bufferRead data start 32)
  rw [hlen] at hlt
  unfold loadWord
  rw [show (0 : U256) = BitVec.ofNat 256 0 from rfl, ofNat_eq_ofNat (by omega) (by decide),
    EthLib.Base.ByteOrder.ofBE_eq_zero_iff, List.eq_replicate_iff]
  simp [hlen]

/-- The PQ data starts with 32 zero bytes exactly when the word at byte 48 is zero. -/
theorem consolidation_iff (hsize : 80 ≤ message.calldata.size) :
    (((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true) ↔
      loadWord message.calldata 48 32 = 0 := by
  rw [loadWord_eq_zero_iff, ByteArray.extract_extract, beq_iff_eq,
    show min (48 + 32) 128 = 48 + 32 from rfl, ← read_eq_extract (by omega), zeros]
  constructor
  · intro h
    have := congrArg (fun b : ByteArray => b.data.toList) h
    simpa using this
  · intro h
    rw [h]
    rfl

/-! ## The call -/

/-! ## Up to the enqueue -/

/-- The EIP's add function of the validator contract on a call. -/
abbrev addOf (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- A running frame at the enqueue, at most 25,842 gas below `gas`, with reads only since `state`.

- Its memory holds 0 bytes, after a consolidation, or 2,624, after the check.
- Its logs are those of `substate`.
- The add function accepts, with the words that the enqueue stores and its log. -/
def AtEnqueue (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState)
    (substate : Substate) (gas : Nat) (evm : Evm fork Nat) : Prop :=
  ∃ sw g S ss rd, At CODE message 275 [sw] evm.memory g S ss rd evm ∧
    (evm.memory.size = 0 ∨ evm.memory.size = 2624) ∧ gas ≤ g + 25842 ∧ state.ReadsMore S ∧
    ss.logs = substate.logs ∧
    addOf verdict message state = some (insert [bitwiseOr message.caller.toU256 sw,
        loadWord message.calldata 0 32, loadWord message.calldata 32 32,
        loadWord message.calldata 64 32, loadWord message.calldata 96 32]
        (storageOf state message.currentTarget), logBytes message)

/-- A frame that reverts as the add function rejects, or a frame at the enqueue. -/
def RevertOrEnqueue (verdict : ByteArray → Bool) (message : Message fork)
    (state : TransactionState) (substate : Substate) (gas : Nat) (evm : Evm fork Nat) : Prop :=
  (evm.running = false ∧ Answer state none evm ∧ addOf verdict message state = none) ∨
    AtEnqueue verdict message state substate gas evm

/-- A revert on a call that the add function rejects. -/
theorem revertOn {verdict : ByteArray → Bool} {P : Evm fork Nat → Prop}
    (hadd : addOf verdict message state = none) (h : Spec fork P (Answer state none)) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage P
      (RevertOrEnqueue verdict message state substate gas) :=
  HoareOn.consequence (SpecOn.of_spec h) (fun _ h => h) fun _ h => .inl ⟨h.1, h.2, hadd⟩

/-- A call from another address reverts as the add function rejects, or reaches the enqueue.

It reaches the enqueue with at most 25,842 gas spent, with only reads of the state. -/
theorem reach_enqueue {verdict : ByteArray → Bool}
    (hfork : .shapella ≤ fork) (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT) (hdata : message.calldata.size < 2 ^ 256)
    (hgas : 26100 ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      (RevertOrEnqueue verdict message state substate gas) := by
  by_cases hv : message.value = 0
  case neg =>
    exact revertOn (by simp only [addOf, addValidator, ne_eq, hv, not_false_eq_true, true_or,
      ↓reduceIte]) (revert_value hcaller hv hfork (by omega))
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · exact revertOn (by simp only [addOf, addValidator, ne_eq, hinh, or_true, ↓reduceIte])
      (revert_inhibitor hcaller hv hinh hfork (by omega))
  have hrest : addOf verdict message state =
      if message.calldata.size = 2394 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then none
        else if verdict (verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
            (popMessage VALIDATOR_POP_DOMAIN (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
              (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
            (message.calldata.extract 130 2394)) then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
              (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (message.calldata.extract 128 130))
        else none
      else if message.calldata.size = 128 then
        if ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = true then
          some (insert (validatorWords message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2)) (storageOf state message.currentTarget),
            validatorLog message.caller (message.calldata.extract 0 48)
              (message.calldata.extract 48 128) (zeros 2))
        else none
      else none := by
    simp only [addOf, addValidator, ne_eq, hv, hinh, not_true_eq_false, or_false, ↓reduceIte]
  -- The head: the caller, the value and the inhibitor.
  refine HoareOn.seq (HoareOn.of_hoare (head hcaller hv hinh hfork (by omega))) ?_
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate //
        p.1 ≤ gas ∧ gas ≤ p.1 + 2200 ∧ p.2.logs = substate.logs }) evm =>
      At CODE message 72 [] .empty x.1.1
        (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) x.1.2 returnData evm)
    (fun _ ⟨g, ss, hg, hg', hl, h⟩ => ⟨⟨(g, ss), hg, hg', hl⟩, h⟩) fun x => ?_
  obtain ⟨hg, hg', hl⟩ := x.2
  generalize x.1.1 = g at hg hg' ⊢
  generalize x.1.2 = ss at hl ⊢
  have hreads : TransactionState.ReadsAs
      (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) state :=
    (TransactionState.ReadsAs.refl _).recordStorageRead _ _
  have hmore := TransactionState.ReadsMore.recordStorageRead state message.currentTarget
    (U256.toBeBytes 0)
  by_cases h2394 : message.calldata.size = 2394
  · by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A registration with a consolidation marker reverts.
      exact revertOn (by rw [hrest]; simp only [h2394, ↓reduceIte,
        (consolidation_iff (by omega)).mpr hw]) (revert_registration hreads hfork h2394 hw
          (by omega))
    have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
      Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
    -- The check of the proof of possession.
    refine HoareOn.seq (HoareOn.of_hoare (to_check h2394 hw (by omega))) ?_
    refine HoareOn.seq (HoareOn.consequence (pop_checkOn (o := 109) (sigAt := 130)
      (verdict := verdict) (gas := g - 44) (substate := ss) (returnData := returnData)
      (state := state.recordStorageRead message.currentTarget (U256.toBeBytes 0))
      relocated_validator
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, VALIDATOR_POP_DOMAIN])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) hfork hcode hpre hdepth
      (by unfold POP_GAS; omega) (by omega)) (fun _ h => known_of_at_empty h) fun _ h => h) ?_
    -- From each gas and substate after the check.
    refine HoareOn.of_exists
      (R := fun (y : { p : Nat × Substate //
          g - 44 ≤ p.1 + POP_COST ∧ p.2.logs = ss.logs }) evm =>
        Known CODE message (109 + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130)) 0#256]
          2624 [(0, wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130))] y.1.1
          (((state.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordAccountRead
            LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) y.1.2
          (wordBytes (popWord verdict VALIDATOR_POP_DOMAIN message 130)) evm)
      (fun _ ⟨g', ss', hg, hl, h⟩ => ⟨⟨(g', ss'), hg, hl⟩, h⟩) fun y => ?_
    obtain ⟨hg2, hl2⟩ := y.2
    generalize y.1.1 = g2 at hg2 ⊢
    generalize y.1.2 = ss2 at hl2 ⊢
    unfold POP_COST CALL_COST VERIFIER_GAS at hg2
    by_cases hver : verdict (verifyCalldata (popKey message)
        (wordBytes (popHash VALIDATOR_POP_DOMAIN message) ++ zeros 8) (popSig message 130)) = true
    · -- The verifier accepts: the frame reaches the enqueue.
      have herr := err_eq_zero.mpr hver
      refine HoareOn.of_hoare fun evm hk => ?_
      obtain ⟨after, reach, hat⟩ :=
        check_passesH (memory := evm.memory) hfork herr (by omega) evm hk.1
      refine ⟨after, reach, .inr ⟨_, _, _, _, _, by rw [hat.2.2.2.2.2.1]; exact hat,
        by rw [hat.2.2.2.2.2.1]; exact .inr hk.2.1, by omega,
        (hmore.trans (TransactionState.ReadsMore.recordAccountRead _ _)).trans
          (TransactionState.ReadsMore.recordAccountRead _ _), hl2.trans hl, ?_⟩⟩
      rw [hrest]
      simp only [h2394, ↓reduceIte, hc, Bool.false_eq_true]
      rw [← pop_calldata_validator (domain := VALIDATOR_POP_DOMAIN) h2394]
      simp only [hver, ↓reduceIte]
      rw [words_registration h2394, log_registration h2394]
    · -- The verifier rejects: the call reverts.
      have herr : bitwiseOr (bitwiseXor 1#256 (popWord verdict VALIDATOR_POP_DOMAIN message 130))
          0#256 ≠ 0 := fun h => hver (err_eq_zero.mp h)
      refine revertOn ?_ fun evm hk => revert_check (memory := evm.memory)
        ((hreads.recordAccountRead _).recordAccountRead _) hfork herr (by omega) evm hk.1
      rw [hrest]
      simp only [h2394, ↓reduceIte, hc, Bool.false_eq_true]
      rw [← pop_calldata_validator (domain := VALIDATOR_POP_DOMAIN) h2394]
      simp only [hver, Bool.false_eq_true, ↓reduceIte]
  by_cases h128 : message.calldata.size = 128
  · by_cases hw : loadWord message.calldata 48 32 = 0
    · -- A consolidation reaches the enqueue with no sweep threshold.
      refine HoareOn.of_hoare fun evm hat0 => ?_
      obtain ⟨after, reach, hat⟩ := to_enqueueH hfork h128 hw (by omega) evm hat0
      refine ⟨after, reach, .inr ⟨_, _, _, _, _, by rw [hat.2.2.2.2.2.1]; exact hat,
        by rw [hat.2.2.2.2.2.1]; exact .inl rfl, by omega, hmore, hl, ?_⟩⟩
      rw [hrest]
      simp only [h2394, ↓reduceIte]
      simp only [h128, ↓reduceIte]
      simp only [(consolidation_iff (by omega)).mpr hw, ↓reduceIte]
      rw [words_consolidation h128, log_consolidation h128]
    · -- A consolidation with some PQ data reverts.
      have hc : ((message.calldata.extract 48 128).extract 0 32 == zeros 32) = false :=
        Bool.eq_false_iff.mpr fun h => hw ((consolidation_iff (by omega)).mp h)
      exact revertOn (by rw [hrest]; simp [h128, hc])
        (revert_consolidation hreads hfork h128 hw (by omega))
  · -- Any other size reverts.
    exact revertOn (by rw [hrest]; simp only [h2394, h128, ↓reduceIte])
      (revert_size hreads hfork hdata h2394 h128 (by omega))

/-- A call from another address does what the EIP's add function says.

The runner may fail only on the message to the verifier.

A call that adds keeps the words of storage before the transaction. -/
theorem spec_addOn_original {verdict : ByteArray → Bool}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas for the slowest path, a registration the verifier accepts.
    -- The six storage writes cost at most 5 * 22,100 + 25,000 = 135,500 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the checks of the size and the PQ data, 44;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the sweep, 31;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
            message.caller message.value message.calldata
            (storageOf state message.currentTarget) with
        | some (store, data) =>
          evm.error = none ∧ evm.output = .empty ∧
            WritesStorage message.currentTarget store state evm.state ∧
            evm.substate.logs = substate.logs.push
              { address := message.currentTarget, topics := [], data := data } ∧
            evm.state.getStorageOriginal = state.getStorageOriginal
        | none => Answer state none evm := by
  have hscale := one_le_storageGasScale fork
  -- Up to the enqueue or a revert, then the enqueue.
  refine HoareOn.seq (reach_enqueue hfork hcaller hcode hpre hdepth hdata (by omega) hlt)
    (HoareOn.of_hoare ?_)
  rintro evm (⟨hstop, hans, hadd⟩ | ⟨sw, g, S, ss, rd, hat, hmem, hg, hmore, hl, hadd⟩)
  · exact ⟨evm, .refl _, hstop, by rw [show addValidator _ _ _ _ _ _ = _ from hadd]; exact hans⟩
  obtain ⟨fin, reach, hstop, h1, h2, h3, h4, h5, -⟩ := tail (g := g) (S := S) (ss := ss)
    (returnData := rd) hfork hstatic (by rw [hmore.rest]; exact hacc) hmem (by omega) evm hat
  refine ⟨fin, reach, hstop, ?_⟩
  rw [show addValidator _ _ _ _ _ _ = _ from hadd]
  refine ⟨h1, h2, ?_, by rw [h4, hl], by rw [h5, hmore.getStorageOriginal]⟩
  rw [storageOf_readsMore hmore] at h3
  exact (writesStorage_readsMore hmore _).trans h3

/-- A call from another address does what the EIP's add function says.

The runner may fail only on the message to the verifier. -/
theorem spec_addOn {verdict : ByteArray → Bool}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas for the slowest path, a registration the verifier accepts.
    -- The six storage writes cost at most 5 * 22,100 + 25,000 = 135,500 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the checks of the size and the PQ data, 44;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the sweep, 31;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
            message.caller message.value message.calldata
            (storageOf state message.currentTarget) with
        | some (store, data) =>
          evm.error = none ∧ evm.output = .empty ∧
            WritesStorage message.currentTarget store state evm.state ∧
            evm.substate.logs = substate.logs.push
              { address := message.currentTarget, topics := [], data := data }
        | none => Answer state none evm := by
  refine (spec_addOn_original hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas
    hlt).consequence (fun _ h => h) fun evm => ?_
  generalize addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
    message.caller message.value message.calldata (storageOf state message.currentTarget) = add
  rcases add with _ | ⟨store, data⟩
  · exact id
  · exact fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩

/-- A call from another address does what the EIP's add function says.

It assumes that every call to the verifier code answers as the verdict says. -/
theorem spec_add {verdict : ByteArray → Bool}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas for the slowest path, a registration the verifier accepts.
    -- The six storage writes cost at most 5 * 22,100 + 25,000 = 135,500 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the checks of the size and the PQ data, 44;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the sweep, 31;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecUnder fork (Verifies verdict) (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
            message.caller message.value message.calldata
            (storageOf state message.currentTarget) with
        | some (store, data) =>
          evm.error = none ∧ evm.output = .empty ∧
            WritesStorage message.currentTarget store state evm.state ∧
            evm.substate.logs = substate.logs.push
              { address := message.currentTarget, topics := [], data := data }
        | none => Answer state none evm :=
  SpecOn.toUnder <| HoareOn.assumption
    (spec_addOn hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt)
    fun _ _ _ => Verifies.upToGas

end PqRegistrationsFv.Validator
