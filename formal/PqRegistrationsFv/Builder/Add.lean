module

public import PqRegistrationsFv.Input
public import PqRegistrationsFv.StateGas

/-!
# A call that adds a request to the builder queue

- A request of 2,352 bytes passes the check of the proof of possession.
- It then stores four words, logs the caller and the first 88 bytes of input, and moves the tail.
- Under the hypotheses of the theorem, every other call reverts with no output and no write.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer
  storageOf_recordStorageRead)
open EthLib.Execution.Blocks.RequestQueue (setSlot setSlot_congr sstore_then sload_then)
open PqRegistrationsFv.Input (xor_size loadWord_eq_of_extract callerBytes storageOf_readsMore
  writesStorage_readsMore)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The data of the log: the caller, then the first 88 bytes of input. -/
abbrev logBytes (message : Message fork) : ByteArray :=
  memoryReadBytes (wordBytes (bitwiseShl 96#256 message.caller.toU256)) 0 20 ++
    ⟨(bufferRead message.calldata 0 88).toArray⟩

/-- The data of the log has 108 bytes. -/
theorem size_logBytes : (logBytes message).size = 108 := by
  simp only [logBytes, ByteArray.size_append]
  rw [size_memoryReadBytes (by rw [size_wordBytes]; decide)]
  simp [bufferRead_length]

/-- From the memory of the check, the caller and the input reach memory before the log. -/
theorem log_memory {S : TransactionState} {ss : Substate} {g : Nat} {t : U256}
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ g) :
    Hoare fork (Known CODE message 280 [t] 2624 [] g S ss returnData)
      fun evm => ∃ c, c ≤ 100 ∧
        Known CODE message 295 [0, 108#256, t] 2624 [(0, logBytes message)] (g - c) S ss
          returnData evm := by
  iterate 8 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.seq (calldatacopy_known_of_fit (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by decide) (by pop_mem; omega)) ?_
  pop_mem
  iterate 2 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun evm hk => ⟨_, ?_, hk.readFacts (start := 0)
    (length := 108) (by pop_read) |>.mono fun f hf => by
      rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
  decide

/-- LOG0 appends a log of the 108 bytes at the start of memory. -/
theorem log_at {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256} {bytes : ByteArray}
    {facts : List (Nat × ByteArray)} (hb : bytes.size = 108) (hs : 108 ≤ s)
    (hstatic : message.isStatic = false) (hgas : 1239 ≤ g) :
    Hoare fork (Known CODE message 295 [0, 108#256, t] s ((0, bytes) :: facts) g S ss returnData)
      fun evm => ∃ ss' M, ss'.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := bytes } ∧
        At CODE message 296 [t] M (g - 1239) S ss' returnData evm := by
  rintro evm ⟨hat, hsize, -, hall⟩
  have hle : extendMemory evm.memory.size [((0 : U256), 108#256)] = ⟨0, 0⟩ :=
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

/-- The enqueue stores the four words, logs the request, moves the tail and stops. -/
theorem tail {S : TransactionState} {ss : Substate} {memory : ByteArray} {g : Nat}
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    (hmem : memory.size = 2624)
    (hgas : 113400 * storageGasScale fork + 4000 ≤ g) :
    Spec fork (At CODE message 238 [] memory g S ss returnData) fun evm =>
      evm.error = none ∧ evm.output = .empty ∧
        WritesStorage message.currentTarget
          (insert [message.caller.toU256, loadWord message.calldata 0 32,
            loadWord message.calldata 32 32,
            bitwiseShl 64#256 (bitwiseShr 64#256 (loadWord message.calldata 64 32))]
            (storageOf S message.currentTarget)) S evm.state ∧
        evm.substate.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := logBytes message } ∧
        evm.state.getStorageOriginal = S.getStorageOriginal ∧
        g ≤ evm.gas + (113400 * storageGasScale fork + 4000) := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 7 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc (by omega)
    fun S1 hw1 ho1 hacc1 g1 ss1 hg1 hl1 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc1 (by omega)
    fun S2 hw2 ho2 hacc2 g2 ss2 hg2 hl2 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc2 (by omega)
    fun S3 hw3 ho3 hacc3 g3 ss3 hg3 hl3 => ?_
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc3 (by omega)
    fun S4 hw4 ho4 hacc4 g4 ss4 hg4 hl4 => ?_
  -- The log, from the memory of the check.
  refine Triple.seq (Triple.consequence (log_memory (message := message) (S := S4) (ss := ss4)
      (g := g4) (t := storageOf S message.currentTarget 3#256) (returnData := returnData)
      hfork (by omega))
    (fun evm hat => ⟨hat.2.2.2.2.2.1 ▸ hat, by rw [hat.2.2.2.2.2.1, hmem],
      by decide, fun _ hf => by cases hf⟩) fun _ h => h) ?_
  refine Triple.exists_pre fun c => Triple.pure_pre fun hc => Triple.seq (log_at size_logBytes
      (by decide) hstatic (by omega)) ?_
  refine Triple.exists_pre fun ss5 => Triple.exists_pre fun M => Triple.pure_pre fun hl5 => ?_
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then_original (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    hstatic hacc4 (by omega)
    fun S5 hw5 ho5 hacc5 g5 ss6 hg5 hl6 => ?_
  refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, hgas', hst, hss⟩
  refine ⟨by simpa using herr, hout, ?_, ?_, ?_, by omega⟩
  · rw [hst]
    rw [funext hw1.1] at hw2
    rw [funext hw2.1] at hw3
    rw [funext hw3.1] at hw4
    rw [funext hw4.1] at hw5
    have hw := ((((((WritesStorage.recordStorageRead _ S _ _).trans hw1).trans hw2).trans
      hw3).trans hw4).trans hw5)
    refine cast (congrArg (fun f => WritesStorage message.currentTarget f S S5) ?_) hw
    simp only [insert, List.zipIdx, List.foldl_cons, List.foldl_nil,
      storageOf_recordStorageRead, List.length_cons, List.length_nil, Nat.reduceAdd, add, mul,
      show (3#256 : U256) = 3 from rfl]
    generalize storageOf S message.currentTarget 3 = t
    refine setSlot_congr (setSlot_congr (setSlot_congr (setSlot_congr
      (setSlot_congr rfl ?_ rfl) ?_ rfl) ?_ rfl) ?_ rfl) rfl ?_ <;> bv_omega
  · rw [hss, hl6, hl5, hl4, hl3, hl2, hl1, hl0]
  · rw [hst, ho5, ho4, ho3, ho2, ho1]
    rfl

/-- PUSH0, PUSH0 and REVERT at the revert label revert with no output, from any memory. -/
theorem revert_at {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {stack : List U256} (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hstack : stack.length + 2 < STACK_LIMIT) (hgas : 5 ≤ g) :
    Spec fork (At CODE message 0x1d9 stack memory g S ss returnData) (Answer state none) := by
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

/-- An input of another size than 2,352 bytes reverts. -/
theorem revert_size {S : TransactionState} {ss : Substate} {g : Nat}
    (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (hdata : message.calldata.size < 2 ^ 256) (hsize : message.calldata.size ≠ 2352)
    (hgas : 100 ≤ g) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) (Answer state none) := by
  have h : bitwiseXor 2352#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
    fun e => hsize ((xor_size (by decide) hdata).mp e)
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- An input of 2,352 bytes reaches the check. -/
theorem to_check {S : TransactionState} {ss : Substate} {g : Nat}
    (hsize : message.calldata.size = 2352) (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 81 [] .empty (g - 21) S ss returnData) := by
  have h : bitwiseXor 2352#256 (BitVec.ofNat 256 message.calldata.size) = 0 :=
    (xor_size (by decide) (by omega)).mpr hsize
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A check that fails reverts. -/
theorem revert_check {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hreads : TransactionState.ReadsAs S state) (hfork : .shapella ≤ fork)
    (herr : err ≠ 0) (hgas : 100 ≤ g) :
    Spec fork (At CODE message 234 [err] memory g S ss returnData) (Answer state none) := by
  iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at hreads hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that passes reaches the enqueue, as a triple. -/
theorem check_passesH {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (herr : err = 0) (hgas : 100 ≤ g) :
    Hoare fork (At CODE message 234 [err] memory g S ss returnData)
      (At CODE message 238 [] memory (g - 13) S ss returnData) := by
  iterate 2 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A check that passes reaches the enqueue. -/
theorem check_passes {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} {Q : Evm fork Nat → Prop} (herr : err = 0) (hgas : 100 ≤ g)
    (next : Spec fork (At CODE message 238 [] memory (g - 13) S ss returnData) Q) :
    Spec fork (At CODE message 234 [err] memory g S ss returnData) Q :=
  Triple.seq (check_passesH herr hgas) next

/-! ## The request of the EIP -/

/-- The last word of PQ data, read from byte 64 with its low 8 bytes cleared. -/
theorem pq_word (hsize : 88 ≤ message.calldata.size) :
    bitwiseShl 64#256 (bitwiseShr 64#256 (loadWord message.calldata 64 32)) =
      loadWord ((message.calldata.extract 48 88).extract 16 40 ++ zeros 8) 0 32 := by
  have hX : (message.calldata.extract 48 88).extract 16 40 =
      ⟨(bufferRead message.calldata 64 24).toArray⟩ := by
    rw [ByteArray.extract_extract, read_eq_extract (by omega)]
    rfl
  rw [hX]
  have hB : (⟨(bufferRead message.calldata 64 24).toArray⟩ ++ zeros 8 : ByteArray).size = 32 := by
    simp [bufferRead_length, zeros]
  have hr : bufferRead (⟨(bufferRead message.calldata 64 24).toArray⟩ ++ zeros 8 : ByteArray) 0 32
      = bufferRead message.calldata 64 24 ++ List.replicate 8 0 := by
    rw [show (32 : Nat) = _ from hB.symm, bufferRead_zero_size]
    simp [zeros]
  have hs : bufferRead message.calldata 64 32 =
      bufferRead message.calldata 64 24 ++ bufferRead message.calldata 88 8 :=
    bufferRead_add _ _ 24 8
  have h1 := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.calldata 64 24)
  have h2 := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.calldata 88 8)
  have hz : EthLib.Base.ByteOrder.ofBE (List.replicate 8 (0 : UInt8)) = 0 := by decide
  rw [bufferRead_length] at h1 h2
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShl bitwiseShr loadWord
  simp only [BitVec.reduceToNat, Nat.reduceLT, ↓reduceIte]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hr, hs,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length, List.length_replicate, hz,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  generalize EthLib.Base.ByteOrder.ofBE (bufferRead message.calldata 64 24) = a at *
  generalize EthLib.Base.ByteOrder.ofBE (bufferRead message.calldata 88 8) = b at *
  omega

/-- The four words the code stores are those of the EIP. -/
theorem words_builder (hsize : message.calldata.size = 2352) :
    [message.caller.toU256, loadWord message.calldata 0 32, loadWord message.calldata 32 32,
      bitwiseShl 64#256 (bitwiseShr 64#256 (loadWord message.calldata 64 32))] =
    builderWords message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 88) := by
  rw [builderWords, pq_word (by omega)]
  simp only [List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_⟩ <;> refine loadWord_eq_of_extract (by omega) ?_ ?_
  all_goals first
    | (simp only [ByteArray.size_extract, ByteArray.size_append]; omega)
    | (simp only [ByteArray.extract_extract, ByteArray.extract_append_extract, Nat.reduceAdd,
        Nat.min_def, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte])

/-- The data of the log is that of the EIP. -/
theorem log_builder (hsize : message.calldata.size = 2352) :
    logBytes message = builderLog message.caller (message.calldata.extract 0 48)
      (message.calldata.extract 48 88) := by
  rw [logBytes, builderLog, callerBytes, read_eq_extract (by omega), ByteArray.append_assoc,
    ← ByteArray.extract_eq_extract_append_extract 48 (by omega) (by omega)]

/-! ## The call -/

/-! ## Up to the enqueue -/

/-- The EIP's add function of the builder contract on a call. -/
abbrev addOf (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState) :
    Option ((U256 → U256) × ByteArray) :=
  addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller
    message.value message.calldata (storageOf state message.currentTarget)

/-- A running frame at the enqueue, at most 25,801 gas below `gas`, with reads only since `state`.

- Its memory holds the 2,624 bytes of the check.
- Its logs are those of `substate`.
- The add function accepts, with the words that the enqueue stores and its log. -/
def AtEnqueue (verdict : ByteArray → Bool) (message : Message fork) (state : TransactionState)
    (substate : Substate) (gas : Nat) (evm : Evm fork Nat) : Prop :=
  ∃ g S ss rd, At CODE message 238 [] evm.memory g S ss rd evm ∧
    evm.memory.size = 2624 ∧ gas ≤ g + 25801 ∧ state.ReadsMore S ∧ ss.logs = substate.logs ∧
    addOf verdict message state = some (insert [message.caller.toU256,
        loadWord message.calldata 0 32, loadWord message.calldata 32 32,
        bitwiseShl 64#256 (bitwiseShr 64#256 (loadWord message.calldata 64 32))]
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

It reaches the enqueue with at most 25,801 gas spent, with only reads of the state. -/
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
    exact revertOn (by simp only [addOf, addBuilder, hv, false_and, ↓reduceIte])
      (revert_value hcaller hv hfork (by omega))
  by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
  · exact revertOn (by simp only [addOf, addBuilder, hinh, ne_eq, not_true_eq_false, false_and,
      and_false, ↓reduceIte]) (revert_inhibitor hcaller hv hinh hfork (by omega))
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
  -- An input of another size reverts.
  by_cases h2352 : message.calldata.size = 2352
  case neg =>
    exact revertOn (by simp only [addOf, addBuilder, h2352, false_and, and_false, ↓reduceIte])
      (revert_size hreads hfork hdata h2352 (by omega))
  -- The check of the proof of possession.
  refine HoareOn.seq (HoareOn.of_hoare (to_check h2352 (by omega))) ?_
  refine HoareOn.seq (HoareOn.consequence (pop_checkOn (o := 81) (sigAt := 88)
    (verdict := verdict) (gas := g - 21) (substate := ss) (returnData := returnData)
    (state := state.recordStorageRead message.currentTarget (U256.toBeBytes 0))
    relocated_builder
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, BUILDER_POP_DOMAIN])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) hfork hcode hpre hdepth
    (by unfold POP_GAS; omega) (by omega)) (fun _ h => known_of_at_empty h) fun _ h => h) ?_
  -- From each gas and substate after the check.
  refine HoareOn.of_exists
    (R := fun (y : { p : Nat × Substate //
        g - 21 ≤ p.1 + POP_COST ∧ p.2.logs = ss.logs }) evm =>
      Known CODE message (81 + 153)
        [bitwiseOr (bitwiseXor 1#256 (popWord verdict BUILDER_POP_DOMAIN message 88)) 0#256]
        2624 [(0, wordBytes (popWord verdict BUILDER_POP_DOMAIN message 88))] y.1.1
        (((state.recordStorageRead message.currentTarget (U256.toBeBytes 0)).recordAccountRead
          LEANXMSS_VERIFIER_ADDRESS).recordAccountRead message.currentTarget) y.1.2
        (wordBytes (popWord verdict BUILDER_POP_DOMAIN message 88)) evm)
    (fun _ ⟨g', ss', hg, hl, h⟩ => ⟨⟨(g', ss'), hg, hl⟩, h⟩) fun y => ?_
  obtain ⟨hg2, hl2⟩ := y.2
  generalize y.1.1 = g2 at hg2 ⊢
  generalize y.1.2 = ss2 at hl2 ⊢
  unfold POP_COST CALL_COST VERIFIER_GAS at hg2
  have hcall := pop_calldata_builder (domain := BUILDER_POP_DOMAIN) h2352
  by_cases hver : verdict (verifyCalldata (popKey message)
      (wordBytes (popHash BUILDER_POP_DOMAIN message) ++ zeros 8) (popSig message 88)) = true
  · -- The verifier accepts: the frame reaches the enqueue.
    have herr := err_eq_zero.mpr hver
    refine HoareOn.of_hoare fun evm hk => ?_
    obtain ⟨after, reach, hat⟩ := check_passesH (memory := evm.memory) herr (by omega) evm hk.1
    refine ⟨after, reach, .inr ⟨_, _, _, _, by rw [hat.2.2.2.2.2.1]; exact hat,
      by rw [hat.2.2.2.2.2.1]; exact hk.2.1, by omega,
      (hmore.trans (TransactionState.ReadsMore.recordAccountRead _ _)).trans
        (TransactionState.ReadsMore.recordAccountRead _ _), hl2.trans hl, ?_⟩⟩
    rw [hcall] at hver
    simp only [addOf, addBuilder, hv, hinh, h2352, hver, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte]
    rw [words_builder h2352, log_builder h2352]
  · -- The verifier rejects: the call reverts.
    have herr : bitwiseOr (bitwiseXor 1#256 (popWord verdict BUILDER_POP_DOMAIN message 88))
        0#256 ≠ 0 := fun h => hver (err_eq_zero.mp h)
    rw [hcall] at hver
    refine revertOn ?_ fun evm hk => revert_check (memory := evm.memory)
      ((hreads.recordAccountRead _).recordAccountRead _) hfork herr (by omega) evm hk.1
    simp only [addOf, addBuilder, hver, Bool.false_eq_true, and_false, ↓reduceIte]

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
    -- Enough gas for the slowest path, a request the verifier accepts.
    -- The five storage writes cost at most 4 * 22,100 + 25,000 = 113,400 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the size check, 21;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the jump, 13;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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
  rintro evm (⟨hstop, hans, hadd⟩ | ⟨g, S, ss, rd, hat, hmem, hg, hmore, hl, hadd⟩)
  · exact ⟨evm, .refl _, hstop, by rw [show addBuilder _ _ _ _ _ _ = _ from hadd]; exact hans⟩
  obtain ⟨fin, reach, hstop, h1, h2, h3, h4, h5, -⟩ := tail (g := g) (S := S) (ss := ss)
    (returnData := rd) hfork hstatic (by rw [hmore.rest]; exact hacc) hmem (by omega) evm hat
  refine ⟨fin, reach, hstop, ?_⟩
  rw [show addBuilder _ _ _ _ _ _ = _ from hadd]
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
    -- Enough gas for the slowest path, a request the verifier accepts.
    -- The five storage writes cost at most 4 * 22,100 + 25,000 = 113,400 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the size check, 21;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the jump, 13;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecOn fork (VerifiesUpToGas verdict) VerifierMessage
      (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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
  generalize addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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
    -- Enough gas for the slowest path, a request the verifier accepts.
    -- The five storage writes cost at most 4 * 22,100 + 25,000 = 113,400 times the scale.
    -- Each write costs at most 22,100, and the last one needs 25,000 left, by EthLib's rule.
    -- The rest is under 30,000:
    -- - the head with its cold SLOAD, 2,157;
    -- - the size check, 21;
    -- - the check with the cold call and the verifier, 23,567;
    -- - the jump, 13;
    -- - the enqueue without its writes, with its SLOAD, memory and LOG0, at most 4,000.
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256) :
    SpecUnder fork (Verifies verdict) (At CODE message 0 [] .empty gas state substate returnData)
      fun evm =>
        match addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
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

end PqRegistrationsFv.Builder
