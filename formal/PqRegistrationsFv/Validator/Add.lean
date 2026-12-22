module

public import PqRegistrationsFv.ProofOfPossession
public import PqRegistrationsFv.Spec
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# A call that adds a request to the validator queue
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

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The data of the log: the caller, then the first 130 bytes of input. -/
abbrev logBytes (message : Message fork) : ByteArray :=
  memoryReadBytes (wordBytes (bitwiseShl 96#256 message.caller.toU256)) 0 20 ++
    ⟨(bufferRead message.calldata 0 130).toArray⟩

theorem size_logBytes : (logBytes message).size = 150 := by
  simp only [logBytes, ByteArray.size_append]
  rw [size_memoryReadBytes (by rw [size_wordBytes]; decide)]
  simp [bufferRead_length]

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
        g ≤ evm.gas + (135500 * storageGasScale fork + 4000) := by
  have hscale := one_le_storageGasScale fork
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc (by omega)
    fun S1 hw1 hacc1 g1 ss1 hg1 hl1 => ?_
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc1 (by omega)
    fun S2 hw2 hacc2 g2 ss2 hg2 hl2 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc2 (by omega)
    fun S3 hw3 hacc3 g3 ss3 hg3 hl3 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc3 (by omega)
    fun S4 hw4 hacc4 g4 ss4 hg4 hl4 => ?_
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc4 (by omega)
    fun S5 hw5 hacc5 g5 ss5 hg5 hl5 => ?_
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
  refine sstore_then (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) hstatic hacc5 (by omega)
    fun S6 hw6 hacc6 g6 ss7 hg6 hl7 => ?_
  refine Spec.consequence (stop (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, hgas', hst, hss⟩
  refine ⟨by simpa using herr, hout, ?_, ?_, by omega⟩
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
      ∃ g ss, gas ≤ g + 2200 ∧ ss.logs = substate.logs ∧
        At CODE message 72 [] .empty g
          (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData evm := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (decide (U256.toBeBytes 0 ∉
    substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) rfl
    (by omega)) ?_
  generalize (if decide (U256.toBeBytes 0 ∉
    substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100) = price at hp ⊢
  have hne : equal
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256
      (state.getStorage message.currentTarget (U256.toBeBytes 0)) = 0 :=
    ite_eq_right fun e => hinh (show state.getStorage _ _ = INHIBITOR from
      e.symm.trans (by decide))
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun evm h => ⟨_, _, ?_, ?_, h⟩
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
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (decide (U256.toBeBytes 0 ∉
    substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) rfl
    (by omega)) ?_
  generalize (if decide (U256.toBeBytes 0 ∉
    substate.accessedStorageKeys.getD message.currentTarget ∅) then 2100 else 100) = price at hp ⊢
  have hne : equal
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256
      (state.getStorage message.currentTarget (U256.toBeBytes 0)) ≠ 0 := by
    rw [show state.getStorage message.currentTarget (U256.toBeBytes 0) = INHIBITOR from hinh]
    decide
  iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_at ((TransactionState.ReadsAs.refl _).recordStorageRead _ _) hfork
    (by simp [STACK_LIMIT]) (by omega)

/-- Two words of numbers below `2^256` are equal exactly when the numbers are. -/
theorem ofNat_eq_ofNat {k n : Nat} (hk : k < 2 ^ 256) (hn : n < 2 ^ 256) :
    BitVec.ofNat 256 k = BitVec.ofNat 256 n ↔ k = n := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simpa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] using this
  · rintro rfl
    rfl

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

/-- The XOR of the size of the input with a number below `2^256` is zero exactly at it. -/
theorem xor_size {k : Nat} (hk : k < 2 ^ 256) (hdata : message.calldata.size < 2 ^ 256) :
    bitwiseXor (BitVec.ofNat 256 k) (BitVec.ofNat 256 message.calldata.size) = 0 ↔
      message.calldata.size = k := by
  unfold bitwiseXor
  rw [show (0 : U256) = 0#256 from rfl, BitVec.xor_eq_zero_iff, ofNat_eq_ofNat hk hdata, eq_comm]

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

/-- A consolidation whose PQ data starts with 32 zero bytes reaches the enqueue with no sweep. -/
theorem to_enqueue {S : TransactionState} {ss : Substate} {g : Nat} {Q : Evm fork Nat → Prop}
    (hfork : .shapella ≤ fork)
    (hsize : message.calldata.size = 128) (hword : loadWord message.calldata 48 32 = 0)
    (hgas : 100 ≤ g)
    (next : Spec fork (At CODE message 275 [0] .empty (g - 74) S ss returnData) Q) :
    Spec fork (At CODE message 72 [] .empty g S ss returnData) Q := by
  have hdata : message.calldata.size < 2 ^ 256 := by omega
  have h1 := (equal_size (k := 2394) (by decide) hdata).mpr (by omega)
  have h2 := (xor_size (k := 128) (by decide) hdata).mpr hsize
  iterate 17 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact next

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

/-- A check that passes reads the sweep threshold and reaches the enqueue. -/
theorem check_passes {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} {Q : Evm fork Nat → Prop} (hfork : .shapella ≤ fork) (herr : err = 0)
    (hgas : 100 ≤ g)
    (next : Spec fork (At CODE message 275
      [bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))] memory
      (g - 31) S ss returnData) Q) :
    Spec fork (At CODE message 262 [err] memory g S ss returnData) Q := by
  iterate 8 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact next

end PqRegistrationsFv.Validator
