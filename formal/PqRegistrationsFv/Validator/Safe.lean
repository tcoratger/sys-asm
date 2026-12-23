module

public import PqRegistrationsFv.Validator.Add
public import PqRegistrationsFv.WritesG
public import PqRegistrationsFv.ProofOfPossessionAnyMeter

/-!
# The add path of the validator contract, over steps monotone in gas

- The segments of the add path run over steps monotone in gas, from any gas that they need.
- Each ends with an error and no output, a stuck frame, GAS before the call, or the enqueue.
-/

@[expose] public section

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage
  storageOf_recordStorageRead)
open EthLib.Execution.Blocks.RequestQueue (setSlot setSlot_congr)
open PqRegistrationsFv.Input (ofNat_eq_ofNat xor_size loadWord_eq_of_extract callerBytes)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The segments over steps monotone in gas -/

/-- PUSH0, PUSH0 and REVERT at the revert label end with an error and no output, from any memory. -/
theorem revert_atG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {stack : List U256} (hfork : .shapella ≤ fork) (hstack : stack.length + 2 < STACK_LIMIT)
    (hgas : 5 ≤ g) :
    SpecG fork (At CODE message 0x21f stack memory g S ss returnData) QuietFail := by
  evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.seq (push0G hfork
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by omega)) ?_
  refine Triple.seq (push0G hfork
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine (revertG (start := 0) (size := 0) (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)).consequence (fun _ h => h) ?_
  rintro _ ⟨-, herr, hout, -⟩
  refine ⟨by rw [herr]; simp, ?_⟩
  rw [hout]
  simp [memoryReadBytes]

/-- A call from another address with some value ends with an error and no output. -/
theorem revert_valueG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value ≠ 0)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      QuietFail := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 8 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A call from another address with no value ends with an error while the queue is disabled.

Its output is empty. -/
theorem revert_inhibitorG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value = 0)
    (hinh : storageOf state message.currentTarget 0 = INHIBITOR) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      QuietFail := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sloadG (Nat.le_trans (by decide) hfork)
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
  iterate 4 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A call from another address with no value, while the queue is enabled, reaches byte 72. -/
theorem headG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value = 0)
    (hinh : storageOf state message.currentTarget 0 ≠ INHIBITOR) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      ∃ g ss, ss.logs = substate.logs ∧
        At CODE message 72 [] .empty g
          (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData evm := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 9 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  have hp := EthLib.Execution.Blocks.SystemContract.sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sloadG (Nat.le_trans (by decide) hfork)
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
  iterate 4 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun evm h => ⟨_, _, ?_, h⟩
  rfl

/-- The word that the size check compares with 2,394. -/
abbrev isReg (message : Message fork) : U256 :=
  equal 2394#256 (BitVec.ofNat 256 message.calldata.size)

/-- The word that the size check compares with 128: zero exactly at 128 bytes. -/
abbrev isCons (message : Message fork) : U256 :=
  bitwiseXor 128#256 (BitVec.ofNat 256 message.calldata.size)

/-- An input of neither 2,394 nor 128 bytes ends with an error and no output. -/
theorem revert_sizeG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (h1 : isReg message = 0) (h2 : isCons message ≠ 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 72 [] .empty g S ss returnData) QuietFail := by
  iterate 10 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A consolidation whose PQ data does not start with 32 zero bytes ends with an error.

Its output is empty. -/
theorem revert_consolidationG {S : TransactionState} {ss : Substate} {g : Nat}
    (hfork : .shapella ≤ fork) (h1 : isReg message = 0) (h2 : isCons message = 0)
    (hword : loadWord message.calldata 48 32 ≠ 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 72 [] .empty g S ss returnData) QuietFail := by
  iterate 14 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A consolidation whose PQ data starts with 32 zero bytes reaches the enqueue with no sweep. -/
theorem to_enqueueG {S : TransactionState} {ss : Substate} {g : Nat}
    (hfork : .shapella ≤ fork) (h1 : isReg message = 0) (h2 : isCons message = 0)
    (hword : loadWord message.calldata 48 32 = 0) (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 275 [0] .empty (g - 74) S ss returnData) := by
  iterate 17 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A registration whose PQ data does not start with 32 zero bytes reaches the check. -/
theorem to_checkG {S : TransactionState} {ss : Substate} {g : Nat}
    (h1 : isReg message ≠ 0) (hword : loadWord message.calldata 48 32 ≠ 0) (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 109 [] .empty (g - 44) S ss returnData) := by
  have h2 : isZero (loadWord message.calldata 48 32) = 0 := ite_eq_right hword
  iterate 11 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A registration whose PQ data starts with 32 zero bytes ends with an error and no output. -/
theorem revert_registrationG {S : TransactionState} {ss : Substate} {g : Nat}
    (hfork : .shapella ≤ fork) (h1 : isReg message ≠ 0)
    (hword : loadWord message.calldata 48 32 = 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 72 [] .empty g S ss returnData) QuietFail := by
  have h2 : isZero (loadWord message.calldata 48 32) ≠ 0 := by
    rw [hword]
    decide
  iterate 11 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that fails ends with an error and no output. -/
theorem revert_checkG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hfork : .shapella ≤ fork) (herr : err ≠ 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 262 [err] memory g S ss returnData) QuietFail := by
  iterate 2 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that passes reads the sweep threshold and reaches the enqueue. -/
theorem check_passesG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hfork : .shapella ≤ fork) (herr : err = 0) (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 262 [err] memory g S ss returnData)
      (At CODE message 275
        [bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))] memory
        (g - 31) S ss returnData) := by
  iterate 8 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-! ## The enqueue over steps monotone in gas -/

/-- From memory of 0 or 2,624 bytes, the caller and the input reach memory before the log. -/
theorem log_memoryG {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256}
    (hs : s = 0 ∨ s = 2624) (hfork : .shapella ≤ fork) (hgas : 100 ≤ g) :
    HoareG fork (Known CODE message 323 [t] s [] g S ss returnData)
      fun evm => ∃ s' c, 150 ≤ s' ∧ c ≤ 100 ∧
        Known CODE message 338 [0, 150#256, t] s' [(0, logBytes message)] (g - c) S ss returnData
          evm := by
  rcases hs with rfl | rfl
  · iterate 4 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (mstore_knownG (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by pop_mem; omega)) ?_
    pop_mem
    iterate 3 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (calldatacopy_knownG (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by pop_mem; omega)) ?_
    pop_mem
    evm_tidyK
    iterate 2 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.of_imp fun evm hk => ⟨_, _, by decide, ?_, hk.readFacts (start := 0)
      (length := 150) (by pop_read) |>.mono fun f hf => by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
    decide
  · iterate 8 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.seq (calldatacopy_known_of_fitG (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by decide) (by pop_mem; omega)) ?_
    pop_mem
    iterate 2 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.of_imp fun evm hk => ⟨_, _, by decide, ?_, hk.readFacts (start := 0)
      (length := 150) (by pop_read) |>.mono fun f hf => by
        rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
    decide

/-- LOG0 appends a log of the 150 bytes at the start of memory. -/
theorem log_atG {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256} {bytes : ByteArray}
    {facts : List (Nat × ByteArray)} (hb : bytes.size = 150) (hs : 150 ≤ s)
    (hstatic : message.isStatic = false) (hgas : 1575 ≤ g) :
    HoareG fork (Known CODE message 338 [0, 150#256, t] s ((0, bytes) :: facts) g S ss returnData)
      fun evm => ∃ ss' M, ss'.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := bytes } ∧
        At CODE message 339 [t] M (g - 1575) S ss' returnData evm := by
  rintro evm ⟨hat, hsize, -, hall⟩
  have hle : extendMemory evm.memory.size [((0 : U256), 150#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hsize]; simp only [BitVec.reduceToNat]; omega)
  obtain ⟨after, hreach, hat'⟩ := logG (n := 0) (words := []) (rest := [t]) rfl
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

/-- What the enqueue leaves when it stops: no output, the five words and the tail, and the log.

It keeps the words of storage before the transaction. -/
abbrev TailPost (S : TransactionState) (ss : Substate) (sw : U256) (z : Evm fork Nat) : Prop :=
  message.isStatic = false ∧ z.error = none ∧ z.output = .empty ∧
    WritesStorage message.currentTarget
      (insert [bitwiseOr message.caller.toU256 sw, loadWord message.calldata 0 32,
        loadWord message.calldata 32 32, loadWord message.calldata 64 32,
        loadWord message.calldata 96 32] (storageOf S message.currentTarget)) S z.state ∧
    z.substate.logs = ss.logs.push
      { address := message.currentTarget, topics := [], data := logBytes message } ∧
    z.state.getStorageOriginal = S.getStorageOriginal

/-- The enqueue stores the five words, logs the request, moves the tail and stops.

In a static frame, or with no account at the contract, it is stuck at its first write. -/
theorem tailG {S : TransactionState} {ss : Substate} {memory : ByteArray} {g : Nat} {sw : U256}
    (hfork : .shapella ≤ fork) (hmem : memory.size = 0 ∨ memory.size = 2624)
    (hgas : 135500 * storageGasScale fork + 4000 ≤ g) :
    HoareG fork (At CODE message 275 [sw] memory g S ss returnData) fun z =>
      (z.running = false ∧ TailPost (message := message) S ss sw z) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 9 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun hstatic S1 hw1 ho1 hacc1 g1 ss1 hg1 hl1 => ?_
  iterate 6 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S2 hw2 ho2 hacc2 g2 ss2 hg2 hl2 => ?_
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S3 hw3 ho3 hacc3 g3 ss3 hg3 hl3 => ?_
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S4 hw4 ho4 hacc4 g4 ss4 hg4 hl4 => ?_
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S5 hw5 ho5 hacc5 g5 ss5 hg5 hl5 => ?_
  -- The log, from memory of either size.
  refine Triple.seq (Triple.consequence (log_memoryG (message := message) (S := S5) (ss := ss5)
      (g := g5) (t := storageOf S message.currentTarget 3#256) (returnData := returnData)
      (s := memory.size) hmem hfork (by omega))
    (fun evm hat => ⟨hat.2.2.2.2.2.1 ▸ hat, by rw [hat.2.2.2.2.2.1],
      by rcases hmem with h | h <;> rw [h], fun _ hf => by cases hf⟩) fun _ h => h) ?_
  refine Triple.exists_pre fun s' => Triple.exists_pre fun c => Triple.pure_pre fun hs' =>
    Triple.pure_pre fun hc => Triple.seq (log_atG size_logBytes
      hs' hstatic (by omega)) ?_
  refine Triple.exists_pre fun ss6 => Triple.exists_pre fun M => Triple.pure_pre fun hl6 => ?_
  iterate 3 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S6 hw6 ho6 hacc6 g6 ss7 hg6 hl7 => ?_
  show HoareG fork (At CODE message 345 _ _ _ _ _ _) _
  refine (stopG (code := CODE) (pc := 345) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) |> Triple.consequence) (fun _ h => h) ?_
  rintro evm ⟨hrun, -, herr, hout, -, hst, hss⟩
  refine .inl ⟨hrun, hstatic, by simpa using herr, hout, ?_, ?_, ?_⟩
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

/-! ## The paths of a call, over steps monotone in gas -/

/-- The head: an error with no output, or byte 72 with no value while the queue is enabled. -/
theorem headAnyG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) fun z =>
      (z.running = false ∧ QuietFail z) ∨ Stuck z ∨
        (message.value = 0 ∧ storageOf state message.currentTarget 0 ≠ INHIBITOR ∧
          ∃ g ss, ss.logs = substate.logs ∧
            At CODE message 72 [] .empty g
              (state.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss returnData
              z) := by
  by_cases hv : message.value = 0
  · by_cases hinh : storageOf state message.currentTarget 0 = INHIBITOR
    · exact Triple.consequence (revert_inhibitorG hcaller hv hinh hfork hgas) (fun _ h => h)
        fun _ h => .inl h
    · exact Triple.consequence (headG hcaller hv hinh hfork hgas) (fun _ h => h)
        fun _ h => .inr (.inr ⟨hv, hinh, h⟩)
  · exact Triple.consequence (revert_valueG hcaller hv hfork (by omega)) (fun _ h => h)
      fun _ h => .inl h

/-- The checks of the size and the PQ data: an error with no output, the check, or the enqueue. -/
theorem dispatchG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 72 [] .empty g S ss returnData) fun z =>
      (z.running = false ∧ QuietFail z) ∨ Stuck z ∨
        ((isReg message ≠ 0 ∧ loadWord message.calldata 48 32 ≠ 0 ∧
            ∃ g', At CODE message 109 [] .empty g' S ss returnData z) ∨
          (isReg message = 0 ∧ isCons message = 0 ∧ loadWord message.calldata 48 32 = 0 ∧
            ∃ g', At CODE message 275 [0] .empty g' S ss returnData z)) := by
  by_cases h1 : isReg message = 0
  · by_cases h2 : isCons message = 0
    · by_cases hw : loadWord message.calldata 48 32 = 0
      · exact Triple.consequence (to_enqueueG hfork h1 h2 hw hgas) (fun _ h => h)
          fun _ h => .inr (.inr (.inr ⟨h1, h2, hw, _, h⟩))
      · exact Triple.consequence (revert_consolidationG hfork h1 h2 hw hgas) (fun _ h => h)
          fun _ h => .inl h
    · exact Triple.consequence (revert_sizeG hfork h1 h2 hgas) (fun _ h => h) fun _ h => .inl h
  · by_cases hw : loadWord message.calldata 48 32 = 0
    · exact Triple.consequence (revert_registrationG hfork h1 hw hgas) (fun _ h => h)
        fun _ h => .inl h
    · exact Triple.consequence (to_checkG h1 hw hgas) (fun _ h => h)
        fun _ h => .inr (.inr (.inl ⟨h1, hw, _, h⟩))

/-- The check up to GAS: the hash, the head of the calldata and the signature in memory. -/
theorem to_callG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (hgas : 700 ≤ g) :
    HoareG fork (At CODE message 109 [] .empty g S ss returnData)
      (Known CODE message (109 + 139) preCallStack 2592
        [(0, callBytes (popKey message) (popHash VALIDATOR_POP_DOMAIN message)
          (popSig message 130))] (g - 134 - 92 - 460) S ss returnData) := by
  refine Triple.seq (Triple.consequence (pop_hashG (o := 109) relocated_validator
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, VALIDATOR_POP_DOMAIN]) hfork (by omega))
    (fun _ h => known_of_at_empty h) fun _ h => h) ?_
  refine Triple.seq (pop_headG relocated_validator hfork (by omega)) ?_
  exact pop_sigG relocated_validator (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide)
    hfork (by omega)

/-- The sweep threshold that a registration stores: the top two bytes of the word at byte 128. -/
abbrev sweepWord (message : Message fork) : U256 :=
  bitwiseShl 240#256 (bitwiseShr 240#256 (loadWord message.calldata 128 32))

/-- After the call: the error word, then the enqueue when it is zero, or an error with no output. -/
theorem suffixG {S : TransactionState} {ss : Substate} {g : Nat} {f w : U256} {rd : ByteArray}
    (hfork : .shapella ≤ fork) (hgas : 135500 * storageGasScale fork + 4100 ≤ g) :
    HoareG fork (Known CODE message (109 + 141) [f] 2624 [(0, wordBytes w)] g S ss rd) fun z =>
      (z.running = false ∧ (QuietFail z ∨ errWord f rd w = 0 ∧
        TailPost (message := message) S ss (sweepWord message) z)) ∨ Stuck z := by
  refine Triple.seq (pop_answerG relocated_validator hfork (by omega)) ?_
  intro evm hk
  by_cases herr : errWord f rd w = 0
  · refine Triple.seq (check_passesG (memory := evm.memory) hfork herr (by omega))
      (Triple.consequence (tailG hfork (Or.inr hk.2.1) (by omega)) (fun _ h => h) ?_) evm hk.1
    rintro z (⟨hr, hz⟩ | hz)
    · exact .inl ⟨hr, .inr ⟨herr, hz⟩⟩
    · exact .inr hz
  · refine Triple.consequence (revert_checkG (memory := evm.memory) hfork herr (by omega))
      (fun _ h => h) ?_ evm hk.1
    rintro z ⟨hr, hz⟩
    exact .inl ⟨hr, .inl hz⟩

end PqRegistrationsFv.Validator
