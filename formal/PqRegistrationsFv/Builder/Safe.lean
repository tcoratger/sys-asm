module

public import PqRegistrationsFv.Builder.Add
public import PqRegistrationsFv.WritesG
public import PqRegistrationsFv.ProofOfPossessionAnyMeter

/-!
# A call of the builder contract with any gas

- The segments of the add path run over steps monotone in gas, so a run with less gas follows them.
- GAS and the call to the verifier run on the frame itself.
- A call that ends with no error is one that the EIP accepts, with its writes and its log.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage
  storageOf_recordStorageRead)
open EthLib.Execution.Blocks.RequestQueue (setSlot setSlot_congr)
open PqRegistrationsFv.Input (xor_size loadWord_eq_of_extract callerBytes)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The segments over steps monotone in gas -/

/-- PUSH0, PUSH0 and REVERT at the revert label end with an error, from any memory. -/
theorem revert_atG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {stack : List U256} (hfork : .shapella ≤ fork) (hstack : stack.length + 2 < STACK_LIMIT)
    (hgas : 5 ≤ g) :
    SpecG fork (At CODE message 0x1d9 stack memory g S ss returnData) fun z => z.error ≠ none := by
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
  rintro _ ⟨-, herr, -⟩
  rw [herr]
  simp

/-- A call from another address with some value ends with an error. -/
theorem revert_valueG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value ≠ 0)
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      fun z => z.error ≠ none := by
  have hc' := EthLib.Execution.Blocks.SystemContract.equal_SYSTEM_ADDRESS_of_ne hcaller
  iterate 8 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A call from another address with no value ends with an error while the queue is disabled. -/
theorem revert_inhibitorG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hvalue : message.value = 0)
    (hinh : storageOf state message.currentTarget 0 = INHIBITOR) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate returnData)
      fun z => z.error ≠ none := by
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

/-- The word that the size check compares with 2,352: zero exactly at 2,352 bytes. -/
abbrev isReq (message : Message fork) : U256 :=
  bitwiseXor 2352#256 (BitVec.ofNat 256 message.calldata.size)

/-- An input of another size than 2,352 bytes ends with an error. -/
theorem revert_sizeG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (h : isReq message ≠ 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 72 [] .empty g S ss returnData) fun z => z.error ≠ none := by
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- An input of 2,352 bytes reaches the check. -/
theorem to_checkG {S : TransactionState} {ss : Substate} {g : Nat} (h : isReq message = 0)
    (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 72 [] .empty g S ss returnData)
      (At CODE message 81 [] .empty (g - 21) S ss returnData) := by
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- A check that fails ends with an error. -/
theorem revert_checkG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (hfork : .shapella ≤ fork) (herr : err ≠ 0) (hgas : 100 ≤ g) :
    SpecG fork (At CODE message 234 [err] memory g S ss returnData) fun z => z.error ≠ none := by
  iterate 2 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact revert_atG hfork (by simp [STACK_LIMIT]) (by omega)

/-- A check that passes reaches the enqueue. -/
theorem check_passesG {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {err : U256} (herr : err = 0) (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 234 [err] memory g S ss returnData)
      (At CODE message 238 [] memory (g - 13) S ss returnData) := by
  iterate 2 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-! ## The enqueue over steps monotone in gas -/

/-- From the memory of the check, the caller and the input reach memory before the log. -/
theorem log_memoryG {S : TransactionState} {ss : Substate} {g : Nat} {t : U256}
    (hfork : .shapella ≤ fork) (hgas : 100 ≤ g) :
    HoareG fork (Known CODE message 280 [t] 2624 [] g S ss returnData)
      fun evm => ∃ c, c ≤ 100 ∧
        Known CODE message 295 [0, 108#256, t] 2624 [(0, logBytes message)] (g - c) S ss
          returnData evm := by
  iterate 8 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.seq (calldatacopy_known_of_fitG (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide) (by decide) (by pop_mem; omega)) ?_
  pop_mem
  iterate 2 evm_stepKG [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun evm hk => ⟨_, ?_, hk.readFacts (start := 0)
    (length := 108) (by pop_read) |>.mono fun f hf => by
      rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩
  decide

/-- LOG0 appends a log of the 108 bytes at the start of memory. -/
theorem log_atG {S : TransactionState} {ss : Substate} {g s : Nat} {t : U256} {bytes : ByteArray}
    {facts : List (Nat × ByteArray)} (hb : bytes.size = 108) (hs : 108 ≤ s)
    (hstatic : message.isStatic = false) (hgas : 1239 ≤ g) :
    HoareG fork (Known CODE message 295 [0, 108#256, t] s ((0, bytes) :: facts) g S ss returnData)
      fun evm => ∃ ss' M, ss'.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := bytes } ∧
        At CODE message 296 [t] M (g - 1239) S ss' returnData evm := by
  rintro evm ⟨hat, hsize, -, hall⟩
  have hle : extendMemory evm.memory.size [((0 : U256), 108#256)] = ⟨0, 0⟩ :=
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

/-- What the enqueue leaves when it stops: no output, the four words and the tail, and the log. -/
abbrev TailPost (S : TransactionState) (ss : Substate) (z : Evm fork Nat) : Prop :=
  message.isStatic = false ∧ z.error = none ∧ z.output = .empty ∧
    WritesStorage message.currentTarget
      (insert [message.caller.toU256, loadWord message.calldata 0 32,
        loadWord message.calldata 32 32,
        bitwiseShl 64#256 (bitwiseShr 64#256 (loadWord message.calldata 64 32))]
        (storageOf S message.currentTarget)) S z.state ∧
    z.substate.logs = ss.logs.push
      { address := message.currentTarget, topics := [], data := logBytes message }

/-- The enqueue stores the four words, logs the request, moves the tail and stops.

In a static frame, or with no account at the contract, it is stuck at its first write. -/
theorem tailG {S : TransactionState} {ss : Substate} {memory : ByteArray} {g : Nat}
    (hfork : .shapella ≤ fork) (hmem : memory.size = 2624)
    (hgas : 113400 * storageGasScale fork + 4000 ≤ g) :
    HoareG fork (At CODE message 238 [] memory g S ss returnData) fun z =>
      (z.running = false ∧ TailPost (message := message) S ss z) ∨ Stuck z := by
  have hscale := one_le_storageGasScale fork
  evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sload_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega) fun g0 ss0 hg0 hl0 => ?_
  iterate 7 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun hstatic S1 hw1 hacc1 g1 ss1 hg1 hl1 => ?_
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S2 hw2 hacc2 g2 ss2 hg2 hl2 => ?_
  iterate 5 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S3 hw3 hacc3 g3 ss3 hg3 hl3 => ?_
  iterate 9 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S4 hw4 hacc4 g4 ss4 hg4 hl4 => ?_
  -- The log, from the memory of the check.
  refine Triple.seq (Triple.consequence (log_memoryG (message := message) (S := S4) (ss := ss4)
      (g := g4) (t := storageOf S message.currentTarget 3#256) (returnData := returnData)
      hfork (by omega))
    (fun evm hat => ⟨hat.2.2.2.2.2.1 ▸ hat, by rw [hat.2.2.2.2.2.1, hmem],
      by decide, fun _ hf => by cases hf⟩) fun _ h => h) ?_
  refine Triple.exists_pre fun c => Triple.pure_pre fun hc => Triple.seq (log_atG size_logBytes
      (by decide) hstatic (by omega)) ?_
  refine Triple.exists_pre fun ss5 => Triple.exists_pre fun M => Triple.pure_pre fun hl5 => ?_
  iterate 3 evm_stepG [CODE, CODE_NUMBER, CODE_SIZE]
  refine sstore_thenG (Nat.le_trans (by decide) hfork) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by omega)
    fun _ S5 hw5 hacc5 g5 ss6 hg5 hl6 => ?_
  show HoareG fork (At CODE message 302 _ _ _ _ _ _) _
  refine (stopG (code := CODE) (pc := 302) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) |> Triple.consequence) (fun _ h => h) ?_
  rintro evm ⟨hrun, -, herr, hout, -, hst, hss⟩
  refine .inl ⟨hrun, hstatic, by simpa using herr, hout, ?_, ?_⟩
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

/-! ## The paths of a call, over steps monotone in gas -/

/-- The head: an error, or byte 72 with no value while the queue is enabled. -/
theorem headAnyG (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hfork : .shapella ≤ fork)
    (hgas : 2200 ≤ gas) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) fun z =>
      (z.running = false ∧ z.error ≠ none) ∨ Stuck z ∨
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

/-- The check of the size: an error, or the check. -/
theorem dispatchG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (hgas : 100 ≤ g) :
    HoareG fork (At CODE message 72 [] .empty g S ss returnData) fun z =>
      (z.running = false ∧ z.error ≠ none) ∨ Stuck z ∨
        (isReq message = 0 ∧ ∃ g', At CODE message 81 [] .empty g' S ss returnData z) := by
  by_cases h : isReq message = 0
  · exact Triple.consequence (to_checkG h hgas) (fun _ h => h)
      fun _ hz => .inr (.inr ⟨h, _, hz⟩)
  · exact Triple.consequence (revert_sizeG hfork h hgas) (fun _ h => h) fun _ h => .inl h

/-- The check up to GAS: the hash, the head of the calldata and the signature in memory. -/
theorem to_callG {S : TransactionState} {ss : Substate} {g : Nat} (hfork : .shapella ≤ fork)
    (hgas : 700 ≤ g) :
    HoareG fork (At CODE message 81 [] .empty g S ss returnData)
      (Known CODE message (81 + 139) preCallStack 2592
        [(0, callBytes (popKey message) (popHash BUILDER_POP_DOMAIN message)
          (popSig message 88))] (g - 134 - 92 - 460) S ss returnData) := by
  refine Triple.seq (Triple.consequence (pop_hashG (o := 81) relocated_builder
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE, BUILDER_POP_DOMAIN]) hfork (by omega))
    (fun _ h => known_of_at_empty h) fun _ h => h) ?_
  refine Triple.seq (pop_headG relocated_builder hfork (by omega)) ?_
  exact pop_sigG relocated_builder (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by decide)
    hfork (by omega)

/-- After the call: the error word, then the enqueue when it is zero, or an error. -/
theorem suffixG {S : TransactionState} {ss : Substate} {g : Nat} {f w : U256} {rd : ByteArray}
    (hfork : .shapella ≤ fork) (hgas : 113400 * storageGasScale fork + 4100 ≤ g) :
    HoareG fork (Known CODE message (81 + 141) [f] 2624 [(0, wordBytes w)] g S ss rd) fun z =>
      (z.running = false ∧ (z.error = none → errWord f rd w = 0 ∧
        TailPost (message := message) S ss z)) ∨ Stuck z := by
  refine Triple.seq (pop_answerG relocated_builder hfork (by omega)) ?_
  intro evm hk
  by_cases herr : errWord f rd w = 0
  · refine Triple.seq (check_passesG (memory := evm.memory) herr (by omega))
      (Triple.consequence (tailG hfork hk.2.1 (by omega)) (fun _ h => h) ?_) evm hk.1
    rintro z (⟨hr, hz⟩ | hz)
    · exact .inl ⟨hr, fun _ => ⟨herr, hz⟩⟩
    · exact .inr hz
  · refine Triple.consequence (revert_checkG (memory := evm.memory) hfork herr (by omega))
      (fun _ h => h) ?_ evm hk.1
    rintro z ⟨hr, hz⟩
    exact .inl ⟨hr, fun h => absurd h hz⟩

/-! ## The run of the frame with any gas -/

/-- The path of a run with no error, from a frame of the contract with any gas.

The run passes the value, the inhibitor and the size, then reaches GAS before the call with the
calldata of the check in memory. -/
theorem frame_paths {S : TransactionState} {ss : Substate} {g bound : Nat}
    {runChild : MessageRunner fork Nat bound} {s : Evm fork Nat}
    {within : GasMeter.gasHeld g ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild (startFrame message S ss g)
      within = .ok s)
    (hok : s.error = none) :
    message.value = 0 ∧ storageOf S message.currentTarget 0 ≠ INHIBITOR ∧ isReq message = 0 ∧
      ∃ ss1 : Substate, ss1.logs = ss.logs ∧
        ∃ m g', Known CODE message (81 + 139) preCallStack 2592
          [(0, callBytes (popKey message) (popHash BUILDER_POP_DOMAIN message)
            (popSig message 88))] g'
          (S.recordStorageRead message.currentTarget (U256.toBeBytes 0)) ss1 .empty m ∧
        ∃ within' : GasMeter.gasHeld m.gas ≤ bound,
          runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨K, hK⟩ : ∃ K, K = 113400 * storageGasScale fork + 30000 := ⟨_, rfl⟩
  obtain ⟨m1, ⟨hv, hinh, g1, ss1, hl1, hat1⟩, w1, hs1⟩ :=
    low_next (k := K) (headAnyG hcaller hfork (by omega))
      ((at_startFrame_nat hcode S ss g).addGas _) within hs hok
  obtain ⟨m2, ⟨h1, g2, hat2⟩, w2, hs2⟩ := low_next (k := K) (dispatchG hfork (by omega))
    ((At.of_addGas hat1).addGas _) w1 hs1 hok
  obtain ⟨m3, hk3, w3, hs3⟩ := low_next (k := K) (Triple.consequence (to_callG hfork (by omega))
    (fun _ h => h) fun _ h => .inr (.inr h)) ((At.of_addGas hat2).addGas _) w2 hs2 hok
  exact ⟨hv, hinh, h1, ss1, hl1, m3, _, Known.of_addGas hk3, w3, hs3⟩

/-- A run with no error, from a frame of the contract with any gas, is in a frame that may write.
-/
theorem frame_static {S : TransactionState} {ss : Substate} {g bound : Nat}
    {runChild : MessageRunner fork Nat bound} {s : Evm fork Nat}
    {within : GasMeter.gasHeld g ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild (startFrame message S ss g)
      within = .ok s)
    (hok : s.error = none) :
    message.isStatic = false := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨-, -, -, ss1, -, m, g', hk, w', hs'⟩ := frame_paths hfork hcode hcaller hs hok
  obtain ⟨m2, ⟨f, w, g2, S2, ss2, rd2, hk2⟩, w2, hs2⟩ :=
    pop_call_any relocated_builder hfork hk w' hs' hok
  rcases low_step (k := 113400 * storageGasScale fork + 4100) (R := fun _ => False)
    (Triple.consequence (suffixG (g := g2 + (113400 * storageGasScale fork + 4100)) hfork
      (by omega)) (fun _ h => h) fun _ h => h.imp id .inl)
    (Known.addGas hk2 _) w2 hs2 hok with hq | ⟨_, hf, _⟩
  · exact (hq hok).2.1
  · exact hf.elim

/-- A run with no error, from a frame of the contract with any gas, does what the EIP says.

The verifier address holds the verifier or no code, and no precompile answers in its place. -/
theorem frame_safe {verdict effective : ByteArray → Bool} {S : TransactionState} {ss : Substate}
    {g bound : Nat} {s : Evm fork Nat} {within : GasMeter.gasHeld g ≤ bound}
    (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt S verdict effective)
    (hV : S.getCode (S.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok Verifier.CODE →
      VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hs : runFrame (step fork) (step_decreases fork) bound (processRunner fork bound)
      (startFrame message S ss g) within = .ok s)
    (hok : s.error = none) :
    match addB effective message S with
    | some (store, data) =>
      s.output = .empty ∧ WritesStorage message.currentTarget store S s.state ∧
        s.substate.logs = ss.logs.push
          { address := message.currentTarget, topics := [], data := data }
    | none => False := by
  have hscale := one_le_storageGasScale fork
  obtain ⟨hv, hinh, h1, ss1, hl1, m, g', hk, w', hs'⟩ := frame_paths hfork hcode hcaller hs hok
  have h2352 : message.calldata.size = 2352 := (xor_size (by decide) hdata).mp h1
  obtain ⟨m2, f, w, g2, S2, ss2, rd2, hk2, hgood, w2, hs2⟩ :=
    pop_call_verifier (state := S.recordStorageRead message.currentTarget (U256.toBeBytes 0))
      relocated_builder hfork (size_bufferRead _ _ _) (size_bufferRead _ _ _) hver hV hpre hk w'
      hs' hok
  rcases low_step (k := 113400 * storageGasScale fork + 4100) (R := fun _ => False)
    (Triple.consequence (suffixG (g := g2 + (113400 * storageGasScale fork + 4100)) hfork
      (by omega)) (fun _ h => h) fun _ h => h.imp id .inl)
    (Known.addGas hk2 _) w2 hs2 hok with hq | ⟨_, hf, _⟩
  case inr => exact hf.elim
  obtain ⟨herr, -, -, hout, hwr, hlogs⟩ := hq hok
  obtain ⟨hacc, rfl, hl2⟩ := hgood herr
  rw [pop_calldata_builder (domain := BUILDER_POP_DOMAIN) h2352] at hacc
  have hadd : addB effective message S =
      some (insert (builderWords message.caller (message.calldata.extract 0 48)
          (message.calldata.extract 48 88)) (storageOf S message.currentTarget),
        builderLog message.caller (message.calldata.extract 0 48)
          (message.calldata.extract 48 88)) := by
    simp only [addB, addBuilder, hv, hinh, h2352, hacc, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte]
  rw [hadd]
  refine ⟨hout, ?_, ?_⟩
  · rw [← words_builder h2352]
    exact WritesStorage.trans ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ hwr
  · refine hlogs.trans ?_
    rw [hl2, hl1, log_builder h2352]

/-! ## T1: safety with any gas -/

/-- **T1, builder.** A call that ends with no error is one the EIP accepts, with its writes. -/
theorem add_safe_builder {verdict effective : ByteArray → Bool} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addB effective message state) message state substate ended.val := by
  obtain ⟨S, ss, stopped, within, hs, hend, hval⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  refine addSafe_of_frame hrun hend fun hok => ?_
  obtain ⟨rfl, rfl⟩ := hval (frame_paths hfork hcode hcaller hs hok).1
  exact frame_safe hfork hcode hcaller hdata hver hV hpre hs hok

/-- A static call of the builder contract that ends has an error. Nothing on the verifier. -/
theorem static_builder {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hstatic : message.isStatic = true)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error ≠ none := by
  intro hok
  obtain ⟨S, ss, stopped, within, hs, hend, -⟩ :=
    processMessage_frame (Nat.le_trans (by decide) hfork) hself hrun
  rw [hend] at hok
  -- A rollback keeps the error of the frame.
  have hok' : stopped.error = none := by
    unfold rollbackOnError at hok
    split at hok <;> exact hok
  have h := frame_static hfork hcode hcaller hs hok'
  rw [hstatic] at h
  cases h

/-- With no code at the verifier, every builder call that ends has an error. -/
theorem noCode_builder {meter : Nat} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    (hdata : message.calldata.size < 2 ^ 256)
    (hnone : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty)
    (hpre : NoPrecompileAtVerifier message)
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error ≠ none := by
  have hne : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash ≠
      .ok Verifier.CODE := by
    rw [hnone]
    intro h
    have := congrArg ByteArray.size (Except.ok.inj h)
    simp [Verifier.CODE, Verifier.CODE_SIZE, NatCode.size_ofNat] at this
  intro hok
  have h := (add_safe_builder (verdict := fun _ => false) hfork hcode hself hcaller hdata
    (Or.inr ⟨hnone, rfl⟩) (fun h => absurd h hne) hpre hrun).1 hok
  simp [addB, addBuilder] at h

end PqRegistrationsFv.Builder
