module

public import SystemRegistryFv.Input
public import SystemRegistryFv.Layout
public import SystemRegistryFv.CodeChecks

/-!
# The run of the runtime code

- One triple covers every caller, value, input and state, up to the only write of the call.
- A call that writes nothing ends as the specification says, given 3,000 gas.
- A call that writes then makes its write and stops, or is stuck when it may not write.
- The code is monotone in gas, so its triples also bound what a run with less gas does.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage sloadPrice_le)
open EthLib.Execution.Blocks.RequestQueue (setSlot sstore_writes)

variable {fork : Fork} {message : Message fork} {start gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The end of a call -/

/-- The outcome that the specification gives a message, on the storage of its target. -/
def callOf (message : Message fork) (state : TransactionState) : Option Outcome :=
  call message.caller message.value message.calldata (storageOf state message.currentTarget)

/-- How the frame of a message ends, for an outcome of the specification.

- With an outcome: no error, its output, its one write of storage, and no log.
  Accounts and codes stay.
  It does not speak of transient storage or of gas refunds.
- With none: a revert with no output, and a state that reads as at the start. -/
def EndsAs (outcome : Option Outcome) (message : Message fork) (state : TransactionState)
    (substate : Substate) {Meter : Type} [GasMeter Meter] (ended : Evm fork Meter) : Prop :=
  match outcome with
  | some outcome =>
    ended.error = none ∧ ended.output = outcome.output ∧
      WritesStorage message.currentTarget
        (outcome.store (storageOf state message.currentTarget)) state ended.state ∧
      ended.substate.logs = substate.logs ∧
      -- The words of storage before the transaction stay, which the state gas depends on.
      ended.state.getStorageOriginal = state.getStorageOriginal
  | none =>
    ended.error = some .revert ∧ ended.output = .empty ∧
      TransactionState.ReadsAs ended.state state

/-- The specification accepts the call, and the call writes a slot. -/
def Writes (message : Message fork) (state : TransactionState) : Prop :=
  ∃ outcome, callOf message state = some outcome ∧ outcome.write.isSome

/-- The end of a call that writes nothing. -/
def EndsWithNoWrite (message : Message fork) (state : TransactionState) (substate : Substate)
    (z : Evm fork Nat) : Prop :=
  z.running = false ∧ ¬Writes message state ∧
    EndsAs (callOf message state) message state substate z

/-- A frame at the SSTORE of an accepted call, with only reads since the start of the call. -/
def AtStore (message : Message fork) (state : TransactionState) (substate : Substate)
    (gas : Nat) (z : Evm fork Nat) : Prop :=
  ∃ slot word, callOf message state = some ⟨some (slot, word), .empty⟩ ∧
    ∃ pc g S ss rd,
      -- SSTORE is at the program counter, and STOP follows.
      (∃ h : pc < CODE.size, CODE[pc] = 0x55) ∧
        (∃ h : pc + 1 < CODE.size, CODE[pc + 1] = 0x00) ∧
      -- The path to the write costs at most 3,000 gas.
      gas ≤ g + 3000 ∧
      WritesStorage message.currentTarget (storageOf state message.currentTarget) state S ∧
      S.getStorageOriginal = state.getStorageOriginal ∧ ss.logs = substate.logs ∧
      At CODE message pc [slot, word] z.memory g S ss rd z

/-- What a call reaches before any write: its end, or its one SSTORE. -/
def EndsOrStores (message : Message fork) (state : TransactionState) (substate : Substate)
    (gas : Nat) (z : Evm fork Nat) : Prop :=
  EndsWithNoWrite message state substate z ∨ AtStore message state substate gas z

/-- From Berlin, SLOAD of a slot, then a triple from the frame after it. -/
theorem sload_known {code : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)}
    (hfork : .berlin ≤ fork) {pc : Nat} {key : U256} {rest : List U256}
    {gas : Nat} {S : TransactionState} {Q : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x54) (hgas : 2100 ≤ gas)
    (next : ∀ g ss, gas ≤ g + 2100 → ss.logs = substate.logs →
      Hoare fork (Known code message (pc + 1) (storageOf S message.currentTarget key :: rest)
        size facts g (S.recordStorageRead message.currentTarget (U256.toBeBytes key)) ss
        returnData) Q) :
    Hoare fork (Known code message pc (key :: rest) size facts gas S substate returnData) Q := by
  have hp := sloadPrice_le (AccessKind.of (U256.toBeBytes key)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  exact Triple.seq (Known.of_at fun _ => sload hfork hlt hbyte rfl (Nat.le_trans hp hgas))
    (next _ _ (by omega) rfl)

/-! ## The paths

Each path starts at most 100 gas below `start`, the gas of the call. -/

/-- The label `reject` reverts with no output, from any stack and memory. -/
theorem reject_run {S : TransactionState} {ss : Substate} {g : Nat} {memory : ByteArray}
    {stack : List U256} (hfork : .shapella ≤ fork)
    (hnone : callOf message state = none) (hreads : TransactionState.ReadsAs S state)
    (hstack : stack.length ≤ 2) (hgas : 5 ≤ g) :
    Hoare fork (At CODE message Layout.reject stack memory g S ss returnData)
      (EndsOrStores message state substate start) := by
  unfold Layout.reject
  evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.seq (push0 hfork
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by simp only [STACK_LIMIT]; omega)) ?_
  refine Triple.seq (push0 hfork
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by omega) (by simp only [List.length_cons, STACK_LIMIT]; omega)) ?_
  refine Triple.consequence (revert (code := CODE) (pc := 190) (start := 0) (size := 0)
    (Nat.le_trans (by decide) hfork)
    (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro z ⟨hrun, -, herr, hout, -, hst, -⟩
  refine .inl ⟨hrun, fun ⟨_, hsome, _⟩ => ?_, ?_⟩
  · rw [hnone] at hsome
    cases hsome
  rw [hnone]
  exact ⟨by simpa using herr, by rw [hout]; simp [memoryReadBytes], hst ▸ hreads⟩

/-- A call with value is rejected. -/
theorem value_run (hfork : .shapella ≤ fork) (hvalue : message.value ≠ 0) (hgas : 100 ≤ gas) :
    Hoare fork (At CODE message 0 [] .empty gas state substate returnData)
      (EndsOrStores message state substate start) := by
  iterate 3 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact reject_run hfork (by rw [callOf, call, ite_eq_left hvalue]) (.refl _) (by simp) (by omega)

/-- A call with no value reaches the comparison of its selector. -/
theorem selector_run (hfork : .shapella ≤ fork) (hvalue : message.value = 0) (hgas : 100 ≤ gas) :
    Hoare fork (At CODE message 0 [] .empty gas state substate returnData)
      (At CODE message 9 [Input.selectorWord message.calldata] .empty (gas - 26) state substate
        returnData) := by
  iterate 7 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  exact Triple.of_imp fun _ h => h

/-- `getValue` returns the word of its key, or rejects an input of another size. -/
theorem get_run (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (hdata : message.calldata.size < 2 ^ 256)
    (hselector : Input.selectorWord message.calldata = 0x69843940#256) (hgas : 2900 ≤ gas) :
    Hoare fork (At CODE message Layout.get [Input.selectorWord message.calldata] .empty gas state
      substate returnData) (EndsOrStores message state substate start) := by
  unfold Layout.get
  by_cases hsize : message.calldata.size = 36
  · have hxor : bitwiseXor 36#256 (BitVec.ofNat 256 message.calldata.size) = 0 :=
      (Input.xor_size (by decide) hdata).mpr hsize
    have hcall : callOf message state =
        some ⟨none, wordBytes (storageOf state message.currentTarget
          (valueSlot (loadWord message.calldata 4 32)))⟩ := by
      simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize, Request.write,
        Request.output]
    refine Triple.consequence ?_ (fun _ h => known_of_at_empty h) fun _ h => h
    iterate 17 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine sload_known (Nat.le_trans (by decide) hfork)
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by omega) fun g ss hg hl => ?_
    iterate 4 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine Triple.consequence (return_known (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) List.mem_cons_self
      (by rw [size_wordBytes]; rfl)) (fun _ h => h) ?_
    rintro z ⟨hrun, -, herr, hout, -, hst, hss⟩
    refine .inl ⟨hrun, fun ⟨_, hsome, hwrite⟩ => ?_, ?_⟩
    · rw [hcall] at hsome
      cases hsome
      cases hwrite
    rw [hcall]
    exact ⟨by simpa using herr, hout, hst ▸ WritesStorage.recordStorageRead _ _ _ _,
      by rw [hss, hl], by rw [hst]; rfl⟩
  · have hxor : bitwiseXor 36#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
      fun h => hsize ((Input.xor_size (by decide) hdata).mp h)
    iterate 7 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize]

/-- `setValue` writes the word of its key for an enabled writer, or rejects the call. -/
theorem set_run (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (hdata : message.calldata.size < 2 ^ 256)
    (hselector : Input.selectorWord message.calldata = 0x15459db9#256)
    (hspent : start ≤ gas + 100)
    (hgas : 2900 ≤ gas) :
    Hoare fork (At CODE message Layout.set [Input.selectorWord message.calldata] .empty gas state
      substate returnData) (EndsOrStores message state substate start) := by
  unfold Layout.set
  by_cases hsize : message.calldata.size = 68
  · have hxor : bitwiseXor 68#256 (BitVec.ofNat 256 message.calldata.size) = 0 :=
      (Input.xor_size (by decide) hdata).mpr hsize
    refine Triple.consequence ?_ (fun _ h => known_of_at_empty h) fun _ h => h
    iterate 16 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
    refine sload_known (Nat.le_trans (by decide) hfork)
      (by evm_code [CODE, CODE_NUMBER, CODE_SIZE]) (by evm_code [CODE, CODE_NUMBER, CODE_SIZE])
      (by omega) fun g ss hg hl => ?_
    have hslot : keccak (wordBytes message.caller.toU256 ++ wordBytes 1#256) =
      authoritySlot message.caller := rfl
    rw [hslot]
    by_cases henabled : storageOf state message.currentTarget (authoritySlot message.caller) = 1
    · have hflag : bitwiseXor 1#256 (storageOf state message.currentTarget
          (authoritySlot message.caller)) = 0 := Input.xor_eq_zero.mpr henabled.symm
      iterate 16 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
      refine Triple.of_imp fun z hk => .inr ⟨_, _, ?_, _, _, _, _, _,
        ⟨by evm_code [CODE, CODE_NUMBER, CODE_SIZE], by evm_code [CODE, CODE_NUMBER, CODE_SIZE]⟩,
        ⟨by evm_code [CODE, CODE_NUMBER, CODE_SIZE], by evm_code [CODE, CODE_NUMBER, CODE_SIZE]⟩,
        by omega, WritesStorage.recordStorageRead _ _ _ _, rfl, hl, hk.1⟩
      simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize, Request.write,
        Request.output, henabled, valueSlot, slotOf, VALUE_DOMAIN]
    · have hflag : bitwiseXor 1#256 (storageOf state message.currentTarget
          (authoritySlot message.caller)) ≠ 0 :=
        fun h => henabled (Input.xor_eq_zero.mp h).symm
      iterate 4 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
      refine fun evm hk => reject_run (memory := evm.memory) hfork ?_
        ((TransactionState.ReadsAs.refl _).recordStorageRead _ _) (by simp) (by omega) evm hk.1
      have henabled' : ¬storageOf state message.currentTarget (authoritySlot message.caller) =
        1#256 := henabled
      simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize, Request.write, henabled']
  · have hxor : bitwiseXor 68#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
      fun h => hsize ((Input.xor_size (by decide) hdata).mp h)
    iterate 7 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize]

/-- `setAuthority` writes a grant for the system caller, or rejects the call. -/
theorem authority_run (hfork : .shapella ≤ fork) (hvalue : message.value = 0)
    (hdata : message.calldata.size < 2 ^ 256)
    (hselector : Input.selectorWord message.calldata = 0xb5f0d35c#256)
    (hspent : start ≤ gas + 100)
    (hgas : 2900 ≤ gas) :
    Hoare fork (At CODE message Layout.authority [] .empty gas state substate returnData)
      (EndsOrStores message state substate start) := by
  unfold Layout.authority
  by_cases hsize : message.calldata.size = 68
  case neg =>
    have hxor : bitwiseXor 68#256 (BitVec.ofNat 256 message.calldata.size) ≠ 0 :=
      fun h => hsize ((Input.xor_size (by decide) hdata).mp h)
    iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize]
  have hxor : bitwiseXor 68#256 (BitVec.ofNat 256 message.calldata.size) = 0 :=
    (Input.xor_size (by decide) hdata).mpr hsize
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  -- The caller.
  by_cases hcaller : message.caller = SYSTEM_ADDRESS
  case neg =>
    have h := mt (Input.xor_caller message.caller).mp hcaller
    iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    by_cases hargs : (loadWord message.calldata 4 32).toNat < 2 ^ 160 ∧
        (loadWord message.calldata 36 32).toNat < 2
    · simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize, hargs, Request.write, hcaller]
    · simp [callOf, call, hvalue, Input.decode_eq, hselector, hsize, hargs]
  have h := (Input.xor_caller message.caller).mpr hcaller
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  -- The word of the address.
  by_cases haddress : (loadWord message.calldata 4 32).toNat < 2 ^ 160
  case neg =>
    have h := mt (Input.shr_eq_zero (bits := 160) (by decide) _).mp haddress
    iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    simp only [callOf, call, hvalue, Input.decode_eq, hselector, haddress]
    simp
  have h := (Input.shr_eq_zero (bits := 160) (by decide) _).mpr haddress
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  -- The word of the Boolean.
  by_cases hflag : (loadWord message.calldata 36 32).toNat < 2
  case neg =>
    have h := mt (Input.shr_eq_zero (bits := 1) (by decide) _).mp hflag
    iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
    simp only [callOf, call, hvalue, Input.decode_eq, hselector, hflag]
    simp
  have h := (Input.shr_eq_zero (bits := 1) (by decide) _).mpr hflag
  refine Triple.consequence ?_ (fun _ h => known_of_at_empty h) fun _ h => h
  iterate 18 evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]
  refine Triple.of_imp fun z hk => .inr ⟨_, _, ?_, _, _, _, _, _,
    ⟨by evm_code [CODE, CODE_NUMBER, CODE_SIZE], by evm_code [CODE, CODE_NUMBER, CODE_SIZE]⟩,
    ⟨by evm_code [CODE, CODE_NUMBER, CODE_SIZE], by evm_code [CODE, CODE_NUMBER, CODE_SIZE]⟩,
    by omega, .refl _ _, rfl, rfl, hk.1⟩
  -- The word stored is the canonical word of the Boolean.
  have hword : (if (loadWord message.calldata 36 32).toNat = 1 then 1#256 else 0#256) =
      loadWord message.calldata 36 32 := by
    apply BitVec.eq_of_toNat_eq
    split
    · rename_i hone
      exact hone.symm
    · show 0 = _
      omega
  simp only [callOf, call, hvalue, Input.decode_eq, hselector, hsize, haddress, hflag]
  simp [Request.write, Request.output, hcaller, hword, authoritySlot, slotOf,
    Input.toU256_ofNat haddress, AUTHORITY_DOMAIN]

/-- **The runtime code runs every call as the specification says, up to its one write.**

Any caller, value, input, depth and storage, in a static frame or not. -/
theorem run_to_store
    -- A fork with PUSH0, SHR and the prices of Berlin.
    (hfork : .shapella ≤ fork)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The gas of one cold read, 2,100, and the checks, rounded up.
    (hgas : 3000 ≤ gas) :
    Hoare fork (At CODE message 0 [] .empty gas state substate returnData)
      (EndsOrStores message state substate gas) := by
  by_cases hvalue : message.value = 0
  case neg => exact value_run hfork hvalue (by omega)
  refine Triple.seq (selector_run hfork hvalue (by omega)) ?_
  generalize hword : Input.selectorWord message.calldata = word
  by_cases hget : word = 0x69843940#256
  · have h : equal 0x69843940#256 word ≠ 0 := by subst hget; decide
    iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    exact hword ▸ get_run hfork hvalue hdata (hword.trans hget) (by omega)
  have h1 : equal 0x69843940#256 word = 0 := ite_eq_right fun e => hget e.symm
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  by_cases hset : word = 0x15459db9#256
  · have h : equal 0x15459db9#256 word ≠ 0 := by subst hset; decide
    iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    exact hword ▸ set_run hfork hvalue hdata (hword.trans hset) (by omega) (by omega)
  have h2 : equal 0x15459db9#256 word = 0 := ite_eq_right fun e => hset e.symm
  iterate 5 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  by_cases hauthority : word = 0xb5f0d35c#256
  · have h : equal 0xb5f0d35c#256 word ≠ 0 := by subst hauthority; decide
    iterate 4 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
    exact authority_run hfork hvalue hdata (hword.trans hauthority) (by omega) (by omega)
  have h3 : equal 0xb5f0d35c#256 word = 0 := ite_eq_right fun e => hauthority e.symm
  iterate 6 evm_step [CODE, CODE_NUMBER, CODE_SIZE]
  refine reject_run hfork ?_ (.refl _) (by simp) (by omega)
  simp [callOf, call, hvalue, Input.decode_eq, hword, hget, hset, hauthority]

/-! ## The write -/

/-- A frame that may not write: it is static, or the account of the contract is missing. -/
def CannotWrite (message : Message fork) (state : TransactionState) : Prop :=
  message.isStatic = true ∨ state.getAccountOptional message.currentTarget = none

/-- A call that writes, in a frame that may not write. -/
def Blocked (message : Message fork) (state : TransactionState) : Prop :=
  CannotWrite message state ∧ Writes message state

/-- The gas that a call needs: 3,000, and that of one SSTORE when it writes. -/
def GasSuffices (message : Message fork) (state : TransactionState) (gas : Nat) : Prop :=
  3000 ≤ gas ∧ (Writes message state → 25000 * storageGasScale fork + 3000 ≤ gas)

/-- **With enough gas, the runtime code runs every call as the specification says.**

The run is stuck exactly at a write that the frame may not make. -/
theorem runtime_run
    (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (hgas : GasSuffices message state gas) :
    HoareG fork (At CODE message 0 [] .empty gas state substate returnData) fun z =>
      (z.running = false ∧ ¬Blocked message state ∧
        EndsAs (callOf message state) message state substate z) ∨
      (Stuck z ∧ Blocked message state) := by
  have ready : ∀ z : Evm fork Nat, At CODE message 0 [] .empty gas state substate returnData z →
      GasMonoReady z := fun _ hat => hat.gasMonoReady gasMonoCode_CODE (zero_boundary _)
  have hstore := run_to_store (state := state) (returnData := returnData) (substate := substate)
    hfork hdata hgas.1
  have same : ∀ {S}, WritesStorage message.currentTarget (storageOf state message.currentTarget)
      state S → (CannotWrite message S ↔ CannotWrite message state) := fun h => by
    unfold CannotWrite
    rw [h.2.2.1]
  by_cases blocked : CannotWrite message state
  · -- A write is stuck.
    refine Triple.seq (hstore.toHoareG ready) ?_
    rintro evm (⟨hrun, hwrites, hends⟩ | ⟨slot, word, hcall, pc, g, S, ss, rd, ⟨hlt, hbyte⟩, -, -,
      hstate, -, -, hat⟩)
    · exact ⟨evm, .refl _, .inl ⟨hrun, fun blocked => hwrites blocked.2, hends⟩⟩
    · exact (sstore_stuck hlt hbyte ((same hstate).mpr blocked)).consequence (fun _ h => h)
        (fun _ stuck => .inr ⟨stuck, blocked, _, hcall, rfl⟩) evm hat
  · -- A write runs, and STOP follows.
    refine Hoare.toHoareG (Triple.seq hstore ?_) ready
    rintro evm (⟨hrun, -, hends⟩ | ⟨slot, word, hcall, pc, g, S, ss, rd, ⟨hlt, hbyte⟩,
      ⟨hlt', hbyte'⟩, hg, hstate, horiginal, hlogs, hat⟩)
    · exact ⟨evm, .refl _, .inl ⟨hrun, fun h => blocked h.1, hends⟩⟩
    have hgas' := hgas.2 ⟨_, hcall, rfl⟩
    have free := mt (same hstate).mp blocked
    obtain ⟨S', hw, ho, h⟩ := sstore_writes (rest := []) (memory := evm.memory) (substate := ss)
      (returnData := rd) (Nat.le_trans (by decide) hfork) hlt hbyte
      (Bool.eq_false_iff.mpr fun h => free (.inl h))
      (Option.isSome_iff_ne_none.mpr fun h => free (.inr h))
      (show 25000 * storageGasScale fork ≤ g by omega)
    refine Triple.seq h (Triple.of_gas_logs fun g' ss' _ hl => ?_) evm hat
    refine Triple.consequence (stop hlt' hbyte') (fun _ h => h) ?_
    rintro z ⟨hrun, -, herr, hout, -, hst, hss⟩
    refine .inl ⟨hrun, fun h => blocked h.1, ?_⟩
    rw [hcall]
    refine ⟨by simpa using herr, hout, ?_, by rw [hss, hl, hlogs], by rw [hst, ho, horiginal]⟩
    rw [hst]
    rw [funext hstate.1] at hw
    exact hstate.trans hw

end SystemRegistryFv
