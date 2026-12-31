module

public import DepositFv.Handlers
public import DepositFv.RegistryRuns

/-!
# Each handler fulfils its request, under any gas meter

- A run from a handler that does not fail quietly passes each of its blocks in turn.
- The blocks say that the contract accepts the request, and give the two storages after it.
- The run then ends with the log or the output of the request.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {entry : TransactionState} {entrySubstate : Substate} {s : Evm fork M}
  {size : Nat} {facts : List (Nat × ByteArray)} {storages : Storages} {verifierCode : ByteArray}
  {request : Request} {role : Role}

/-- A run that ended as its request asks, with no error. -/
def Fulfils (message : Message fork) (entry : TransactionState) (entrySubstate : Substate)
    (verifierCode : ByteArray) (request : Request) (s : Evm fork M) : Prop :=
  s.error = none ∧ Fulfilled message entry entrySubstate verifierCode request s

/-- A run that ends with the log of a request that it accepted fulfils the request. -/
private theorem fulfils_of_logged {data : ByteArray}
    (decoded : decode message.calldata = some request)
    (accepted : request.Accepted (contextOf message (VerifierAccepts M message entry verifierCode))
      (storagesOf entry message.currentTarget))
    (output : request.output (storagesOf entry message.currentTarget) = .empty)
    (log : request.log = some data)
    (ended : ∃ state substate gas, Leaves message.currentTarget
        (request.after (chainIdWord message) (storagesOf entry message.currentTarget)) entry
          state ∧ substate.logs = entrySubstate.logs ∧
        Logged message data state substate (asCounter s gas)) :
    Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨state, substate, gas, leaves, logs, -, notStatic, error, silent, same, logged⟩ := ended
  refine ⟨error, decoded, accepted, fun _ => notStatic, silent.trans output.symm, ?_, ?_⟩
  · rw [show s.substate.logs = _ from logged, logs, log]
    simp
  · rw [show s.state = state from same]
    exact leaves

/-- A run that reaches a handler passes the check of the size of the input. -/
theorem Running.sized (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    {label length after : Nat} {tag : U256} (known : (label, length, after) ∈ sizeChecks)
    (hpos : label ∈ opcodePositions CODE)
    (running : Running message entry entrySubstate s label [tag] 0 [] storages)
    (hok : ¬QuietFail s) :
    message.calldata.size = length ∧
      Running message entry entrySubstate s after [] 0 [] storages := by
  have small : length < 2 ^ 256 := by
    simp only [sizeChecks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
    omega
  exact (running.check (k := 100) hpos (fun _ _ _ _ enough => size_run hfork known enough)
    hok).imp_left (SystemRegistryFv.Input.xor_size small hdata).mp

/-- A run that reaches the block of a record ends with its log. -/
theorem Running.recorded {start length : Nat} (hfork : .shapella ≤ fork)
    (records : RecordAt CODE start length)
    (running : Running message entry entrySubstate s start [] 2816 [] storages)
    (hok : ¬QuietFail s) :
    ∃ state substate gas, Leaves message.currentTarget storages entry state ∧
      substate.logs = entrySubstate.logs ∧
      Logged message (readBytes message.calldata 0 length) state substate (asCounter s gas) :=
  running.ends (k := 1500) records.resume (fun _ _ _ _ enough =>
    Triple.consequence (record_run records hfork (by decide) enough)
      (fun _ h => h) fun _ h => h.imp (fun h => ⟨h.1, h⟩) And.right) hok

/-- **A run from the handler of the deposits fulfils a deposit.** -/
theorem deposit_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (tag : byteAtOrZero message.calldata 0 = depositTag role) {word : U256}
    (running : Running message entry entrySubstate s (depositAt role) [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨verifier, plain, verifierFree, registry, registryFree, apart⟩ := installed
  obtain ⟨size, running⟩ := running.sized (length := 1 + role.configSize + 8 + PROOF_SIZE)
    (after := depositAt role + 11) hfork hdata (by cases role <;> simp [sizeChecks, depositAt,
      Role.configSize, PROOF_SIZE])
    (mem_opcodePositions _ (by cases role <;> simp [depositAt])) hok
  obtain ⟨paid, running⟩ := running.paid hfork (deposit_pay role) hok
  obtain ⟨admits, -, running⟩ := running.counted hfork apart (deposit_count role) hok
  have running := running.digested hfork (deposit_digest role) (.inl rfl) (spares_nil _ _)
    (spares_nil _ _) hok
  obtain ⟨verified, running⟩ := running.verified hfork (deposit_verify role) verifier plain
    verifierFree (.inr ⟨role, rfl⟩) (.inl rfl) (spares_nil _ _) hok
  have wide : 40 ≤ role.configSize := by cases role <;> decide
  rw [verifierBytes_readBytes _ _ _ _ wide] at verified
  have running := (running.mono (facts' := []) (by simp)).looked hfork (deposit_lookup role)
    registry registryFree (.inr rfl) hok
  obtain ⟨free, running⟩ := running.unused hfork (deposit_unused role) hok
  have running := running.run (k := 100) (mem_opcodePositions _ (by cases role <;> simp))
    (fun _ _ _ _ enough => deposit_word_run enough) hok
  obtain ⟨grants, -, running⟩ := (running.mono (facts' := [(2624, _)]) (by
    intro fact hf
    rw [List.mem_singleton.mp hf]
    exact .tail _ List.mem_cons_self)).wrote hfork (deposit_write role) registry registryFree apart
      hok
  have key := keyOf_readBytes message.calldata wide
  refine ⟨_, fulfils_of_logged (decode_deposit tag size)
    ⟨paid, admits, verified, by rw [key]; exact free, grants⟩ rfl ?_
    (Running.recorded hfork (deposit_record role) (by rw [Request.after, key]; exact running) hok)⟩
  have config := tag_append_readBytes tag role.configSize
  rw [readBytes_add _ 0 (1 + role.configSize) 8, Nat.zero_add, ← config]
  cases role <;> rfl

/-- **A run from the handler of the top-ups fulfils a top-up.** -/
theorem topUp_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (tag : byteAtOrZero message.calldata 0 = topUpTag role) {word : U256}
    (running : Running message entry entrySubstate s (topUpAt role) [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨size, running⟩ := running.sized (length := 49) (after := topUpAt role + 10) hfork hdata
    (by cases role <;> simp [sizeChecks, topUpAt])
    (mem_opcodePositions _ (by cases role <;> simp [topUpAt])) hok
  obtain ⟨paid, running⟩ := running.paid hfork (topUp_pay role) hok
  obtain ⟨admits, -, running⟩ := running.counted hfork installed.apart (topUp_count role) hok
  have running := running.looked hfork (topUp_lookup role) installed.registry
    installed.registryFree (.inl rfl) hok
  obtain ⟨used, running⟩ := running.used hfork (topUp_used role) hok
  refine ⟨_, fulfils_of_logged (decode_topUp tag size) ⟨paid, admits, used⟩ rfl ?_
    ((running.mono (by simp)).recorded hfork (topUp_record role) hok)⟩
  rw [readBytes_add _ 0 41 8, ← tag_append_readBytes tag 40]
  cases role <;> rfl

/-- **A run from the handler of the reservations fulfils a reservation.** -/
theorem preregister_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (tag : byteAtOrZero message.calldata 0 = 0x0b) {word : U256}
    (running : Running message entry entrySubstate s preregister [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨size, running⟩ := running.sized (length := 2373) (after := preregister + 11) hfork hdata
    (by simp [sizeChecks]) (mem_opcodePositions _ (by simp)) hok
  obtain ⟨opened, running⟩ := running.step (k := 2300)
    (passed := (storagesOf entry message.currentTarget).Open ∧ message.value = 0)
    (storages' := storagesOf entry message.currentTarget) (pc' := preregister + 19) (stack' := [])
    (size' := 0) (facts' := []) (mem_opcodePositions _ (by simp))
    (fun state substate returnData gas leaves enough =>
      Triple.consequence (preregister_open_run hfork enough) (fun _ h => h) fun z hz => by
        rw [bitwiseOr_eq_zero, leaves.own] at hz
        exact .inl (hz.imp (And.imp_right fun ⟨g, after, afterLogs, _, reads, logs, known⟩ =>
          ⟨g, after, afterLogs, leaves.readsAs reads, logs, known⟩) id)) hok
  have running := running.looked hfork preregister_lookup installed.registry
    installed.registryFree (.inl rfl) hok
  obtain ⟨free, running⟩ := running.unused hfork preregister_unused hok
  have running := (running.mono (facts' := [(2624, _)]) (by
    intro fact hf
    rw [List.mem_singleton.mp hf]
    exact .tail _ List.mem_cons_self)).digested hfork preregister_digest (.inr rfl)
      (by simp [Spares, Apart]) (by simp [Spares, Apart, size_wordBytes]) hok
  obtain ⟨above, running⟩ := running.check (k := 100) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => preregister_digest_run hfork enough) hok
  obtain ⟨verified, running⟩ := running.verified hfork preregister_verify installed.verifier
    installed.plain installed.verifierFree (.inl rfl) (.inr rfl) (by simp [Spares, Apart]) hok
  rw [verifierBytes_readBytes _ _ _ _ (by decide)] at verified
  have running := running.run (k := 100) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => preregister_word_run enough) hok
  obtain ⟨grants, -, running⟩ := (running.mono (facts' := [(2624, _)]) (by
    intro fact hf
    rw [List.mem_singleton.mp hf]
    exact .tail _ List.mem_cons_self)).wrote hfork preregister_write installed.registry
      installed.registryFree installed.apart hok
  have key := keyOf_readBytes message.calldata (length := 108) (by decide)
  refine ⟨_, fulfils_of_logged (decode_preregister tag size)
    ⟨opened.2, opened.1, by rw [key]; exact free, digestError_eq_zero.mp above, verified,
      grants⟩ rfl ?_
    (Running.recorded hfork preregister_record (by rw [Request.after, key]; exact running) hok)⟩
  exact congrArg some (tag_append_readBytes tag 108)

/-- **A run from the handler of the finalizations fulfils a finalization.** -/
theorem finalize_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (tag : byteAtOrZero message.calldata 0 = 0x0c) {word : U256}
    (running : Running message entry entrySubstate s finalize [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨size, running⟩ := running.sized (length := 117) (after := finalize + 10) hfork hdata
    (by simp [sizeChecks]) (mem_opcodePositions _ (by simp)) hok
  obtain ⟨paid, running⟩ := running.paid hfork finalize_pay hok
  obtain ⟨admits, -, running⟩ := running.counted hfork installed.apart finalize_count hok
  have running := running.looked hfork finalize_lookup installed.registry
    installed.registryFree (.inl rfl) hok
  have running := running.digested hfork finalize_digest (.inr rfl)
    (by simp [Spares, Apart]) (by simp [Spares, Apart, size_wordBytes]) hok
  obtain ⟨⟨above, same⟩, running⟩ := running.check (k := 200) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => finalize_digest_run hfork enough) hok
  have same := (SystemRegistryFv.Input.xor_eq_zero.mp same).symm
  obtain ⟨grants, -, running⟩ := (running.mono (facts' := [(2624, _)]) (by
    intro fact hf
    rw [List.mem_singleton.mp hf]
    exact .tail _ (.tail _ List.mem_cons_self))).wrote hfork finalize_write installed.registry
      installed.registryFree installed.apart hok
  have key := keyOf_readBytes message.calldata (length := 108) (by decide)
  have above := digestError_eq_zero.mp above
  rw [same] at above
  refine ⟨_, fulfils_of_logged (decode_finalize tag size)
    ⟨paid, admits, above, by rw [key]; exact same, grants⟩ rfl ?_
    (Running.ends (k := 1500) (mem_opcodePositions (finalize + 382) (by simp))
      (fun _ _ _ _ enough => Triple.consequence
        (finalize_record_run (size := 2816) hfork (by decide) enough) (fun _ h => h)
          fun _ h => h.imp (fun h => ⟨h.1, h⟩) And.right)
      (by rw [Request.after, key]; exact running) hok)⟩
  rw [readBytes_add _ 1 108 8, ← ByteArray.append_assoc]
  rfl

/-! ## The controls -/

/-- A run that stops with no log, for a request that it accepted, fulfils the request. -/
private theorem fulfils_of_stopped (decoded : decode message.calldata = some request)
    (accepted : request.Accepted (contextOf message (VerifierAccepts M message entry verifierCode))
      (storagesOf entry message.currentTarget))
    (output : request.output (storagesOf entry message.currentTarget) = .empty)
    (log : request.log = none) (notStatic : message.isStatic = false) {pc : Nat}
    (hpos : pc ∈ opcodePositions CODE) (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x00)
    {stack : List U256}
    (running : Running message entry entrySubstate s pc stack size facts
      (request.after (chainIdWord message) (storagesOf entry message.currentTarget)))
    (hok : ¬QuietFail s) : Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨state, substate, gas, leaves, logs, error, silent, same, kept⟩ := running.ends (k := 0)
    (Q := Stopped) hpos (fun _ _ _ _ _ => Triple.consequence (stop_run hlt hbyte) (fun _ h => h)
      fun _ => .inl) hok
  refine ⟨error, decoded, accepted, fun _ => notStatic, silent.trans output.symm, ?_, ?_⟩
  · rw [show s.substate.logs = _ from kept, logs, log]
    simp
  · rw [show s.state = state from same]
    exact leaves

/-- The word of the check of a system call is zero exactly for the system caller, with no value. -/
theorem systemError_eq_zero :
    systemError message = 0 ↔ message.value = 0 ∧ message.caller = SYSTEM_ADDRESS := by
  rw [bitwiseOr_eq_zero, SystemRegistryFv.Input.xor_caller, and_comm]

/-- **A run from the handler of the empty input fulfils the reset of the counts.** -/
theorem resetCounts_fulfils (hfork : .shapella ≤ fork)
    (installed : Installed message entry verifierCode) (hempty : message.calldata.size = 0)
    (running : Running message entry entrySubstate s resetCounts [] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  have berlin : .berlin ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨system, running⟩ := running.check (k := 100) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => reset_run hfork enough) hok
  obtain ⟨notStatic, running⟩ := running.sstore berlin installed.apart
    (mem_opcodePositions _ (by simp)) (by code_fact) (by code_fact) hok
  have running := running.run (k := 100) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => reset_second_run hfork enough) hok
  obtain ⟨-, running⟩ := running.sstore berlin installed.apart
    (mem_opcodePositions _ (by simp)) (by code_fact) (by code_fact) hok
  exact ⟨.resetCounts, fulfils_of_stopped (decode_resetCounts hempty)
    (systemError_eq_zero.mp system) rfl rfl notStatic (pc := resetCounts + 38)
    (mem_opcodePositions _ (by simp)) (by code_fact) (by code_fact) running hok⟩

/-- **A run from the handler of the inhibitor fulfils its request.** -/
theorem setInhibited_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (installed : Installed message entry verifierCode)
    (tag : byteAtOrZero message.calldata 0 = 0x80) {word : U256}
    (running : Running message entry entrySubstate s setInhibited [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨size, running⟩ := running.sized (length := 2) (after := setInhibited + 10) hfork hdata
    (by simp [sizeChecks]) (mem_opcodePositions _ (by simp)) hok
  obtain ⟨⟨system, small⟩, running⟩ := running.check (k := 200) (mem_opcodePositions _ (by simp))
    (fun _ _ _ _ enough => setInhibited_run hfork enough) hok
  obtain ⟨notStatic, running⟩ := running.sstore (Nat.le_trans (by decide) hfork) installed.apart
    (mem_opcodePositions _ (by simp)) (by code_fact) (by code_fact) hok
  have flag : (byteAtOrZero message.calldata 1).toNat ≤ 1 := by
    have := (byteAtOrZero message.calldata 1).toNat_lt
    unfold lessThan at small
    simp at small
    omega
  have written : BitVec.ofNat 256 (byteAtOrZero message.calldata 1).toNat =
      if decide (byteAtOrZero message.calldata 1 = 1) = true then 1 else 0 := by
    rcases eq_zero_or_one flag with bit | bit <;> rw [bit] <;> rfl
  rw [written] at running
  exact ⟨_, fulfils_of_stopped (decode_setInhibited tag size flag)
    (systemError_eq_zero.mp system) rfl rfl notStatic (pc := setInhibited + 55)
    (mem_opcodePositions _ (by simp)) (by code_fact) (by code_fact) running hok⟩

/-- **A run from the handler of the capacities fulfils a read of the capacity.** -/
theorem capacity_fulfils (hfork : .shapella ≤ fork) (hdata : message.calldata.size < 2 ^ 256)
    (tag : byteAtOrZero message.calldata 0 = capacityTag role) {word : U256}
    (running : Running message entry entrySubstate s (capacityAt role) [word] 0 []
      (storagesOf entry message.currentTarget)) (hok : ¬QuietFail s) :
    ∃ request, Fulfils message entry entrySubstate verifierCode request s := by
  obtain ⟨size, running⟩ := running.sized (length := 1) (after := capacityAt role + 10) hfork hdata
    (by cases role <;> simp [sizeChecks, capacityAt])
    (mem_opcodePositions _ (by cases role <;> simp [capacityAt])) hok
  obtain ⟨free, running⟩ := running.step (k := 5000) (passed := message.value = 0)
    (storages' := storagesOf entry message.currentTarget) (pc' := returnWord)
    (stack' := [capacityWord ((storagesOf entry message.currentTarget).own INHIBITED_SLOT)
      ((storagesOf entry message.currentTarget).own role.countSlot)])
    (size' := 0) (facts' := []) (mem_opcodePositions _ (by cases role <;> simp [capacityAt]))
    (fun state substate returnData gas leaves enough =>
      Triple.consequence (capacity_run hfork enough) (fun _ h => h) fun z hz => by
        rw [leaves.own] at hz
        exact .inl (hz.imp (And.imp_right fun ⟨g, after, afterLogs, _, reads, logs, known⟩ =>
          ⟨g, after, afterLogs, leaves.readsAs reads, logs, known⟩) id)) hok
  obtain ⟨state, substate, gas, leaves, logs, error, output, same, kept⟩ := running.ends (k := 100)
    (Q := fun state substate z => z.error = none ∧ z.output = wordBytes (capacityWord
      ((storagesOf entry message.currentTarget).own INHIBITED_SLOT)
      ((storagesOf entry message.currentTarget).own role.countSlot)) ∧
        z.state = state ∧ z.substate.logs = substate.logs)
    (mem_opcodePositions _ (by simp)) (fun _ _ _ _ enough =>
      Triple.consequence (returnWord_run hfork enough) (fun _ h => h) fun _ => .inl) hok
  refine ⟨.capacity role, error, decode_capacity role tag size, free, fun writes => ?_, output,
    ?_, ?_⟩
  · cases writes
  · rw [show s.substate.logs = _ from kept, logs]
    simp [Request.log]
  · rw [show s.state = state from same]
    exact leaves

end DepositFv
