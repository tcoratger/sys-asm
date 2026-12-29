module

public import DepositFv.Calls
public import DepositFv.CodeChecks
public import DepositFv.Storage

/-!
# A run of the code under any gas meter, from one block to the next

- A run in progress knows its opcode, its stack, its memory and what the two storages hold.
- A counter triple of a block takes it to the next block, or the run fails quietly.
- So the proof of a handler is a chain of its blocks.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {entry : TransactionState} {entrySubstate : Substate} {bound : Nat} {m s : Evm fork M}
  {k pc pc' size size' : Nat} {stack stack' : List U256} {facts facts' : List (Nat × ByteArray)}
  {storages storages' : Storages} {passed : Prop}

/-- The rest of a run under a meter: from the frame `m`, it ends with the frame `s`. -/
def RunsTo (bound : Nat) (m s : Evm fork M) : Prop :=
  ∃ within : GasMeter.gasHeld m.gas ≤ bound,
    runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m within = .ok s

/-- A run that does not fail quietly passes a step of the code, and goes on after it.

The step may change the state, as `kept` says, or be stuck. -/
theorem stepped_next {kept : TransactionState → Substate → Prop} {state : TransactionState}
    {substate : Substate} {returnData : ByteArray} (hpos : pc ∈ opcodePositions CODE)
    -- The step runs under every counter with at least `k` gas.
    (h : ∀ gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => Checked passed (fun z => ∃ g after afterLogs, kept after afterLogs ∧
        Known CODE message pc' stack' size' facts' g after afterLogs returnData z) z ∨ Stuck z)
    (known : KnownAny CODE message pc stack size facts state substate returnData m)
    (runs : RunsTo bound m s) (hok : ¬QuietFail s) :
    passed ∧ ∃ m' after afterLogs, kept after afterLogs ∧
      KnownAny CODE message pc' stack' size' facts' after afterLogs returnData m' ∧
      RunsTo bound m' s := by
  obtain ⟨within, hs⟩ := runs
  obtain ⟨m', cofinal, runs⟩ := meter_next
    (R := fun z => passed ∧ ∃ g after afterLogs, kept after afterLogs ∧
      Known CODE message pc' stack' size' facts' g after afterLogs returnData z)
    (Triple.exists_pre fun gas => Triple.pure_pre fun enough =>
      Triple.consequence (h gas enough) (fun _ h => h) fun z hz => by
        rcases hz with (hz | ⟨-, stopped, error, output⟩) | stuck
        · exact .inr (.inr hz)
        · exact .inl ⟨stopped, by rw [error]; simp, output⟩
        · exact .inr (.inl stuck))
    (known.cofinal supportedCode_CODE hpos) within hs hok
  obtain ⟨g, -, ok, _, after, afterLogs, same, known'⟩ := cofinal 0
  exact ⟨ok, m', after, afterLogs, same, .of_counter known', runs⟩

/-- A run that does not fail quietly passes a check that keeps the state, and goes on after it. -/
theorem checked_next {spent : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} (hpos : pc ∈ opcodePositions CODE)
    (h : ∀ gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      (Checked passed fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z))
    (known : KnownAny CODE message pc stack size facts state substate returnData m)
    (runs : RunsTo bound m s) (hok : ¬QuietFail s) :
    passed ∧ ∃ m', KnownAny CODE message pc' stack' size' facts' state substate returnData m' ∧
      RunsTo bound m' s := by
  obtain ⟨ok, m', _, _, ⟨rfl, rfl⟩, rest⟩ := stepped_next
    (kept := fun after afterLogs => after = state ∧ afterLogs = substate) hpos
    (fun gas enough => Triple.consequence (h gas enough) (fun _ h => h) fun _ hz =>
      .inl (hz.imp (And.imp_right fun ⟨g, _, known⟩ => ⟨g, _, _, ⟨rfl, rfl⟩, known⟩) id))
    known runs hok
  exact ⟨ok, m', rest⟩

/-! ## A run in progress -/

/-- **A run of the code in progress**, that ends with the frame `s`.

It is at an opcode, with a stack, a size of memory and known ranges of memory.

It has at most the gas of the message.

Since the start of the frame, it has left the two storages, and added no log. -/
def Running (message : Message fork) (entry : TransactionState) (entrySubstate : Substate)
    (s : Evm fork M) (pc : Nat) (stack : List U256) (size : Nat)
    (facts : List (Nat × ByteArray)) (storages : Storages) : Prop :=
  ∃ (m : Evm fork M) (state : TransactionState) (substate : Substate) (returnData : ByteArray),
    KnownAny CODE message pc stack size facts state substate returnData m ∧ RunsTo message.gas m s ∧
      Leaves message.currentTarget storages entry state ∧ substate.logs = entrySubstate.logs

/-- A run may forget and reorder what it knows of memory. -/
theorem Running.mono (running : Running message entry entrySubstate s pc stack size facts
      storages) (known : ∀ fact ∈ facts', fact ∈ facts) :
    Running message entry entrySubstate s pc stack size facts' storages := by
  obtain ⟨m, state, substate, returnData, at0, rest⟩ := running
  exact ⟨m, state, substate, returnData, fun g => (at0 g).mono known, rest⟩

/-- A run that does not fail quietly passes a step of the code, and goes on after it.

The step may change the state, or be stuck. -/
theorem Running.step (hpos : pc ∈ opcodePositions CODE)
    -- The step runs from every state with these storages, under every counter with `k` gas.
    (h : ∀ state substate returnData gas, Leaves message.currentTarget storages entry state →
      k ≤ gas → HoareG fork
        (Known CODE message pc stack size facts gas state substate returnData)
        fun z => Checked passed (fun z => ∃ g after afterLogs,
          Leaves message.currentTarget storages' entry after ∧ afterLogs.logs = substate.logs ∧
          Known CODE message pc' stack' size' facts' g after afterLogs returnData z) z ∨ Stuck z)
    (running : Running message entry entrySubstate s pc stack size facts storages)
    (hok : ¬QuietFail s) :
    passed ∧ Running message entry entrySubstate s pc' stack' size' facts' storages' := by
  obtain ⟨m, state, substate, returnData, known, runs, leaves, logs⟩ := running
  obtain ⟨ok, m', after, afterLogs, ⟨leaves', logs'⟩, known', runs'⟩ := stepped_next
    (kept := fun after afterLogs => Leaves message.currentTarget storages' entry after ∧
      afterLogs.logs = substate.logs) hpos
    (fun gas enough => Triple.consequence (h state substate returnData gas leaves enough)
      (fun _ h => h) fun _ hz => hz.imp_left fun hz =>
        hz.imp (And.imp_right fun ⟨g, after, afterLogs, a, b, c⟩ =>
          ⟨g, after, afterLogs, ⟨a, b⟩, c⟩) id) known runs hok
  exact ⟨ok, m', after, afterLogs, returnData, known', runs', leaves', logs'.trans logs⟩

/-- A run that does not fail quietly passes a check that keeps the state, and goes on after it. -/
theorem Running.check {spent : Nat} (hpos : pc ∈ opcodePositions CODE)
    (h : ∀ state substate returnData gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      (Checked passed fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z))
    (running : Running message entry entrySubstate s pc stack size facts storages)
    (hok : ¬QuietFail s) :
    passed ∧ Running message entry entrySubstate s pc' stack' size' facts' storages :=
  running.step hpos (fun state substate returnData gas leaves enough =>
    Triple.consequence (h state substate returnData gas enough) (fun _ h => h) fun _ hz =>
      .inl (hz.imp (And.imp_right fun ⟨g, _, known⟩ => ⟨g, _, _, leaves, rfl, known⟩) id)) hok

/-- A run that does not fail quietly goes on after steps that check nothing and keep the state. -/
theorem Running.run {spent : Nat} (hpos : pc ∈ opcodePositions CODE)
    (h : ∀ state substate returnData gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => ∃ g, gas ≤ g + spent ∧
        Known CODE message pc' stack' size' facts' g state substate returnData z)
    (running : Running message entry entrySubstate s pc stack size facts storages)
    (hok : ¬QuietFail s) :
    Running message entry entrySubstate s pc' stack' size' facts' storages :=
  (running.check (passed := True) hpos (fun state substate returnData gas enough =>
    Triple.consequence (h state substate returnData gas enough) (fun _ h => h) fun _ hz =>
      .inl ⟨trivial, hz⟩) hok).2

/-- A run that does not fail quietly ends as the last steps of the code say. -/
theorem Running.ends {Q : TransactionState → Substate → Evm fork Nat → Prop}
    (hpos : pc ∈ opcodePositions CODE)
    (h : ∀ state substate returnData gas, k ≤ gas → HoareG fork
      (Known CODE message pc stack size facts gas state substate returnData)
      fun z => (z.running = false ∧ Q state substate z) ∨ Stuck z)
    (running : Running message entry entrySubstate s pc stack size facts storages)
    (hok : ¬QuietFail s) :
    ∃ state substate gas, Leaves message.currentTarget storages entry state ∧
      substate.logs = entrySubstate.logs ∧ Q state substate (asCounter s gas) := by
  obtain ⟨m, state, substate, returnData, known, ⟨within, hs⟩, leaves, logs⟩ := running
  rcases meter_step (Q := Q state substate) (R := fun _ => False)
      (Triple.exists_pre fun gas => Triple.pure_pre fun enough => Triple.consequence
        (h state substate returnData gas enough) (fun _ h => h) fun _ h => h.imp id .inl)
      (known.cofinal supportedCode_CODE hpos) within hs hok with ends | ⟨_, never, -⟩
  · obtain ⟨gas, -, ended⟩ := ends 0
    exact ⟨state, substate, gas, leaves, logs, ended⟩
  · obtain ⟨_, -, never⟩ := never 0
    exact never.elim

/-! ## Storage -/

/-- A run that does not fail quietly passes a write to the storage of the contract. -/
theorem Running.sstore (hfork : .berlin ≤ fork) (apart : REGISTRY_ADDRESS ≠ message.currentTarget)
    (hpos : pc ∈ opcodePositions CODE) (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x55)
    {key new : U256}
    (running : Running message entry entrySubstate s pc (key :: new :: stack) size facts
      storages) (hok : ¬QuietFail s) :
    message.isStatic = false ∧ Running message entry entrySubstate s (pc + 1) stack size facts
      { storages with own := setSlot storages.own key new } := by
  refine running.step (k := 25000 * storageGasScale fork) hpos
    (fun state substate returnData gas leaves enough => ?_) hok
  by_cases bad : message.isStatic = true ∨ state.getAccountOptional message.currentTarget = none
  · exact Triple.consequence (sstore_known_stuck hlt hbyte bad) (fun _ h => h) fun _ => .inr
  · simp only [not_or, Bool.not_eq_true] at bad
    refine Triple.consequence (sstore_run hfork hlt hbyte bad.1
      (Option.isSome_iff_ne_none.mpr bad.2) enough) (fun _ h => h) ?_
    rintro z ⟨g, after, afterLogs, -, writes, logs, known⟩
    refine .inl (.inl ⟨bad.1, g, after, afterLogs, leaves.writesOwn apart ?_, logs, known⟩)
    rwa [leaves.own] at writes

/-- A run that does not fail quietly passes the count of a payment, which admits it. -/
theorem Running.counted {start : Nat} {role : Role} (hfork : .shapella ≤ fork)
    (apart : REGISTRY_ADDRESS ≠ message.currentTarget) (counts : CountAt CODE start role)
    (running : Running message entry entrySubstate s start [] size facts storages)
    (hok : ¬QuietFail s) :
    storages.Admits role ∧ message.isStatic = false ∧
      Running message entry entrySubstate s (start + COUNT_SIZE) [] size facts
        (storages.count role) := by
  have h := counts.block
  obtain ⟨admits, running⟩ := running.step (k := 4500) (passed := storages.Admits role)
    (storages' := storages) (pc' := start + 23) (size' := size) (facts' := facts)
    (stack' := [role.countSlot, storages.own role.countSlot + 1])
    (counts.resume 0 (by simp)) (fun state substate returnData gas leaves enough =>
      Triple.consequence (count_run counts rejects_code hfork enough) (fun _ h => h) fun z hz => by
        rw [leaves.own] at hz
        exact .inl (hz.imp (And.imp_right fun ⟨g, after, afterLogs, _, reads, logs, known⟩ =>
          ⟨g, after, afterLogs, leaves.readsAs reads, logs, known⟩) id)) hok
  refine ⟨admits, running.sstore (Nat.le_trans (by decide) hfork) apart
    (counts.resume 23 (by simp)) ?_ ?_ hok⟩
  · block_code h COUNT
  · block_code h COUNT

end DepositFv
