module

public import SystemRegistryFv.Safe
public import SystemRegistryFv.SplitSteps

/-!
# With enough gas, a call that may make its write never aborts

- It ends with no error exactly when the specification accepts, with its effect.
- Otherwise it reverts with no output, and the state reads as before the call.
- For a read, or a rejected call, 3,000 gas suffices, in a static frame too.
- A write needs a frame that may write, and the gas of one SSTORE besides.
- From Glamsterdam, the state gas of the write may come from the reservoir.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate}

/-! ## From the frame to the message -/

section Message

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- A message ends as the specification says when its frame does.

- With no value, the frame starts from the state of the message.
- With a value, the specification rejects, and the frame does so from any state. -/
theorem endsAs_of_frame {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .paris ≤ fork) (hself : precompileAddress fork message = none)
    (hmove : ValueMoves message state)
    (hframe : ∀ S ss, (message.value = 0 → S = state ∧ ss = substate) →
      ∃ stopped : Evm fork Meter,
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message S ss meter) held = .ok stopped ∧
        EndsAs (callOf message S) message S ss stopped) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      EndsAs (callOf message state) message state substate ended.val := by
  have hstart := startState_of_paris hfork message state
  -- The end of the message, from the run of its frame.
  have finish : ∀ {S ss}, (message.value = 0 → S = state ∧ ss = substate) →
      (∀ {result : Except EvmError (Evm fork Meter)},
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message S ss meter) held = result →
        (processMessage fork message state substate meter held).map Subtype.val =
          result.map (rollbackOnError state)) →
      ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
        EndsAs (callOf message state) message state substate ended.val := by
    intro S ss hval hmap
    obtain ⟨stopped, hrun, hends⟩ := hframe S ss hval
    obtain ⟨ended, hended, hroll⟩ := processMessage_of_runFrame hmap hrun
    refine ⟨ended, hended, ?_⟩
    have hblock := blockState_processMessage hended
    rw [hroll] at hblock ⊢
    -- A call that the specification rejects reverts, and the rollback restores the state.
    have rejected : callOf message state = none → callOf message S = none →
        EndsAs (callOf message state) message state substate (rollbackOnError state stopped) := by
      intro h0 h1
      rw [h1] at hends
      rw [h0]
      simp only [rollbackOnError, hends.1, Option.isSome_some, ite_true] at hblock ⊢
      exact ⟨rfl, hends.2.1, TransactionState.readsAs_restoreTxState hblock⟩
    by_cases hv : message.value = 0
    · obtain ⟨rfl, rfl⟩ := hval hv
      rcases hcall : callOf message S with _ | outcome
      · exact hcall ▸ rejected hcall hcall
      · rw [hcall] at hends
        simp only [rollbackOnError, hends.1, Option.isSome_none, Bool.false_eq_true, ite_false]
        exact hends
    · have none_of : ∀ T, callOf message T = none := fun T => by
        rw [callOf, call, ite_eq_left hv]
      exact rejected (none_of _) (none_of _)
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨moved, hmoved⟩ := hmove transfers.1 transfers.2
    exact finish (fun hv => absurd hv transfers.2)
      fun h => processMessage_map_val_value transfers hmoved hself h
  · exact finish (fun _ => ⟨hstart, rfl⟩) fun h => processMessage_map_val transfers hself h

end Message

/-- A call from another state is not blocked, and needs no more gas, when the values agree. -/
theorem not_blocked_and_gasSuffices_of_value {S : TransactionState}
    (hfree : ¬Blocked message state)
    (hgas : GasSuffices message state gas) (hval : message.value = 0 → S = state) :
    ¬Blocked message S ∧ GasSuffices message S gas := by
  by_cases hv : message.value = 0
  · rw [hval hv]
    exact ⟨hfree, hgas⟩
  · have hnone : ¬Writes message S := fun ⟨_, h, _⟩ => by
      rw [callOf, call, ite_eq_left hv] at h
      cases h
    exact ⟨fun h => hnone h.2, hgas.1, fun h => absurd h hnone⟩

/-! ## Under one counter of gas -/

/-- **With enough gas, a call that is not blocked ends as the specification says.**

It runs one gas counter, which is the meter of the forks before Glamsterdam. -/
theorem call_live
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- An accepted write is in a frame that is not static, of an account that exists.
    (hfree : ¬Blocked message state)
    -- 3,000 gas, and the gas of one SSTORE for an accepted write.
    (hgas : GasSuffices message state message.gas)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      EndsAs (callOf message state) message state substate ended.val := by
  refine endsAs_of_frame (Nat.le_trans (by decide) hfork) hself hmove fun S ss hval => ?_
  obtain ⟨free, enough⟩ := not_blocked_and_gasSuffices_of_value hfree hgas fun hv => (hval hv).1
  -- With no blocked write, the frame is never stuck.
  have hspec : SpecG fork (At CODE message 0 [] .empty message.gas S ss .empty)
      (EndsAs (callOf message S) message S ss) :=
    Triple.consequence (runtime_run hfork hdata enough) (fun _ h => h) fun _ h =>
      h.elim (fun h => ⟨h.1, h.2.2⟩) fun h => absurd h.2 free
  exact hspec.toSpec.runFrame (at_startFrame hcode S ss) (Nat.le_refl _)

/-! ## Under the state gas meter -/

/-- A frame that ends as the specification says has no error, or a revert. -/
theorem EndsAs.carried {outcome : Option Outcome} {low : Evm fork Nat}
    (h : EndsAs outcome message state substate low) : Carried low.error := by
  unfold EndsAs at h
  split at h
  · exact .inl h.1
  · exact .inr h.1

/-- A frame under the state gas meter ends as the frame that it follows. -/
theorem EndsAs.follows {outcome : Option Outcome} {low : Evm fork Nat}
    {high : Evm fork StateGasMeter} (h : EndsAs outcome message state substate low)
    (follows : FollowsMeter low high) : EndsAs outcome message state substate high := by
  obtain ⟨_, -, rfl⟩ := follows
  unfold EndsAs at h ⊢
  split at h <;> exact h

/-- **With enough gas left in any state gas meter, a call ends as the specification says.**

The bound is on the gas left, and the reservoir is any. -/
theorem call_live_meter {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    (hdata : message.calldata.size < 2 ^ 256) (hfree : ¬Blocked message state)
    -- The gas left covers the call, with the state gas of its write.
    (hgas : GasSuffices message state meter.gasLeft)
    -- The gas of the message fits a word.
    (hlt : message.gas < 2 ^ 256) (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      EndsAs (callOf message state) message state substate ended.val := by
  refine endsAs_of_frame (Nat.le_trans (by decide) hfork) hself hmove fun S ss hval => ?_
  obtain ⟨free, enough⟩ := not_blocked_and_gasSuffices_of_value hfree hgas fun hv => (hval hv).1
  have hspec : SpecG fork (At CODE message 0 [] .empty meter.gasLeft S ss .empty)
      (EndsAs (callOf message S) message S ss) :=
    Triple.consequence (runtime_run hfork hdata enough) (fun _ h => h) fun _ h =>
      h.elim (fun h => ⟨h.1, h.2.2⟩) fun h => absurd h.2 free
  obtain ⟨stopped, hrun, low, hends, follows⟩ := runFrame_covered_noMessage
    (SpecOn.of_spec hspec.toSpec) (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
    (fun _ h => h.carried)
    (covered_startFrame_from hcode S ss (Nat.lt_of_le_of_lt held hlt)) held
  exact ⟨stopped, hrun, hends.follows follows⟩

/-! ## From Glamsterdam, with execution gas and reservoir apart -/

/-- The execution gas of a call that writes: 3,000 up to the write, and 12,100 for SSTORE.

From Glamsterdam, [EIP-8038][eip-8038] prices SSTORE at 12,100 at most.

That is 2,100 for a cold access, and 10,000 for a write.

[eip-8038]: https://eips.ethereum.org/EIPS/eip-8038 -/
def WRITE_EXECUTION_GAS : Nat := 15100

/-- From Glamsterdam, the meter covers a call, with the state gas of a write apart.

- The gas left covers the execution gas.
- With the reservoir less the spill, it also covers the state gas of one new slot. -/
def MeterSuffices (message : Message fork) (state : TransactionState) (meter : StateGasMeter) :
    Prop :=
  3000 ≤ meter.gasLeft ∧ (Writes message state →
    WRITE_EXECUTION_GAS ≤ meter.gasLeft ∧ WRITE_EXECUTION_GAS + STORAGE_SET_STATE_GAS ≤
      meter.gasLeft + (meter.reservoir - meter.spill))

/-- Writes that change no word of the target keep the fresh slots. -/
theorem freshSlots_of_writesStorage_self {S : TransactionState} {target : Address}
    (hstate : WritesStorage target (storageOf state target) state S)
    (horiginal : S.getStorageOriginal = state.getStorageOriginal) :
    S.freshSlots = state.freshSlots := by
  refine freshSlots_congr (fun address key => ?_) fun _ _ => by rw [horiginal]
  by_cases h : address = target
  · subst h
    simpa only [storageOf, U256.toBeBytes_fromBeBytes] using hstate.1 (U256.fromBeBytes key)
  · exact hstate.2.1 _ _ h

/-- The run of a frame under the state gas meter, with execution gas and reservoir apart. -/
theorem frame_split {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hfork : .glamsterdam ≤ fork) (hcode : message.code = CODE)
    (hdata : message.calldata.size < 2 ^ 256) (hfree : ¬Blocked message state)
    (hgas : MeterSuffices message state meter) (hlt : message.gas < 2 ^ 256) :
    ∃ stopped : Evm fork StateGasMeter,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate meter) held = .ok stopped ∧
      EndsAs (callOf message state) message state substate stopped := by
  have hsh : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  -- Up to the write, or to the end, under one counter, carried to the meter.
  obtain ⟨after, reach, ⟨low, hq, covers⟩, hledger, hkept⟩ := lift_split hfork
    (run_to_store (returnData := .empty) hsh hdata hgas.1)
    (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
    (fun _ h => h.elim (fun h => h.2.2.carried) fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hat⟩ => .inl hat.2.2.2.2.2.2.2.2.1)
    (covered_startFrame_from hcode state substate (Nat.lt_of_le_of_lt held hlt))
    (by show LedgerCode message.code = true; rw [hcode]; exact ledgerCode_CODE) held
  have hrun := runFrame_eq_of_reaches (runChild := processRunner fork message.gas)
    StepBy.gasHeld_le StepBy.runFrame_eq reach held
  rcases hq with ⟨hstop, -, hends⟩ | hstore
  · -- A call that writes nothing stops as the frame under one counter.
    have follows := covers.followsMeter_of_stopped hstop
    refine ⟨after, hrun.trans (runFrame_of_running_eq_false ?_), hends.follows follows⟩
    obtain ⟨_, -, rfl⟩ := follows
    exact hstop
  obtain ⟨slot, word, hcall, pc, g, S, ss, rd, ⟨hlt', hbyte⟩, ⟨hlt'', hbyte'⟩, hg, hstate,
    horiginal, -, hat⟩ := hstore
  have writes : Writes message state := ⟨_, hcall, rfl⟩
  obtain ⟨hexec, hstateGas⟩ := hgas.2 writes
  unfold WRITE_EXECUTION_GAS at hexec hstateGas
  have hfree' : ¬CannotWrite message state := fun h => hfree ⟨h, writes⟩
  have hstatic : message.isStatic = false := by
    cases h : message.isStatic
    · rfl
    · exact absurd (.inl h) hfree'
  obtain ⟨m, hle, rfl⟩ := covers.followsMeter (op := .sstore)
    (by rw [hat.1, hat.2.2.2.1]
        simp only [EthLib.Base.byteAtOrZero, dite_eq_left hlt', hbyte]
        decide) rfl
  have hlow : low.gas = g := hat.2.2.2.2.2.2.1
  have hS : low.state = S := hat.2.2.2.2.2.2.2.2.2.2.1
  -- The reads up to the write keep the fresh slots, so the reservoir stays.
  have hres : meter.reservoir - meter.spill ≤ m.reservoir := by
    refine reservoir_le_of_ledger (n := state.freshSlots.card) ?_ hkept
    have h := hledger hat.2.2.2.2.2.2.2.2.1
    unfold slotLedger at h
    simp only [withStateGas, hS, freshSlots_of_writesStorage_self hstate horiginal] at h
    exact h
  have hat' : AtWithBudget CODE message pc [slot, word] low.memory.size 1 12100
      (withStateGas low m) := by
    refine ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, rfl, hat.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
    · simp only [withStateGas, hS]
      rw [hstate.2.2.1]
      exact Option.isSome_iff_ne_none.mpr fun h => hfree' (.inr h)
    · simp only [withStateGas]
      omega
    · simp only [withStateGas]
      omega
  -- SSTORE and STOP run to the end with no error.
  obtain ⟨stopped, reach2, hstop, herr⟩ :=
    Triple.seq (sstoreS_kept (E' := 0) hfork hlt' hbyte hstatic (Nat.le_refl _))
      (Triple.consequence (stopS hlt'' hbyte') (fun _ h => h.1) fun _ h => h)
      _ ⟨hat', rfl, hat.2.2.2.2.2.2.2.2.2.1⟩
  have hrun' := hrun.trans (runFrame_of_reaches reach2 hstop _)
  -- What the run does is what the specification says.
  refine ⟨stopped, hrun', ?_⟩
  exact ((frame_safe hsh hcode hdata hrun').resolve_left fun h => h.1 herr).2

/-- **From Glamsterdam, a call ends as the specification says on its execution gas alone.**

The state gas of its write may come from the reservoir, by EIP-8037. -/
theorem call_live_split {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with the state gas of EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- An accepted write is in a frame that is not static, of an account that exists.
    (hfree : ¬Blocked message state)
    -- 3,000 gas left; for an accepted write 15,100, and 97,920 more with the reservoir.
    (hgas : MeterSuffices message state meter)
    -- The gas of the message fits a word.
    (hlt : message.gas < 2 ^ 256)
    -- A message with value moves it, as the caller checked the balance.
    (hmove : ValueMoves message state) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      EndsAs (callOf message state) message state substate ended.val := by
  refine endsAs_of_frame (Nat.le_trans (by decide) hfork) hself hmove fun S ss hval => ?_
  refine frame_split hfork hcode hdata ?_ ?_ hlt
  · exact (not_blocked_and_gasSuffices_of_value (gas := 25000 * storageGasScale fork + 3000) hfree
      ⟨by omega, fun _ => Nat.le_refl _⟩ fun hv => (hval hv).1).1
  · by_cases hv : message.value = 0
    · rw [(hval hv).1]
      exact hgas
    · refine ⟨hgas.1, fun ⟨_, h, _⟩ => ?_⟩
      rw [callOf, call, ite_eq_left hv] at h
      cases h

/-! ## Acceptance -/

/-- A frame that ends as the specification says has no error exactly when it accepts. -/
theorem EndsAs.error_eq_none_iff {outcome : Option Outcome} {Meter : Type} [GasMeter Meter]
    {ended : Evm fork Meter} (h : EndsAs outcome message state substate ended) :
    ended.error = none ↔ outcome.isSome := by
  unfold EndsAs at h
  split at h <;> simp only [Option.isSome_some, Option.isSome_none]
  · exact iff_of_true h.1 trivial
  · exact iff_of_false (by rw [h.1]; nofun) (by simp)

end SystemRegistryFv
