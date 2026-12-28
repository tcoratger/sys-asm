module

public import SystemRegistryFv.Live

/-!
# Who can change the registry, and who can read it

- A slot changes only by an enabled writer that sets its key, or by the system caller.
- Anyone can read a value, from a static frame too, with 3,000 gas.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-- The two calls that may write a word at a slot. -/
def MayWrite (caller : Address) (input : ByteArray) (read : U256 → U256) (slot word : U256) :
    Prop :=
  -- An enabled writer sets the value of a key.
  (∃ key, decode input = some (.setValue key word) ∧ slot = valueSlot key ∧
    read (authoritySlot caller) = 1) ∨
  -- The system caller sets a grant, to 1 or 0.
  ∃ writer enabled, decode input = some (.setAuthority writer enabled) ∧
    slot = authoritySlot writer ∧ word = (if enabled then 1 else 0) ∧ caller = SYSTEM_ADDRESS

/-- An accepted call that writes is one of the two, with no value. -/
theorem mayWrite_of_call {caller : Address} {value : U256} {input : ByteArray}
    {read : U256 → U256} {outcome : Outcome} {slot word : U256}
    (hcall : call caller value input read = some outcome)
    (hwrite : outcome.write = some (slot, word)) :
    value = 0 ∧ MayWrite caller input read slot word := by
  unfold call at hcall
  split at hcall
  · cases hcall
  rename_i hvalue
  refine ⟨not_not.mp hvalue, ?_⟩
  obtain ⟨request, hdecode, hmap⟩ := Option.bind_eq_some_iff.mp hcall
  obtain ⟨write, hw, rfl⟩ := Option.map_eq_some_iff.mp hmap
  cases hwrite
  cases request with
  | getValue key => cases hw
  | setValue key value =>
    simp only [Request.write] at hw
    split at hw
    · rename_i hgrant
      cases hw
      exact .inl ⟨key, hdecode, rfl, hgrant⟩
    · cases hw
  | setAuthority writer enabled =>
    simp only [Request.write] at hw
    split at hw
    · rename_i hcaller
      cases hw
      exact .inr ⟨writer, enabled, hdecode, rfl, rfl, hcaller⟩
    · cases hw

/-- **A call changes a slot only if its caller may write it, and changes no other storage.** -/
theorem changes_only_authorized
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256) :
    -- Under the meter of the fork, at any gas, take any frame that the message ends with.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      ended, processMessage fork message state substate meter held = .ok ended →
        -- A slot of the registry that changes is one that the caller may write.
        (∀ slot, storageOf ended.val.state message.currentTarget slot ≠
            storageOf state message.currentTarget slot →
          -- Such a call has no error and no value, in a frame that is not static.
          ended.val.error = none ∧ message.value = 0 ∧ message.isStatic = false ∧
            MayWrite message.caller message.calldata (storageOf state message.currentTarget) slot
              (storageOf ended.val.state message.currentTarget slot)) ∧
        -- The storage of every other account stays.
        ∀ other key, other ≠ message.currentTarget →
          ended.val.state.getStorage other key = state.getStorage other key := by
  refine withForkMeter_of fun Meter _ _ meter held ended hrun => ?_
  have hsafe := call_safe_meter hfork hcode hself hdata hrun
  by_cases herr : ended.val.error = none
  · obtain ⟨outcome, hcall, ⟨-, -, hw, -⟩, hstatic⟩ := hsafe.1 herr
    refine ⟨fun slot hne => ?_, hw.2.1⟩
    rw [hw.1 slot] at hne ⊢
    unfold Outcome.store at hne ⊢
    rcases hwrite : outcome.write with _ | ⟨written, word⟩
    · simp only [hwrite, ne_eq, not_true_eq_false] at hne
    simp only [hwrite] at hne ⊢
    by_cases hs : slot = written
    · subst hs
      obtain ⟨hvalue, hmay⟩ := mayWrite_of_call hcall hwrite
      simp only [setSlot, ite_true]
      exact ⟨herr, hvalue, hstatic (by rw [hwrite]; rfl), hmay⟩
    · simp only [setSlot, hs, ite_false, ne_eq, not_true_eq_false] at hne
  · -- With an error, every word reads as before the call.
    obtain ⟨-, hreads⟩ := hsafe.2 herr
    exact ⟨fun slot hne => absurd ((hreads.1 _ List.not_mem_nil).2.1 _) hne, fun other key _ =>
      (hreads.1 _ List.not_mem_nil).2.1 _⟩

/-- **At any gas, a call that would write fails in a static frame, with no effect.** -/
theorem static_write_fails
    (hfork : .shapella ≤ fork)
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    (hdata : message.calldata.size < 2 ^ 256)
    -- The frame is static, and the specification accepts a call that writes.
    (hstatic : message.isStatic = true) (hwrites : Writes message state) :
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      ended, processMessage fork message state substate meter held = .ok ended →
        ended.val.error ≠ none ∧ ended.val.output = .empty ∧
          TransactionState.ReadsAs ended.val.state state := by
  refine withForkMeter_of fun Meter _ _ meter held ended hrun => ?_
  have hsafe := call_safe_meter hfork hcode hself hdata hrun
  have herr : ended.val.error ≠ none := fun ok => by
    obtain ⟨outcome, hcall, -, hfree⟩ := hsafe.1 ok
    obtain ⟨other, hother, hw⟩ := hwrites
    rw [hcall] at hother
    cases hother
    rw [hfree hw] at hstatic
    cases hstatic
  exact ⟨herr, hsafe.2 herr⟩

/-- **Anyone can read a value with 3,000 gas, from a static frame too.** -/
theorem read_open {key : U256}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- The input is `getValue(key)`, sent with no value.
    (hvalue : message.value = 0) (hinput : decode message.calldata = some (.getValue key))
    -- The gas is at least 3,000 and fits a word.
    (hgas : 3000 ≤ message.gas) (hlt : message.gas < 2 ^ 256) :
    withForkMeter fork fun Meter =>
      ∃ ended, processMessage (Meter := Meter) fork message state substate = .ok ended ∧
        -- It returns the word at the slot of the key, and writes nothing.
        ended.val.error = none ∧
        ended.val.output = wordBytes (storageOf state message.currentTarget (valueSlot key)) ∧
        ∀ address slot, ended.val.state.getStorage address slot =
          state.getStorage address slot := by
  have hsize : message.calldata.size < 2 ^ 256 := by
    unfold decode at hinput
    dsimp only at hinput
    split at hinput
    · rename_i h
      rw [h.2]
      decide
    · split at hinput
      · cases hinput
      · split at hinput <;> cases hinput
  have hcall : callOf message state = some ⟨none, wordBytes (storageOf state message.currentTarget
      (valueSlot key))⟩ := by
    simp [callOf, call, hvalue, hinput, Request.write, Request.output]
  have hnone : ¬Writes message state := fun ⟨_, h, hw⟩ => by
    rw [hcall] at h
    cases h
    cases hw
  have hmove : ValueMoves message state := fun _ hv => absurd hvalue hv
  -- What the end of the call gives.
  have finish : ∀ {Meter : Type} [GasMeter Meter] {evm : Evm fork Meter},
      EndsAs (callOf message state) message state substate evm → evm.error = none ∧
        evm.output = wordBytes (storageOf state message.currentTarget (valueSlot key)) ∧
        ∀ address slot, evm.state.getStorage address slot = state.getStorage address slot := by
    intro Meter _ evm h
    rw [hcall] at h
    obtain ⟨herr, hout, hw, -⟩ := h
    refine ⟨herr, hout, fun address slot => ?_⟩
    by_cases ha : address = message.currentTarget
    · subst ha
      have := hw.1 (U256.fromBeBytes slot)
      simpa only [storageOf, Outcome.store, U256.toBeBytes_fromBeBytes] using this
    · exact hw.2.1 _ _ ha
  unfold withForkMeter
  split
  · obtain ⟨ended, hrun, hends⟩ := call_live_meter (substate := substate)
      (meter := GasMeter.start message.gas message.reservoir)
      (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) hfork hcode hself hsize
      (fun h => hnone h.2) ⟨hgas, fun h => absurd h hnone⟩ hlt hmove
    exact ⟨ended, hrun, finish hends⟩
  · obtain ⟨ended, hrun, hends⟩ := call_live (substate := substate) hfork hcode hself hsize
      (fun h => hnone h.2) ⟨hgas, fun h => absurd h hnone⟩ hmove
    exact ⟨ended, hrun, finish hends⟩

end SystemRegistryFv
