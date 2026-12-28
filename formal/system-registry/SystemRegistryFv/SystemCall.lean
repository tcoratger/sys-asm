module

public import SystemRegistryFv.Live

/-!
# A block calls the registry as the system caller

- A fork grants writers, and records keys, with system calls of its blocks.
- Each one that the specification accepts succeeds, with its one write of storage.
- It has the 30,000,000 gas of a system call (EIP-4788), whatever the block spends.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Transactions (prepareFirstFrame_of_value_eq_zero processMessageCall
  processMessageCall_unfold)

variable {fork : Fork}

/-- From Paris, a system message ends as the message of its code, when that has no error. -/
theorem processSystemMessage_of_message
    (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : State.BlockState} {target : Address}
    {data code : ByteArray} {Q : TransactionState → TransactionState → ByteArray → Prop}
    -- The account at the target holds the code, which is no delegation indicator.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    (hdelegate : delegatedAddress code = none)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- Every message that such a call starts ends with no error, and meets `Q`.
    (hends : ∀ (message : Message fork) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- It comes from the system address to the contract, with no value, and may write.
      message.caller = SYSTEM_ADDRESS → message.currentTarget = target → message.value = 0 →
      message.isStatic = false → message.calldata = data → message.code = code →
      precompileAddress fork message = none →
      -- It has the meter of a system call, and the gas that the meter holds.
      meter = GasMeter.commit (GasMeter.start SYSTEM_TRANSACTION_GAS (systemReservoir fork)) →
      message.gas = GasMeter.gasHeld meter →
      ∃ ended, processMessage fork message
          ((TransactionState.ofBlock block).recordAccountRead target) substate meter held =
            .ok ended ∧ ended.val.error = none ∧
        Q ((TransactionState.ofBlock block).recordAccountRead target) ended.val.state
          ended.val.output) :
    ∃ out, (processMessageCall (Meter := Meter) env.chainId.toNat
      (systemMessage env target data) (.ofBlock block) (systemSubstate env target)).map
        (fun out => SystemCallOutput.mk out.state out.output out.error) = .ok out ∧
      out.error = none ∧
      Q ((TransactionState.ofBlock block).recordAccountRead target) out.postState
        out.returnData := by
  have hfirst := prepareFirstFrame_of_value_eq_zero (Meter := Meter)
    (chainId := env.chainId.toNat) (message := systemMessage env target data)
    (state := .ofBlock block) (substate := systemSubstate env target) (paid := ∅) rfl rfl
    hcode (fun _ => hdelegate)
  generalize hF : Transactions.FirstFrame.ofMeter (Meter := Meter) _ _ _ _ _ = first at hfirst
  have hpre' : precompileAddress fork first.message = none := by
    subst hF
    simp [Transactions.FirstFrame.ofMeter, precompileAddress, systemMessage,
      Precompiles.isPrecompile, hpre]
  have hstate : first.state = (TransactionState.ofBlock block).recordAccountRead target := by
    subst hF; rfl
  obtain ⟨ended, hc, herr, hq⟩ := hends first.message first.substate first.meter first.held
    (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl)
    (by subst hF; rfl) (by subst hF; rfl) hpre' (by subst hF; rfl) (by subst hF; rfl)
  rw [← hstate] at hc
  have ht : (systemMessage env target data).target = some target := rfl
  simp only [processMessageCall_unfold, hfirst, ht, hc, bind, Except.bind, pure, Except.pure,
    Except.map]
  refine ⟨_, rfl, ?_⟩
  simp only [Transactions.CallOutput.ofFrame, herr, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨trivial, hq⟩

/-- **A system call that the specification accepts succeeds, with its one write of storage.** -/
theorem systemCall_registry
    {env : BlockEnvironment fork} {block : State.BlockState} {target : Address}
    {data : ByteArray} {outcome : Outcome}
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The account at the target holds the runtime code, at no address of a precompile.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok CODE)
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- CALLDATASIZE pushes the size of the data as a word.
    (hdata : data.size < 2 ^ 256)
    -- The specification accepts the data from the system caller, with no value.
    (hcall : call SYSTEM_ADDRESS 0 data (storageOf (.ofBlock block) target) = some outcome) :
    ∃ out, systemCall env block target data = .ok out ∧
      -- The call ends with no error, and returns the output of the specification.
      out.error = none ∧ out.returnData = outcome.output ∧
      -- The contract holds the storage after the write; other storage, accounts and codes stay.
      WritesStorage target (outcome.store (storageOf (.ofBlock block) target)) (.ofBlock block)
        out.postState := by
  have hacc : (((TransactionState.ofBlock block).recordAccountRead target).getAccountOptional
      target).isSome = true :=
    isSome_of_getCode (code := CODE) (by
      rw [CODE, Logic.NatCode.size_ofNat]
      decide) hcode
  let Q : TransactionState → TransactionState → ByteArray → Prop := fun _ post output =>
    output = outcome.output ∧
      WritesStorage target (outcome.store (storageOf (.ofBlock block) target)) (.ofBlock block) post
  -- What the end of a message of the specification gives.
  have finish : ∀ {Meter : Type} [GasMeter Meter] {message : Message fork} {substate : Substate}
      {evm : Evm fork Meter}, message.caller = SYSTEM_ADDRESS → message.currentTarget = target →
      message.value = 0 → message.calldata = data →
      EndsAs (callOf message ((TransactionState.ofBlock block).recordAccountRead target)) message
        ((TransactionState.ofBlock block).recordAccountRead target) substate evm →
      evm.error = none ∧ Q ((TransactionState.ofBlock block).recordAccountRead target) evm.state
        evm.output := by
    intro Meter _ message substate evm h1 h2 h3 h4 h
    have hsame : callOf message ((TransactionState.ofBlock block).recordAccountRead target) =
        some outcome := by
      rw [callOf, h1, h2, h3, h4]
      exact hcall
    rw [hsame] at h
    obtain ⟨herr, hout, hw, -, -⟩ := h
    rw [h2] at hw
    exact ⟨herr, hout, hw⟩
  have free : ∀ {message : Message fork}, message.currentTarget = target →
      message.isStatic = false →
      ¬Blocked message ((TransactionState.ofBlock block).recordAccountRead target) := by
    rintro message h1 h2 ⟨h | h, -⟩
    · rw [h2] at h
      cases h
    · rw [h1] at h
      rw [h] at hacc
      cases hacc
  have hscale := storageGasScale_le fork
  have suffices30M : ∀ message : Message fork, GasSuffices message
      ((TransactionState.ofBlock block).recordAccountRead target) SYSTEM_TRANSACTION_GAS :=
    fun _ => ⟨by decide, fun _ => by unfold SYSTEM_TRANSACTION_GAS; omega⟩
  suffices h : ∃ out, systemCall env block target data = .ok out ∧ out.error = none ∧
      Q ((TransactionState.ofBlock block).recordAccountRead target) out.postState
        out.returnData by
    obtain ⟨out, h1, h2, h3, h4⟩ := h
    exact ⟨out, h1, h2, h3, h4⟩
  by_cases hglam : fork < .glamsterdam
  · rw [systemCall_of_lt_glamsterdam hglam,
      ← systemSubstate_of_lt_glamsterdam (env := env) (target := target) hglam]
    refine processSystemMessage_of_message Nat hcode delegatedAddress_CODE hpre
      fun message substate meter held h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
    change message.gas = meter at h9
    subst h9
    have hgas : message.gas = SYSTEM_TRANSACTION_GAS := h8
    obtain ⟨ended, hrun, hends⟩ := call_live (substate := substate) hfork h6 h7 (h5 ▸ hdata)
      (free h2 h4) (hgas ▸ suffices30M message) fun _ hv => absurd h3 hv
    exact ⟨ended, hrun, finish h1 h2 h3 h5 hends⟩
  · rw [systemCall_of_glamsterdam (Nat.le_of_not_gt hglam)]
    refine processSystemMessage_of_message StateGasMeter hcode delegatedAddress_CODE hpre
      fun message substate meter held h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
    subst h8
    have hgas : message.gas = SYSTEM_TRANSACTION_GAS := h9
    obtain ⟨ended, hrun, hends⟩ := call_live_meter (substate := substate) (held := held) hfork h6
      h7 (h5 ▸ hdata) (free h2 h4) (suffices30M message) (by rw [hgas]; decide)
      fun _ hv => absurd h3 hv
    exact ⟨ended, hrun, finish h1 h2 h3 h5 hends⟩

end SystemRegistryFv
