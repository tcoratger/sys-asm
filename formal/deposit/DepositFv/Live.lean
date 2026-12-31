module

public import DepositFv.HandlerLiveness
public import DepositFv.LiveMeter
public import DepositFv.Safe

/-!
# Liveness: a request that the contract accepts succeeds, with enough gas

- The verifier is assumed to accept each proof within a gas limit.
- Safety then says what the call did, so these theorems only say that it ends with no error.
- So a call with enough gas succeeds exactly when the specification accepts its request.
- A request that writes also needs a frame that is not static.
- They hold for both meters: one counter before Glamsterdam, and the meter of state gas from it.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state entry : TransactionState}
  {substate entrySubstate : Substate} {verifierCode : ByteArray} {request : Request} {limit : Nat}

/-- **The gas that covers any call**, for a verifier within `limit` gas.

A call keeps one 64th of the gas of its caller, by [EIP-150][eip-150], so `limit / 63` is added.

[eip-150]: https://eips.ethereum.org/EIPS/eip-150 -/
def callGas (fork : Fork) (limit : Nat) : Nat :=
  -- Two new storage slots at most: the count, then the word of the key in the registry.
  limit + limit / 63 + 52000 * storageGasScale fork + 60000

/-- The frame of an accepted request, from the state that the message enters, stops with no error.

It has the gas that covers any call, under one counter. -/
private theorem live_run {M : Type} [GasMeter M] [LawfulGasMeter M] {gas : Nat}
    (hfork : .shapella ≤ fork) (runs : RegistryRuns M fork)
    -- A message starts with its gas as the gas left.
    (full : ∀ gas reservoir : Nat,
      GasMeter.gasLeft (GasMeter.start (Meter := M) gas reservoir) = gas)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The input encodes the request.
    (decoded : decode message.calldata = some request)
    -- The frame starts from the state after the value reached the contract.
    (entered : Entered fork message state substate entry entrySubstate)
    -- The account of the contract exists.
    (present : (entry.getAccountOptional message.currentTarget).isSome = true)
    -- The contract accepts the request, with a verifier within `limit` gas.
    (accepted : request.Accepted (contextOf message (VerifierAnswers M fork verifierCode limit))
      (storagesOf entry message.currentTarget))
    -- A request that writes needs a frame that may write.
    (writable : request.writes = true → message.isStatic = false)
    -- One more frame is not too deep.
    (depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is enough, and fits a word.
    (hgas : callGas fork limit ≤ gas) (hlt : gas < 2 ^ 256) :
    SpecOn fork (Answering M) (Asked M)
      (At CODE message 0 [] .empty gas entry entrySubstate .empty) fun z => z.error = none := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  have ready : Ready M message entry verifierCode :=
    ⟨hfork, { installed with
      verifier := getCode_entered paris entered installed.verifier
      registry := getCode_entered paris entered installed.registry }, present, depth, runs, full⟩
  exact (frame_completes ready decoded accepted writable entry entrySubstate .empty gas (.refl _ _)
    (by unfold callGas at hgas; unfold handlerGas; omega) hlt).consequence
      (fun _ => known_of_at_empty) fun _ h => h

/-! ## An accepted request succeeds -/

/-- **A request that the contract accepts succeeds**, under one counter of gas. -/
theorem call_live {held : message.gas ≤ message.gas}
    -- A fork with PUSH0.
    (hfork : .shapella ≤ fork)
    -- The message runs the code of the contract, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The input encodes the request.
    (decoded : decode message.calldata = some request)
    -- The frame starts from the state after the value reached the contract.
    (entered : Entered fork message state substate entry entrySubstate)
    -- The account of the contract exists.
    (present : (entry.getAccountOptional message.currentTarget).isSome = true)
    -- The contract accepts the request, with a verifier within `limit` gas.
    (accepted : request.Accepted (contextOf message (VerifierAnswers Nat fork verifierCode limit))
      (storagesOf entry message.currentTarget))
    -- A request that writes needs a frame that may write.
    (writable : request.writes = true → message.isStatic = false)
    -- One more frame is not too deep.
    (depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is enough, and fits a word.
    (hgas : callGas fork limit ≤ message.gas) (hlt : message.gas < 2 ^ 256) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate message.gas held =
      .ok ended ∧ ended.val.error = none :=
  live_of_spec hcode hself entered hlt (live_run hfork (registryRuns_nat hfork) (fun _ _ => rfl)
    installed decoded entered present accepted writable depth hgas hlt)

/-- **A request that the contract accepts succeeds**, under the meter of state gas. -/
theorem call_live_meter {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with PUSH0.
    (hfork : .shapella ≤ fork)
    -- The message runs the code of the contract, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The input encodes the request.
    (decoded : decode message.calldata = some request)
    -- The frame starts from the state after the value reached the contract.
    (entered : Entered fork message state substate entry entrySubstate)
    -- The account of the contract exists.
    (present : (entry.getAccountOptional message.currentTarget).isSome = true)
    -- The contract accepts the request, with a verifier within `limit` gas.
    (accepted : request.Accepted
      (contextOf message (VerifierAnswers StateGasMeter fork verifierCode limit))
      (storagesOf entry message.currentTarget))
    -- A request that writes needs a frame that may write.
    (writable : request.writes = true → message.isStatic = false)
    -- One more frame is not too deep.
    (depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The regular gas is enough, and the gas of the message fits a word.
    (hgas : callGas fork limit ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256) :
    ∃ ended, processMessage fork message state substate meter held = .ok ended ∧
      ended.val.error = none :=
  live_of_spec_meter hcode hself entered hlt supportedCode_CODE (live_run hfork
    (registryRuns_meter hfork) (fun _ _ => rfl) installed decoded entered present accepted writable
    depth hgas
    -- The gas left in the meter is at most the gas of the message, which fits a word.
    (Nat.lt_of_le_of_lt (Nat.le_trans (LawfulGasMeter.gasLeft_le_gasHeld meter) held) hlt))

/-! ## A call succeeds exactly for an accepted request -/

/-- A request accepted with some answers of the verifier is accepted with any that cover them. -/
theorem Request.Accepted.mono {first second : ByteArray → Prop} {storages : Storages}
    -- Only the inputs that the contract builds matter.
    (covers : ∀ role config proof, first (verifierInput role (chainIdWord message) config proof) →
      second (verifierInput role (chainIdWord message) config proof))
    (accepted : request.Accepted (contextOf message first) storages) :
    request.Accepted (contextOf message second) storages := by
  cases request with
  | deposit => exact accepted.imp_right (And.imp_right (And.imp_left (covers _ _ _)))
  | preregister =>
    exact accepted.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_left
      (covers _ _ _)))))
  | _ => exact accepted

/-- An input that encodes a request has a size that fits a word. -/
private theorem size_lt_of_decode {input : ByteArray} (decoded : decode input = some request) :
    input.size < 2 ^ 256 := by
  have large : ∀ role : Role, role.configSize ≤ 108 := fun role => by cases role <;> decide
  rcases decode_cases decoded with ⟨role, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ |
    ⟨-, -, h⟩ | h
  · have := large role
    rw [h, PROOF_SIZE]
    omega
  all_goals rw [h]; decide

/-- A call that succeeds had a request that the contract accepts, in a frame that suits it. -/
private theorem accepted_of_safe {M : Type} [GasMeter M] [LawfulGasMeter M] {ended : Evm fork M}
    (safe : Safe message state substate verifierCode ended) (ok : ended.error = none)
    (decoded : decode message.calldata = some request)
    (entered : Entered fork message state substate entry entrySubstate) :
    request.Accepted (contextOf message (VerifierAccepts M message entry verifierCode))
        (storagesOf entry message.currentTarget) ∧
      (request.writes = true → message.isStatic = false) := by
  obtain ⟨entry', _, request', entered', fulfilled⟩ := safe.1 ok
  obtain rfl : request = request' := Option.some.inj (decoded.symm.trans fulfilled.decoded)
  obtain ⟨rfl, -⟩ := entered.unique entered'
  exact ⟨fulfilled.accepted, fulfilled.writable⟩

/-- **A call with enough gas succeeds exactly when the contract accepts its request.**

A static call can only read the capacity.

It holds under one counter of gas. -/
theorem succeeds_iff_accepted {held : message.gas ≤ message.gas}
    -- A fork with PUSH0.
    (hfork : .shapella ≤ fork)
    -- The message runs the code of the contract, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The input encodes the request.
    (decoded : decode message.calldata = some request)
    -- The frame starts from the state after the value reached the contract.
    (entered : Entered fork message state substate entry entrySubstate)
    -- The account of the contract exists.
    (present : (entry.getAccountOptional message.currentTarget).isSome = true)
    -- For an input that the contract builds, an answer with some gas needs at most `limit` gas.
    (answers : ∀ role config proof,
      VerifierAccepts Nat message entry verifierCode
          (verifierInput role (chainIdWord message) config proof) →
        VerifierAnswers Nat fork verifierCode limit
          (verifierInput role (chainIdWord message) config proof))
    -- One more frame is not too deep.
    (depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas is enough, and fits a word.
    (hgas : callGas fork limit ≤ message.gas) (hlt : message.gas < 2 ^ 256) :
    (∃ ended, processMessage (Meter := Nat) fork message state substate message.gas held =
        .ok ended ∧ ended.val.error = none) ↔
      request.Accepted (contextOf message (VerifierAccepts Nat message entry verifierCode))
        (storagesOf entry message.currentTarget) ∧
      -- A request that writes needs a frame that may write.
      (request.writes = true → message.isStatic = false) :=
  ⟨fun ⟨_, run, ok⟩ => accepted_of_safe
      (call_safe_meter hfork hcode hself (size_lt_of_decode decoded) installed run) ok decoded
      entered,
    fun ⟨accepted, writable⟩ => call_live hfork hcode hself installed decoded entered present
      (accepted.mono answers) writable depth hgas hlt⟩

/-- **A call with enough gas succeeds exactly when the contract accepts its request.**

A static call can only read the capacity.

It holds under the meter of state gas, which EthLib runs from Glamsterdam. -/
theorem succeeds_iff_accepted_meter {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- A fork with PUSH0.
    (hfork : .shapella ≤ fork)
    -- The message runs the code of the contract, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- The verifier and the registry are where the contract calls them.
    (installed : Installed message state verifierCode)
    -- The input encodes the request.
    (decoded : decode message.calldata = some request)
    -- The frame starts from the state after the value reached the contract.
    (entered : Entered fork message state substate entry entrySubstate)
    -- The account of the contract exists.
    (present : (entry.getAccountOptional message.currentTarget).isSome = true)
    -- For an input that the contract builds, an answer with some gas needs at most `limit` gas.
    (answers : ∀ role config proof,
      VerifierAccepts StateGasMeter message entry verifierCode
          (verifierInput role (chainIdWord message) config proof) →
        VerifierAnswers StateGasMeter fork verifierCode limit
          (verifierInput role (chainIdWord message) config proof))
    -- One more frame is not too deep.
    (depth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The regular gas is enough, and the gas of the message fits a word.
    (hgas : callGas fork limit ≤ meter.gasLeft) (hlt : message.gas < 2 ^ 256) :
    (∃ ended, processMessage fork message state substate meter held = .ok ended ∧
        ended.val.error = none) ↔
      request.Accepted
        (contextOf message (VerifierAccepts StateGasMeter message entry verifierCode))
        (storagesOf entry message.currentTarget) ∧
      -- A request that writes needs a frame that may write.
      (request.writes = true → message.isStatic = false) :=
  ⟨fun ⟨_, run, ok⟩ => accepted_of_safe
      (call_safe_meter hfork hcode hself (size_lt_of_decode decoded) installed run) ok decoded
      entered,
    fun ⟨accepted, writable⟩ => call_live_meter hfork hcode hself installed decoded entered present
      (accepted.mono answers) writable depth hgas hlt⟩

end DepositFv
