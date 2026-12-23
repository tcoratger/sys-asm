module

public import PqRegistrationsFv.Validator.Add
public import PqRegistrationsFv.Builder.Add
public import PqRegistrationsFv.Validator.SafeMeter
public import PqRegistrationsFv.Builder.SafeMeter
public import LeanXmssFv.Calls

/-!
# The verifier assumption, discharged by the proof of the leanXMSS verifier

- The verdict of the verifier is the scheme of lean-xmss on the decoded calldata.
- The calldata of the contracts decodes in lean-xmss to the key, the message and the signature.
- The proof of the verifier meets both assumptions of the contracts, for each amount of gas.
- So the proofs of the two add functions hold with no assumption on the verifier.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork}

/-! ## The verdict -/

/-- The verdict of the leanXMSS verifier on calldata.

It accepts calldata that decodes to a signature that leanXMSS accepts. -/
def xmssVerdict (calldata : ByteArray) : Bool :=
  match LeanXmssFv.decode calldata with
  | some call => LeanXmssFv.accepts call
  | none => false

/-- The vendored verifier code is the code that lean-xmss proves. -/
theorem verifier_code_eq : Verifier.CODE = LeanXmssFv.CODE := by
  unfold Verifier.CODE LeanXmssFv.CODE
  congr 1

/-! ## The calldata -/

/-- The list of a byte array has its size. -/
theorem length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [ByteArray.toList_eq_toList_data, Array.length_toList]
  rfl

/-- The calldata of the contracts is the ABI encoding of lean-xmss, byte for byte.

Both transcribe the Solidity ABI of verify, for a 40-byte key and message.
The signature has 2,264 bytes. -/
theorem toList_verifyCalldata {pk signed sig : ByteArray} (hpk : pk.size = 40)
    (hsigned : signed.size = 40) (hsig : sig.size = 2264) :
    (verifyCalldata pk signed sig).toList =
      LeanXmssFv.abiEncode pk.toList signed.toList sig.toList := by
  rw [LeanXmssFv.abiEncode_eq ((length_toList pk).trans hpk)
    ((length_toList signed).trans hsigned) ((length_toList sig).trans hsig)]
  simp only [ByteArray.toList_eq_toList_data, verifyCalldata, abiBytes, hpk, hsigned, hsig,
    ByteArray.data_append, Array.toList_append, List.append_assoc, ByteArray.size_append,
    size_wordBytes, size_zeros]
  -- The selector, the offsets, the lengths and the padding are the same constants.
  have hsel : VERIFY_SELECTOR.data.toList = leanXMSS.Spec.be 4 LeanXmssFv.SELECTOR := by decide
  have hword : ∀ n, n < 2 ^ 256 →
      (wordBytes (BitVec.ofNat 256 n)).data.toList = LeanXmssFv.abiWord n := by
    intro n hn
    rw [LeanXmssFv.wordBytes_toList, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rfl
  have hzeros : ∀ n, (zeros n).data.toList = List.replicate n 0 := by
    intro n
    simp [zeros]
  simp only [hsel, hzeros]
  rw [hword _ (by decide), hword _ (by decide), hword _ (by decide),
    show (40#256 : U256) = BitVec.ofNat 256 40 from rfl,
    show (2264#256 : U256) = BitVec.ofNat 256 2264 from rfl, hword _ (by decide),
    hword _ (by decide)]

/-- The calldata of the contracts decodes in lean-xmss to its key, message and signature. -/
theorem decode_verifyCalldata {pk signed sig : ByteArray} (hpk : pk.size = 40)
    (hsigned : signed.size = 40) (hsig : sig.size = 2264) :
    LeanXmssFv.decode (verifyCalldata pk signed sig) =
      some ⟨pk.toList, signed.toList, sig.toList⟩ :=
  LeanXmssFv.decode_eq_some.mpr ⟨(length_toList pk).trans hpk,
    (length_toList signed).trans hsigned, (length_toList sig).trans hsig,
    toList_verifyCalldata hpk hsigned hsig⟩

/-- The calldata of the contracts has 2,596 bytes. -/
theorem size_verifyCalldata {pk signed sig : ByteArray} (hpk : pk.size = 40)
    (hsigned : signed.size = 40) (hsig : sig.size = 2264) :
    (verifyCalldata pk signed sig).size = 2596 := by
  rw [← length_toList, toList_verifyCalldata hpk hsigned hsig]
  exact LeanXmssFv.length_abiEncode ((length_toList pk).trans hpk)
    ((length_toList signed).trans hsigned) ((length_toList sig).trans hsig)

/-- With no value, lean-xmss answers the verdict to calldata that decodes.

It reverts on the rest. -/
theorem answer_eq {message : Message fork} (hv : message.value = 0) :
    LeanXmssFv.answer message =
      (LeanXmssFv.decode message.calldata).map
        fun _ => answerWord xmssVerdict message.calldata := by
  unfold LeanXmssFv.answer answerWord xmssVerdict
  cases LeanXmssFv.decode message.calldata <;> simp [hv]

/-- To a call of the contracts, lean-xmss answers the word of the verdict. -/
theorem answer_of_call {message : Message fork} {state : TransactionState} {substate : Substate}
    (hcall : VerifierCallAnyGas message state substate) :
    LeanXmssFv.answer message = some (answerWord xmssVerdict message.calldata) := by
  obtain ⟨hv, pk, signed, sig, hpk, hsigned, hsig, hdata⟩ := hcall
  rw [answer_eq hv, hdata, decode_verifyCalldata hpk hsigned hsig]
  rfl

/-! ## The two assumptions -/

/-- The gas that the contracts give the verifier is the bound that lean-xmss proves. -/
theorem verifier_gas_eq : VERIFIER_GAS = LeanXmssFv.GAS_BOUND := by
  decide

/-- **The verifier assumption with enough gas holds of the interpreter.**

The runner meets it, with the verdict of leanXMSS, for each bound on the gas of messages. -/
theorem meets_verifies_xmss (hfork : .shapella ≤ fork) (bound : Nat) :
    Meets (Verifies xmssVerdict) (processRunner fork bound) := by
  have h := LeanXmssFv.meets_answers hfork bound
  refine ⟨fun caller message lt child ran hcode htarget noValue noPrecompile hcall => ?_,
    h.aborts⟩
  obtain ⟨hv, hgas, pk, signed, sig, hpk, hsigned, hsig, hdata⟩ := hcall
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  obtain ⟨stopped, ⟨⟨-, hres⟩, hstate, hsub, hleft⟩, hchild⟩ :=
    h.ok caller message lt child ran (hcode.trans verifier_code_eq) htarget noValue noPrecompile
      ⟨hsize, verifier_gas_eq ▸ hgas⟩
  rw [answer_of_call (state := caller.state) (substate := caller.substate.child)
    ⟨hv, pk, signed, sig, hpk, hsigned, hsig, hdata⟩] at hres
  have hstart := startState_of_paris (Nat.le_trans (by decide) hfork) message caller.state
  exact ⟨stopped, ⟨hres.1, hres.2, hstate.trans hstart, hsub, verifier_gas_eq ▸ hleft⟩, hchild⟩

/-- **The verifier assumption with any gas holds of the verifier code.**

A run of the code that ends with no error answers the verdict of leanXMSS. -/
theorem verifierSound_xmss (hfork : .shapella ≤ fork) : VerifierSound fork xmssVerdict := by
  refine verifierSound_of_specG (B := LeanXmssFv.GAS_BOUND) fun message state substate hcode hcall
    g hg => ?_
  obtain ⟨hv, pk, signed, sig, hpk, hsigned, hsig, hdata⟩ := hcall
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  rw [verifier_code_eq]
  refine Triple.consequence (LeanXmssFv.specG_answers (state := state) (substate := substate)
    (returnData := .empty) hfork hsize hg) (fun _ h => h) fun z hz => ?_
  obtain ⟨hstop, ⟨-, hres⟩, hstate, hsub, -⟩ := hz
  rw [answer_of_call (state := state) (substate := substate)
    ⟨hv, pk, signed, sig, hpk, hsigned, hsig, hdata⟩] at hres
  exact .inl ⟨hstop, fun _ => ⟨hres.2, hstate, hsub⟩⟩

end PqRegistrationsFv

namespace PqRegistrationsFv.Validator

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- **A call from another address does what the EIP's add function says, under the interpreter.**

The verifier is the vendored leanXMSS verifier, and no assumption on it is left.

The run of the frame stops as the EIP says, or fails with an error that aborts the execution. -/
theorem spec_add_xmss
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas for the slowest path, as for the proof with the verifier assumed.
    (hgas : 135500 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame of the contract within it.
    {bound : Nat} {evm : Evm fork Nat}
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    (∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      match addValidator xmssVerdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          message.caller message.value message.calldata
          (storageOf state message.currentTarget) with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none stopped) ∨
    ∃ e, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
      within = .error e ∧ e.aborts = true :=
  (spec_add hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt).runFrame
    (meets_verifies_xmss hfork bound) start within

/-- **Under any meter, a call that ends with no error is one the EIP accepts.**

The verifier address holds the vendored verifier or no code; nothing else on the verifier. -/
theorem add_safe_validator_xmss_meter {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {effective : ByteArray → Bool} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the leanXMSS verifier, or no code.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addV effective message state) message state substate ended.val :=
  add_safe_validator_meter hfork hcode hself hcaller hdata hver (fun _ => verifierSound_xmss hfork)
    hpre hrun

/-- **With the leanXMSS verifier, a call that ends with no error is one the EIP accepts.**

The verifier address holds the vendored verifier or no code; nothing else on the verifier. -/
theorem add_safe_validator_xmss {effective : ByteArray → Bool} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the leanXMSS verifier, or no code.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addV effective message state) message state substate ended.val :=
  add_safe_validator_xmss_meter hfork hcode hself hcaller hdata hver hpre hrun

/-- Safety with the leanXMSS verifier, under the meter that the fork runs. -/
theorem add_safe_validator_xmss_fork {effective : ByteArray → Bool}
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the validator runtime code, at an address that is no precompile.
    (hcode : message.code = Validator.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier code, whose verdict the call sees, or no code.
    -- With no code there, the call sees every signature refused.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    -- Take any meter that holds at most the gas of the message.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        -- With no error, the EIP accepts the call, and the frame made its writes and log.
        -- With an error, the state reads as before the call, and the output is empty.
        AddSafe (addV effective message state) message state substate ended.val :=
  withForkMeter_of fun _ _ _ _ _ _ hrun =>
    add_safe_validator_xmss_meter hfork hcode hself hcaller hdata hver hpre hrun

end PqRegistrationsFv.Validator

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- **A call from another address does what the EIP's add function says, under the interpreter.**

The verifier is the vendored leanXMSS verifier, and no assumption on it is left.

The run of the frame stops as the EIP says, or fails with an error that aborts the execution. -/
theorem spec_add_xmss
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The call may write storage and log.
    (hstatic : message.isStatic = false)
    -- The contract exists, so its storage can be written.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- The verifier holds its code, and no precompile sits at its address.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call to the verifier stays within the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Enough gas for the slowest path, as for the proof with the verifier assumed.
    (hgas : 113400 * storageGasScale fork + 30000 ≤ gas)
    -- GAS pushes the gas left as a word.
    (hlt : gas < 2 ^ 256)
    -- Any bound on the gas of messages, and a frame of the contract within it.
    {bound : Nat} {evm : Evm fork Nat}
    (start : At CODE message 0 [] .empty gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    (∃ stopped, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
        within = .ok stopped ∧
      match addBuilder xmssVerdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          message.caller message.value message.calldata
          (storageOf state message.currentTarget) with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none stopped) ∨
    ∃ e, runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) evm
      within = .error e ∧ e.aborts = true :=
  (spec_add hfork hcaller hstatic hacc hcode hpre hdepth hdata hgas hlt).runFrame
    (meets_verifies_xmss hfork bound) start within

/-- **Under any meter, a call that ends with no error is one the EIP accepts.**

The verifier address holds the vendored verifier or no code; nothing else on the verifier. -/
theorem add_safe_builder_xmss_meter {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {effective : ByteArray → Bool} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the leanXMSS verifier, or no code.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addB effective message state) message state substate ended.val :=
  add_safe_builder_meter hfork hcode hself hcaller hdata hver (fun _ => verifierSound_xmss hfork)
    hpre hrun

/-- **With the leanXMSS verifier, a call that ends with no error is one the EIP accepts.**

The verifier address holds the vendored verifier or no code; nothing else on the verifier. -/
theorem add_safe_builder_xmss {effective : ByteArray → Bool} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0, SHL and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the contract, and its code address is no precompile.
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    -- The system address runs the system call instead.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- CALLDATASIZE pushes the size of the input modulo `2^256`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the leanXMSS verifier, or no code.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers in place of the verifier.
    (hpre : NoPrecompileAtVerifier message)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    AddSafe (addB effective message state) message state substate ended.val :=
  add_safe_builder_xmss_meter hfork hcode hself hcaller hdata hver hpre hrun

/-- Safety with the leanXMSS verifier, under the meter that the fork runs. -/
theorem add_safe_builder_xmss_fork {effective : ByteArray → Bool}
    -- The fork is Shapella or later: the code uses PUSH0, which Shapella brings.
    (hfork : .shapella ≤ fork)
    -- The message runs the builder runtime code, at an address that is no precompile.
    (hcode : message.code = Builder.CODE) (hself : precompileAddress fork message = none)
    -- The caller is any address but the system address, whose call drains the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The input has fewer than `2^256` bytes, so CALLDATASIZE pushes its exact size.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The verifier address holds the verifier code, whose verdict the call sees, or no code.
    -- With no code there, the call sees every signature refused.
    (hver : VerifierAt state xmssVerdict effective)
    -- No precompile answers at the verifier address, as in every real block.
    (hpre : NoPrecompileAtVerifier message) :
    -- Under the meter of the fork: one gas counter before Glamsterdam, EIP-8037 from it.
    -- Take any meter that holds at most the gas of the message.
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      -- Take any frame that the message ends with.
      ended, processMessage fork message state substate meter held = .ok ended →
        -- With no error, the EIP accepts the call, and the frame made its writes and log.
        -- With an error, the state reads as before the call, and the output is empty.
        AddSafe (addB effective message state) message state substate ended.val :=
  withForkMeter_of fun _ _ _ _ _ _ hrun =>
    add_safe_builder_xmss_meter hfork hcode hself hcaller hdata hver hpre hrun

end PqRegistrationsFv.Builder
