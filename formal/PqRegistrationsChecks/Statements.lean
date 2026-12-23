module

public import PqRegistrationsFv

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of the statements is not the one written here.
-/

/-! ## The theorems -/

/--
info: @PqRegistrationsFv.Validator.spec_add : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray} {verdict : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      EthLib.Execution.Evm.Logic.SpecUnder fork (PqRegistrationsFv.Verifies verdict)
                        (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty gas
                          state substate returnData)
                        fun evm =>
                        match
                          PqRegistrationsFv.addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
                            message.caller message.value message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                        | some (store, data) =>
                          evm.error = none ∧
                            evm.output = ByteArray.empty ∧
                              EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state
                                  evm.state ∧
                                evm.substate.logs =
                                  substate.logs.push { address := message.currentTarget, topics := [], data := data }
                        | none => EthLib.Execution.Blocks.SystemContract.Answer state none evm
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_add

/--
info: @PqRegistrationsFv.Builder.spec_add : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray} {verdict : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      EthLib.Execution.Evm.Logic.SpecUnder fork (PqRegistrationsFv.Verifies verdict)
                        (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty gas
                          state substate returnData)
                        fun evm =>
                        match
                          PqRegistrationsFv.addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
                            message.caller message.value message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                        | some (store, data) =>
                          evm.error = none ∧
                            evm.output = ByteArray.empty ∧
                              EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state
                                  evm.state ∧
                                evm.substate.logs =
                                  substate.logs.push { address := message.currentTarget, topics := [], data := data }
                        | none => EthLib.Execution.Blocks.SystemContract.Answer state none evm
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_add

/--
info: @PqRegistrationsFv.Validator.spec_addOn : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray} {verdict : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      EthLib.Execution.Evm.Logic.SpecOn fork (PqRegistrationsFv.VerifiesUpToGas verdict)
                        PqRegistrationsFv.VerifierMessage
                        (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty gas
                          state substate returnData)
                        fun evm =>
                        match
                          PqRegistrationsFv.addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
                            message.caller message.value message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                        | some (store, data) =>
                          evm.error = none ∧
                            evm.output = ByteArray.empty ∧
                              EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state
                                  evm.state ∧
                                evm.substate.logs =
                                  substate.logs.push { address := message.currentTarget, topics := [], data := data }
                        | none => EthLib.Execution.Blocks.SystemContract.Answer state none evm
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_addOn

/--
info: @PqRegistrationsFv.Builder.spec_addOn : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray} {verdict : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      EthLib.Execution.Evm.Logic.SpecOn fork (PqRegistrationsFv.VerifiesUpToGas verdict)
                        PqRegistrationsFv.VerifierMessage
                        (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty gas
                          state substate returnData)
                        fun evm =>
                        match
                          PqRegistrationsFv.addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
                            message.caller message.value message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                        | some (store, data) =>
                          evm.error = none ∧
                            evm.output = ByteArray.empty ∧
                              EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state
                                  evm.state ∧
                                evm.substate.logs =
                                  substate.logs.push { address := message.currentTarget, topics := [], data := data }
                        | none => EthLib.Execution.Blocks.SystemContract.Answer state none evm
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_addOn

/--
info: @PqRegistrationsFv.Validator.spec_systemCall : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          (message.calldata.size = 0 →
              PqRegistrationsFv.QueueBounded
                (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)) →
            message.calldata.size < 2 ^ 256 →
              4337 + 10829 * 1024 + 75014 * EthLib.Execution.Evm.storageGasScale fork ≤ gas →
                EthLib.Execution.Evm.Logic.Spec fork
                  (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty gas state
                    substate returnData)
                  fun evm =>
                  evm.error = none ∧
                    evm.output =
                        PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK
                          PqRegistrationsFv.validatorRecord message.calldata
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) ∧
                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget
                          (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget))
                          state evm.state ∧
                        evm.substate.logs = substate.logs
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_systemCall

/--
info: @PqRegistrationsFv.Builder.spec_systemCall : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          (message.calldata.size = 0 →
              PqRegistrationsFv.QueueBounded
                (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)) →
            message.calldata.size < 2 ^ 256 →
              4337 + 8620 * 1024 + 75014 * EthLib.Execution.Evm.storageGasScale fork ≤ gas →
                EthLib.Execution.Evm.Logic.Spec fork
                  (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty gas state
                    substate returnData)
                  fun evm =>
                  evm.error = none ∧
                    evm.output =
                        PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK
                          PqRegistrationsFv.builderRecord message.calldata
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) ∧
                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget
                          (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK message.calldata
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget))
                          state evm.state ∧
                        evm.substate.logs = substate.logs
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_systemCall

/--
info: @PqRegistrationsFv.Validator.systemCall_validator : ∀ {fork : EthLib.Base.Fork}
  {env : EthLib.Execution.Evm.BlockEnvironment fork} {block : EthLib.Execution.State.BlockState} {data : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    (EthLib.Execution.State.TransactionState.ofBlock block).getAccountCode
          PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        Except.ok PqRegistrationsFv.Validator.CODE →
      (data.size = 0 →
          PqRegistrationsFv.QueueBounded
            (EthLib.Execution.Blocks.SystemContract.storageOf (EthLib.Execution.State.TransactionState.ofBlock block)
              PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)) →
        data.size < 2 ^ 256 →
          ∃ out,
            EthLib.Execution.Blocks.systemCall env block
                  PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data =
                Except.ok out ∧
              out.error = none ∧
                out.returnData =
                    PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK
                      PqRegistrationsFv.validatorRecord data
                      (EthLib.Execution.Blocks.SystemContract.storageOf
                        (EthLib.Execution.State.TransactionState.ofBlock block)
                        PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
                  EthLib.Execution.Blocks.SystemContract.WritesStorage
                    PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
                    (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK data
                      (EthLib.Execution.Blocks.SystemContract.storageOf
                        (EthLib.Execution.State.TransactionState.ofBlock block)
                        PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
                    (EthLib.Execution.State.TransactionState.ofBlock block) out.postState
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.systemCall_validator

/--
info: @PqRegistrationsFv.Builder.systemCall_builder : ∀ {fork : EthLib.Base.Fork}
  {env : EthLib.Execution.Evm.BlockEnvironment fork} {block : EthLib.Execution.State.BlockState} {data : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    (EthLib.Execution.State.TransactionState.ofBlock block).getAccountCode
          PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
        Except.ok PqRegistrationsFv.Builder.CODE →
      (data.size = 0 →
          PqRegistrationsFv.QueueBounded
            (EthLib.Execution.Blocks.SystemContract.storageOf (EthLib.Execution.State.TransactionState.ofBlock block)
              PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS)) →
        data.size < 2 ^ 256 →
          ∃ out,
            EthLib.Execution.Blocks.systemCall env block
                  PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data =
                Except.ok out ∧
              out.error = none ∧
                out.returnData =
                    PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK
                      PqRegistrationsFv.builderRecord data
                      (EthLib.Execution.Blocks.SystemContract.storageOf
                        (EthLib.Execution.State.TransactionState.ofBlock block)
                        PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS) ∧
                  EthLib.Execution.Blocks.SystemContract.WritesStorage
                    PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
                    (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK data
                      (EthLib.Execution.Blocks.SystemContract.storageOf
                        (EthLib.Execution.State.TransactionState.ofBlock block)
                        PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS))
                    (EthLib.Execution.State.TransactionState.ofBlock block) out.postState
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.systemCall_builder

/--
info: PqRegistrationsFv.Validator.supportedCode_CODE : EthLib.Execution.Evm.Logic.SupportedCode
    PqRegistrationsFv.Validator.CODE =
  true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.supportedCode_CODE

/--
info: PqRegistrationsFv.Builder.supportedCode_CODE : EthLib.Execution.Evm.Logic.SupportedCode PqRegistrationsFv.Builder.CODE =
  true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.supportedCode_CODE

/--
info: PqRegistrationsFv.Validator.supportedCode_INITCODE : EthLib.Execution.Evm.Logic.SupportedCode
    PqRegistrationsFv.Validator.INITCODE =
  true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.supportedCode_INITCODE

/--
info: PqRegistrationsFv.Builder.supportedCode_INITCODE : EthLib.Execution.Evm.Logic.SupportedCode
    PqRegistrationsFv.Builder.INITCODE =
  true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.supportedCode_INITCODE

/--
info: @PqRegistrationsFv.Validator.initcode_returns_code : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value = 0 →
      PqRegistrationsFv.Validator.INITCODE_GAS ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.INITCODE message 0 [] ByteArray.empty gas state
            substate returnData)
          (EthLib.Execution.Evm.Logic.Halted false PqRegistrationsFv.Validator.CODE
            (gas - PqRegistrationsFv.Validator.INITCODE_GAS) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.initcode_returns_code

/--
info: @PqRegistrationsFv.Validator.initcode_reverts_of_value : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value ≠ 0 →
      20 ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.INITCODE message 0 [] ByteArray.empty gas state
            substate returnData)
          (EthLib.Execution.Evm.Logic.Halted true ByteArray.empty (gas - 20) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.initcode_reverts_of_value

/--
info: @PqRegistrationsFv.Builder.initcode_returns_code : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value = 0 →
      PqRegistrationsFv.Builder.INITCODE_GAS ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.INITCODE message 0 [] ByteArray.empty gas state
            substate returnData)
          (EthLib.Execution.Evm.Logic.Halted false PqRegistrationsFv.Builder.CODE
            (gas - PqRegistrationsFv.Builder.INITCODE_GAS) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.initcode_returns_code

/--
info: @PqRegistrationsFv.Builder.initcode_reverts_of_value : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.value ≠ 0 →
      20 ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.INITCODE message 0 [] ByteArray.empty gas state
            substate returnData)
          (EthLib.Execution.Evm.Logic.Halted true ByteArray.empty (gas - 20) state substate)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.initcode_reverts_of_value

/--
info: @PqRegistrationsFv.pop_calldata_validator : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {domain : EthLib.Base.U256},
  message.calldata.size = 2394 →
    PqRegistrationsFv.verifyCalldata (PqRegistrationsFv.popKey message)
        (EthLib.Execution.Evm.wordBytes (PqRegistrationsFv.popHash domain message) ++ PqRegistrationsFv.zeros 8)
        (PqRegistrationsFv.popSig message 130) =
      PqRegistrationsFv.verifyCalldata ((message.calldata.extract 48 128).extract 0 40)
        (PqRegistrationsFv.popMessage domain (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          (message.calldata.extract 0 48) ((message.calldata.extract 48 128).extract 0 40))
        (message.calldata.extract 130 2394)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.pop_calldata_validator

/--
info: @PqRegistrationsFv.pop_calldata_builder : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {domain : EthLib.Base.U256},
  message.calldata.size = 2352 →
    PqRegistrationsFv.verifyCalldata (PqRegistrationsFv.popKey message)
        (EthLib.Execution.Evm.wordBytes (PqRegistrationsFv.popHash domain message) ++ PqRegistrationsFv.zeros 8)
        (PqRegistrationsFv.popSig message 88) =
      PqRegistrationsFv.verifyCalldata (message.calldata.extract 48 88)
        (PqRegistrationsFv.popMessage domain (BitVec.ofNat 256 message.blockEnv.chainId.toNat)
          (message.calldata.extract 0 48) (message.calldata.extract 48 88))
        (message.calldata.extract 88 2352)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.pop_calldata_builder

/--
info: @PqRegistrationsFv.queueBounded_afterSystemCall : ∀ {max : ℕ} {input : ByteArray}
  {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.QueueBounded read →
    PqRegistrationsFv.QueueBounded (PqRegistrationsFv.afterSystemCall max input read)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueBounded_afterSystemCall

/--
info: @PqRegistrationsFv.queueBounded_addValidator : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addValidator verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.QueueBounded read →
      4 + (BitVec.toNat (read 3) + 1) * 5 ≤ 2 ^ 256 → PqRegistrationsFv.QueueBounded store
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueBounded_addValidator

/--
info: @PqRegistrationsFv.queueBounded_addBuilder : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addBuilder verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.QueueBounded read →
      4 + (BitVec.toNat (read 3) + 1) * 4 ≤ 2 ^ 256 → PqRegistrationsFv.QueueBounded store
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueBounded_addBuilder


/--
info: PqRegistrationsFv.Validator.create2Address_eq : EthLib.Execution.Evm.create2Address
    EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS PqRegistrationsFv.Validator.SALT
    PqRegistrationsFv.Validator.INITCODE =
  PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.create2Address_eq

/--
info: @PqRegistrationsFv.Validator.processCreateMessage_eq : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Validator.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Validator.DEPLOY_GAS ≤ message.gas →
                ∃ prepared deployed ended,
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared ∧
                    EthLib.Execution.State.TransactionState.setCode fork prepared message.currentTarget
                          PqRegistrationsFv.Validator.CODE =
                        Except.ok deployed ∧
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧
                          (↑ended).gas = message.gas - PqRegistrationsFv.Validator.DEPLOY_GAS ∧
                            (↑ended).state = deployed ∧ (↑ended).substate = substate
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_eq

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.processCreateMessage_getAccountCode : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Validator.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Validator.DEPLOY_GAS ≤ message.gas →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork ℕ //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = none ∧
                      (↑ended).state.getAccountCode message.currentTarget = Except.ok PqRegistrationsFv.Validator.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_getAccountCode

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.processCreateMessage_predeploy : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Validator.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Validator.DEPLOY_GAS ≤ message.gas →
                message.currentTarget =
                    EthLib.Execution.Evm.create2Address EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS
                      PqRegistrationsFv.Validator.SALT PqRegistrationsFv.Validator.INITCODE →
                  ∃ (ended :
                    { evm : EthLib.Execution.Evm.Evm fork ℕ //
                      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processCreateMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                        Except.ok ended ∧
                      (↑ended).error = none ∧
                        (↑ended).state.getAccountCode
                            PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                          Except.ok PqRegistrationsFv.Validator.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_predeploy

/--
info: PqRegistrationsFv.Builder.create2Address_eq : EthLib.Execution.Evm.create2Address
    EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS PqRegistrationsFv.Builder.SALT
    PqRegistrationsFv.Builder.INITCODE =
  PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.create2Address_eq

/--
info: @PqRegistrationsFv.Builder.processCreateMessage_eq : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Builder.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Builder.DEPLOY_GAS ≤ message.gas →
                ∃ prepared deployed ended,
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared ∧
                    EthLib.Execution.State.TransactionState.setCode fork prepared message.currentTarget
                          PqRegistrationsFv.Builder.CODE =
                        Except.ok deployed ∧
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧
                          (↑ended).gas = message.gas - PqRegistrationsFv.Builder.DEPLOY_GAS ∧
                            (↑ended).state = deployed ∧ (↑ended).substate = substate
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_eq

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.processCreateMessage_getAccountCode : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Builder.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Builder.DEPLOY_GAS ≤ message.gas →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork ℕ //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = none ∧
                      (↑ended).state.getAccountCode message.currentTarget = Except.ok PqRegistrationsFv.Builder.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_getAccountCode

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.processCreateMessage_predeploy : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate},
        message.code = PqRegistrationsFv.Builder.INITCODE →
          message.codeAddress = none →
            message.value = 0 →
              PqRegistrationsFv.Builder.DEPLOY_GAS ≤ message.gas →
                message.currentTarget =
                    EthLib.Execution.Evm.create2Address EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS
                      PqRegistrationsFv.Builder.SALT PqRegistrationsFv.Builder.INITCODE →
                  ∃ (ended :
                    { evm : EthLib.Execution.Evm.Evm fork ℕ //
                      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processCreateMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                        Except.ok ended ∧
                      (↑ended).error = none ∧
                        (↑ended).state.getAccountCode
                            PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                          Except.ok PqRegistrationsFv.Builder.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_predeploy

/--
info: @PqRegistrationsFv.Validator.runFrame_factory : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
        message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
          message.calldata =
              EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Validator.SALT ++ PqRegistrationsFv.Validator.INITCODE →
            message.isStatic = false →
              message.value = 0 →
                (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                    EthLib.Execution.State.MAX_NONCE →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    state.accountDeployable PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                        true →
                      PqRegistrationsFv.Validator.FACTORY_GAS ≤ gas →
                        ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                          EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode message 0
                              [] ByteArray.empty gas state substate returnData evm →
                            ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                              ∃ stopped,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.ok stopped ∧
                                  stopped.running = false ∧
                                    stopped.error = none ∧
                                      stopped.output =
                                          {
                                            data :=
                                              PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                        stopped.state.getAccountCode
                                            PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                          Except.ok PqRegistrationsFv.Validator.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.runFrame_factory

/--
info: @PqRegistrationsFv.Builder.runFrame_factory : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      ∀ {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
        {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
        message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
          message.calldata =
              EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Builder.SALT ++ PqRegistrationsFv.Builder.INITCODE →
            message.isStatic = false →
              message.value = 0 →
                (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                    EthLib.Execution.State.MAX_NONCE →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    state.accountDeployable PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true →
                      PqRegistrationsFv.Builder.FACTORY_GAS ≤ gas →
                        ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                          EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode message 0
                              [] ByteArray.empty gas state substate returnData evm →
                            ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                              ∃ stopped,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.ok stopped ∧
                                  stopped.running = false ∧
                                    stopped.error = none ∧
                                      stopped.output =
                                          {
                                            data :=
                                              PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                        stopped.state.getAccountCode
                                            PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                          Except.ok PqRegistrationsFv.Builder.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.runFrame_factory

/--
info: @PqRegistrationsFv.toList_verifyCalldata : ∀ {pk signed sig : ByteArray},
  pk.size = 40 →
    signed.size = 40 →
      sig.size = 2264 →
        (PqRegistrationsFv.verifyCalldata pk signed sig).toList =
          LeanXmssFv.abiEncode pk.toList signed.toList sig.toList
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.toList_verifyCalldata

/--
info: @PqRegistrationsFv.decode_verifyCalldata : ∀ {pk signed sig : ByteArray},
  pk.size = 40 →
    signed.size = 40 →
      sig.size = 2264 →
        LeanXmssFv.decode (PqRegistrationsFv.verifyCalldata pk signed sig) =
          some { pk := pk.toList, message := signed.toList, sig := sig.toList }
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.decode_verifyCalldata

/--
info: @PqRegistrationsFv.answer_eq : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork},
  message.value = 0 →
    LeanXmssFv.answer message =
      Option.map (fun x => PqRegistrationsFv.answerWord PqRegistrationsFv.xmssVerdict message.calldata)
        (LeanXmssFv.decode message.calldata)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.answer_eq

/--
info: @PqRegistrationsFv.meets_verifies_xmss : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets (PqRegistrationsFv.Verifies PqRegistrationsFv.xmssVerdict)
        (EthLib.Execution.Evm.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.meets_verifies_xmss

/--
info: @PqRegistrationsFv.verifierSound_xmss : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork → PqRegistrationsFv.VerifierSound fork PqRegistrationsFv.xmssVerdict
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.verifierSound_xmss

/--
info: @PqRegistrationsFv.Validator.spec_add_xmss : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                        EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty gas
                            state substate returnData evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            (∃ stopped,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.ok stopped ∧
                                  match
                                    PqRegistrationsFv.addValidator PqRegistrationsFv.xmssVerdict
                                      (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                      message.calldata
                                      (EthLib.Execution.Blocks.SystemContract.storageOf state
                                        message.currentTarget) with
                                  | some (store, data) =>
                                    stopped.error = none ∧
                                      stopped.output = ByteArray.empty ∧
                                        EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                            state stopped.state ∧
                                          stopped.substate.logs =
                                            substate.logs.push
                                              { address := message.currentTarget, topics := [], data := data }
                                  | none => EthLib.Execution.Blocks.SystemContract.Answer state none stopped) ∨
                              ∃ e,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.error e ∧
                                  e.aborts = true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_add_xmss

/--
info: @PqRegistrationsFv.Builder.spec_add_xmss : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {gas : ℕ} {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                        EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty gas
                            state substate returnData evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            (∃ stopped,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.ok stopped ∧
                                  match
                                    PqRegistrationsFv.addBuilder PqRegistrationsFv.xmssVerdict
                                      (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                      message.calldata
                                      (EthLib.Execution.Blocks.SystemContract.storageOf state
                                        message.currentTarget) with
                                  | some (store, data) =>
                                    stopped.error = none ∧
                                      stopped.output = ByteArray.empty ∧
                                        EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                            state stopped.state ∧
                                          stopped.substate.logs =
                                            substate.logs.push
                                              { address := message.currentTarget, topics := [], data := data }
                                  | none => EthLib.Execution.Blocks.SystemContract.Answer state none stopped) ∨
                              ∃ e,
                                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                      (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                    Except.error e ∧
                                  e.aborts = true
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_add_xmss

/--
info: @PqRegistrationsFv.Validator.add_safe_validator_xmss : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {effective : ByteArray → Bool} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state substate
                    ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator_xmss

/--
info: @PqRegistrationsFv.Builder.add_safe_builder_xmss : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {effective : ByteArray → Bool} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state substate
                    ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder_xmss

/--
info: @PqRegistrationsFv.Validator.add_safe_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state substate
                      ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator

/--
info: @PqRegistrationsFv.Validator.static_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.static_validator

/--
info: @PqRegistrationsFv.Validator.noCode_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error = none →
                    message.calldata.size = 128 ∧
                      (message.calldata.extract 48 128).extract 0 32 = PqRegistrationsFv.zeros 32
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.noCode_validator

/--
info: @PqRegistrationsFv.Validator.add_safe_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {verdict effective : ByteArray → Bool} {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state substate
                      ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator_meter

/--
info: @PqRegistrationsFv.Validator.static_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.static_validator_meter

/--
info: @PqRegistrationsFv.Validator.noCode_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error = none →
                    message.calldata.size = 128 ∧
                      (message.calldata.extract 48 128).extract 0 32 = PqRegistrationsFv.zeros 32
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.noCode_validator_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_safe_validator_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.withForkMeter fork
                    fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                      [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                    ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                      (ended :
                        { evm : EthLib.Execution.Evm.Evm fork Meter //
                          EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                      EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                        PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state
                          substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.static_validator_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.withForkMeter fork
              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
              ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                (ended :
                  { evm : EthLib.Execution.Evm.Evm fork Meter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.static_validator_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.noCode_validator_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.withForkMeter fork
                  fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                    [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                    (ended :
                      { evm : EthLib.Execution.Evm.Evm fork Meter //
                        EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                      (↑ended).error = none →
                        message.calldata.size = 128 ∧
                          (message.calldata.extract 48 128).extract 0 32 = PqRegistrationsFv.zeros 32
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.noCode_validator_fork

/--
info: @PqRegistrationsFv.Validator.add_safe_validator_xmss_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {effective : ByteArray → Bool} {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state substate
                    ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator_xmss_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_safe_validator_xmss_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {effective : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.withForkMeter fork
                  fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                    [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                    (ended :
                      { evm : EthLib.Execution.Evm.Evm fork Meter //
                        EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                      PqRegistrationsFv.AddSafe (PqRegistrationsFv.addV effective message state) message state substate
                        ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_safe_validator_xmss_fork

/--
info: @PqRegistrationsFv.Builder.add_safe_builder : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {verdict effective : ByteArray → Bool} {meter : ℕ} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state substate
                      ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder

/--
info: @PqRegistrationsFv.Builder.static_builder : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.static_builder

/--
info: @PqRegistrationsFv.Builder.noCode_builder : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {meter : ℕ}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.noCode_builder

/--
info: @PqRegistrationsFv.Builder.add_safe_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {verdict effective : ByteArray → Bool} {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state substate
                      ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder_meter

/--
info: @PqRegistrationsFv.Builder.static_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.static_builder_meter

/--
info: @PqRegistrationsFv.Builder.noCode_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.noCode_builder_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_safe_builder_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.withForkMeter fork
                    fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                      [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                    ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                      (ended :
                        { evm : EthLib.Execution.Evm.Evm fork Meter //
                          EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                      EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                        PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state
                          substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.static_builder_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = true →
            EthLib.Execution.Evm.withForkMeter fork
              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
              ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                (ended :
                  { evm : EthLib.Execution.Evm.Evm fork Meter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.static_builder_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.noCode_builder_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                Except.ok ByteArray.empty →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.withForkMeter fork
                  fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                    [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                    (ended :
                      { evm : EthLib.Execution.Evm.Evm fork Meter //
                        EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                      (↑ended).error ≠ none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.noCode_builder_fork

/--
info: @PqRegistrationsFv.Builder.add_safe_builder_xmss_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {effective : ByteArray → Bool} {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state substate
                    ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder_xmss_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_safe_builder_xmss_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {effective : ByteArray → Bool},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state PqRegistrationsFv.xmssVerdict effective →
              PqRegistrationsFv.NoPrecompileAtVerifier message →
                EthLib.Execution.Evm.withForkMeter fork
                  fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                    [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                    (ended :
                      { evm : EthLib.Execution.Evm.Evm fork Meter //
                        EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                      PqRegistrationsFv.AddSafe (PqRegistrationsFv.addB effective message state) message state substate
                        ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_safe_builder_xmss_fork

/--
info: @PqRegistrationsFv.Validator.spec_add_xmss_live : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                        EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty gas
                            state substate returnData evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            ∃ stopped,
                              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                    (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                  Except.ok stopped ∧
                                match
                                  PqRegistrationsFv.addValidator PqRegistrationsFv.xmssVerdict
                                    (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                    message.calldata
                                    (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                                | some (store, data) =>
                                  stopped.error = none ∧
                                    stopped.output = ByteArray.empty ∧
                                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                          state stopped.state ∧
                                        stopped.substate.logs =
                                          substate.logs.push
                                            { address := message.currentTarget, topics := [], data := data }
                                | none => EthLib.Execution.Blocks.SystemContract.Answer state none stopped
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_add_xmss_live

/--
info: @PqRegistrationsFv.Builder.spec_add_xmss_live : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork ℕ},
                        EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty gas
                            state substate returnData evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            ∃ stopped,
                              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                    (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                  Except.ok stopped ∧
                                match
                                  PqRegistrationsFv.addBuilder PqRegistrationsFv.xmssVerdict
                                    (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                    message.calldata
                                    (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                                | some (store, data) =>
                                  stopped.error = none ∧
                                    stopped.output = ByteArray.empty ∧
                                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                          state stopped.state ∧
                                        stopped.substate.logs =
                                          substate.logs.push
                                            { address := message.currentTarget, topics := [], data := data }
                                | none => EthLib.Execution.Blocks.SystemContract.Answer state none stopped
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_add_xmss_live

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork ℕ //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork ℕ //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork ℕ //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork ℕ //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.consolidation_live : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              message.calldata.size = 128 →
                135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                  PqRegistrationsFv.ValueMoves message state →
                    ∃ (ended :
                      { evm : EthLib.Execution.Evm.Evm fork ℕ //
                        EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                      EthLib.Execution.Evm.processMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        PqRegistrationsFv.AddLive (PqRegistrationsFv.addV (fun (x : ByteArray) => false) message state)
                          message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.consolidation_live

/--
info: @PqRegistrationsFv.meets_verifiesMeter_xmss : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets (PqRegistrationsFv.VerifiesMeter PqRegistrationsFv.xmssVerdict)
        (EthLib.Execution.Evm.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.meets_verifiesMeter_xmss

/--
info: @PqRegistrationsFv.Validator.spec_add_xmss_live_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                        EthLib.Execution.Evm.Logic.Covered
                            (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Validator.CODE message 0 [] ByteArray.empty
                              gas state substate returnData)
                            evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            ∃ stopped,
                              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                    (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                  Except.ok stopped ∧
                                match
                                  PqRegistrationsFv.addValidator PqRegistrationsFv.xmssVerdict
                                    (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                    message.calldata
                                    (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                                | some (store, data) =>
                                  stopped.error = none ∧
                                    stopped.output = ByteArray.empty ∧
                                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                          state stopped.state ∧
                                        stopped.substate.logs =
                                          substate.logs.push
                                            { address := message.currentTarget, topics := [], data := data }
                                | none =>
                                  stopped.state.ReadsAs state ∧
                                    stopped.error = some EthLib.Execution.Evm.EvmError.revert ∧
                                      stopped.output = ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.spec_add_xmss_live_meter

/--
info: @PqRegistrationsFv.Builder.spec_add_xmss_live_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {gas : ℕ} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
      message.isStatic = false →
        (state.getAccountOptional message.currentTarget).isSome = true →
          state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
              Except.ok PqRegistrationsFv.Verifier.CODE →
            (∀ (address : EthLib.Base.Address),
                message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
                  EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false) →
              message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                message.calldata.size < 2 ^ 256 →
                  113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ gas →
                    gas < 2 ^ 256 →
                      ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                        EthLib.Execution.Evm.Logic.Covered
                            (EthLib.Execution.Evm.Logic.At PqRegistrationsFv.Builder.CODE message 0 [] ByteArray.empty
                              gas state substate returnData)
                            evm →
                          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                            ∃ stopped,
                              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                    (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                  Except.ok stopped ∧
                                match
                                  PqRegistrationsFv.addBuilder PqRegistrationsFv.xmssVerdict
                                    (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
                                    message.calldata
                                    (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) with
                                | some (store, data) =>
                                  stopped.error = none ∧
                                    stopped.output = ByteArray.empty ∧
                                      EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store
                                          state stopped.state ∧
                                        stopped.substate.logs =
                                          substate.logs.push
                                            { address := message.currentTarget, topics := [], data := data }
                                | none =>
                                  stopped.state.ReadsAs state ∧
                                    stopped.error = some EthLib.Execution.Evm.EvmError.revert ∧
                                      stopped.output = ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.spec_add_xmss_live_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.consolidation_live_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              message.calldata.size = 128 →
                135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                  message.gas < 2 ^ 256 →
                    PqRegistrationsFv.ValueMoves message state →
                      ∃ (ended :
                        { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                          EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                        EthLib.Execution.Evm.processMessage fork message state substate
                              (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                            Except.ok ended ∧
                          PqRegistrationsFv.AddLive
                            (PqRegistrationsFv.addV (fun (x : ByteArray) => false) message state) message state substate
                            ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.consolidation_live_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            EthLib.Execution.Evm.withForkMeter fork
                              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                                [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork Meter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            EthLib.Execution.Evm.withForkMeter fork
                              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                                [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork Meter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            EthLib.Execution.Evm.withForkMeter fork
                              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                                [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork Meter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            EthLib.Execution.Evm.withForkMeter fork
                              fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                                [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork Meter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder_fork

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.consolidation_live_fork : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              message.calldata.size = 128 →
                135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                  message.gas < 2 ^ 256 →
                    PqRegistrationsFv.ValueMoves message state →
                      EthLib.Execution.Evm.withForkMeter fork
                        fun (Meter : Type) [EthLib.Execution.Evm.GasMeter Meter]
                          [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                        ∃ (ended :
                          { evm : EthLib.Execution.Evm.Evm fork Meter //
                            EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                          EthLib.Execution.Evm.processMessage fork message state substate
                                (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                              Except.ok ended ∧
                            PqRegistrationsFv.AddLive
                              (PqRegistrationsFv.addV (fun (x : ByteArray) => false) message state) message state
                              substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.consolidation_live_fork

/-! ## The state gas of a call that adds, from Glamsterdam -/

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_stateGas_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended ∧
                                  (↑ended).gas.stateGasUsed =
                                    match PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state with
                                    | some val =>
                                      PqRegistrationsFv.insertStateGas fork
                                        (PqRegistrationsFv.originalOf state message.currentTarget)
                                        (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
                                    | none => 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_stateGas_validator_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_stateGas_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended ∧
                                  (↑ended).gas.stateGasUsed =
                                    match PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state with
                                    | some val =>
                                      PqRegistrationsFv.insertStateGas fork
                                        (PqRegistrationsFv.originalOf state message.currentTarget)
                                        (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                                          (message.calldata.extract 48 88))
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
                                    | none => 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_stateGas_builder_meter

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.stateGas_le_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                (↑ended).gas.stateGasUsed ≤
                                    ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                                      ↑{slot ∈
                                              PqRegistrationsFv.writtenSlots
                                                (PqRegistrationsFv.insertWrites
                                                  (PqRegistrationsFv.validatorRequestWords message.caller
                                                    message.calldata)
                                                  (EthLib.Execution.Blocks.SystemContract.storageOf state
                                                    message.currentTarget)) |
                                            PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                              EthLib.Execution.Blocks.SystemContract.storageOf state
                                                  message.currentTarget slot =
                                                0}.card ∧
                                  (↑ended).gas.stateGasUsed ≤ 6 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.stateGas_le_validator

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.stateGas_le_builder : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate
                                    (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                  Except.ok ended ∧
                                (↑ended).gas.stateGasUsed ≤
                                    ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                                      ↑{slot ∈
                                              PqRegistrationsFv.writtenSlots
                                                (PqRegistrationsFv.insertWrites
                                                  (PqRegistrationsFv.builderWords message.caller
                                                    (message.calldata.extract 0 48) (message.calldata.extract 48 88))
                                                  (EthLib.Execution.Blocks.SystemContract.storageOf state
                                                    message.currentTarget)) |
                                            PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                              EthLib.Execution.Blocks.SystemContract.storageOf state
                                                  message.currentTarget slot =
                                                0}.card ∧
                                  (↑ended).gas.stateGasUsed ≤ 5 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.stateGas_le_builder

/--
info: @PqRegistrationsFv.Validator.add_stateGas_safe_validator_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {held :
    EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ≤
      message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) held =
                      Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed =
                        PqRegistrationsFv.insertStateGas fork (PqRegistrationsFv.originalOf state message.currentTarget)
                          (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_stateGas_safe_validator_meter

/--
info: @PqRegistrationsFv.Builder.add_stateGas_safe_builder_meter : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {held :
    EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ≤
      message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) held =
                      Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed =
                        PqRegistrationsFv.insertStateGas fork (PqRegistrationsFv.originalOf state message.currentTarget)
                          (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                            (message.calldata.extract 48 88))
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_stateGas_safe_builder_meter

/--
info: @PqRegistrationsFv.Validator.stateGas_le_safe_validator : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {held :
    EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ≤
      message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) held =
                      Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed ≤
                          ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                            ↑{slot ∈
                                    PqRegistrationsFv.writtenSlots
                                      (PqRegistrationsFv.insertWrites
                                        (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state
                                          message.currentTarget)) |
                                  PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                    EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget slot =
                                      0}.card ∧
                        (↑ended).gas.stateGasUsed ≤ 6 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.stateGas_le_safe_validator

/--
info: @PqRegistrationsFv.Builder.stateGas_le_safe_builder : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {held :
    EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ≤
      message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) held =
                      Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed ≤
                          ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                            ↑{slot ∈
                                    PqRegistrationsFv.writtenSlots
                                      (PqRegistrationsFv.insertWrites
                                        (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                                          (message.calldata.extract 48 88))
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state
                                          message.currentTarget)) |
                                  PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                    EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget slot =
                                      0}.card ∧
                        (↑ended).gas.stateGasUsed ≤ 5 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.stateGas_le_safe_builder

/-! ## Liveness and state gas from any state gas meter -/

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                  Except.ok ended ∧
                                PqRegistrationsFv.AddLive
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                  substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            ∃ (ended :
                              { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                              EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                  Except.ok ended ∧
                                ((↑ended).error = none ↔
                                  (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.consolidation_live_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              message.calldata.size = 128 →
                135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                  message.gas < 2 ^ 256 →
                    PqRegistrationsFv.ValueMoves message state →
                      ∃ (ended :
                        { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                          EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                        EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended ∧
                          PqRegistrationsFv.AddLive
                            (PqRegistrationsFv.addV (fun (x : ByteArray) => false) message state) message state substate
                            ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.consolidation_live_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_stateGas_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            meter.spill = 0 ∧ meter.baseline = meter.reservoir →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                      (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                      substate ↑ended ∧
                                    (↑ended).gas.stateGasUsed - meter.stateGasUsed =
                                      match PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state with
                                      | some val =>
                                        PqRegistrationsFv.insertStateGas fork
                                          (PqRegistrationsFv.originalOf state message.currentTarget)
                                          (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
                                      | none => 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_stateGas_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_stateGas_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            meter.spill = 0 ∧ meter.baseline = meter.reservoir →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                      (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                      substate ↑ended ∧
                                    (↑ended).gas.stateGasUsed - meter.stateGasUsed =
                                      match PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state with
                                      | some val =>
                                        PqRegistrationsFv.insertStateGas fork
                                          (PqRegistrationsFv.originalOf state message.currentTarget)
                                          (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                                            (message.calldata.extract 48 88))
                                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
                                      | none => 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_stateGas_builder_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.stateGas_le_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      135500 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            meter.spill = 0 ∧ meter.baseline = meter.reservoir →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                                      ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                                        ↑{slot ∈
                                                PqRegistrationsFv.writtenSlots
                                                  (PqRegistrationsFv.insertWrites
                                                    (PqRegistrationsFv.validatorRequestWords message.caller
                                                      message.calldata)
                                                    (EthLib.Execution.Blocks.SystemContract.storageOf state
                                                      message.currentTarget)) |
                                              PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                                EthLib.Execution.Blocks.SystemContract.storageOf state
                                                    message.currentTarget slot =
                                                  0}.card ∧
                                    (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                                      6 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.stateGas_le_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.stateGas_le_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      113400 * EthLib.Execution.Evm.storageGasScale fork + 30000 ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          PqRegistrationsFv.ValueMoves message state →
                            meter.spill = 0 ∧ meter.baseline = meter.reservoir →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                                      ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                                        ↑{slot ∈
                                                PqRegistrationsFv.writtenSlots
                                                  (PqRegistrationsFv.insertWrites
                                                    (PqRegistrationsFv.builderWords message.caller
                                                      (message.calldata.extract 0 48) (message.calldata.extract 48 88))
                                                    (EthLib.Execution.Blocks.SystemContract.storageOf state
                                                      message.currentTarget)) |
                                              PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                                EthLib.Execution.Blocks.SystemContract.storageOf state
                                                    message.currentTarget slot =
                                                  0}.card ∧
                                    (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                                      5 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.stateGas_le_builder_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_stateGas_safe_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended :
    { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed - meter.stateGasUsed =
                        PqRegistrationsFv.insertStateGas fork (PqRegistrationsFv.originalOf state message.currentTarget)
                          (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_stateGas_safe_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_stateGas_safe_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended :
    { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed - meter.stateGasUsed =
                        PqRegistrationsFv.insertStateGas fork (PqRegistrationsFv.originalOf state message.currentTarget)
                          (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                            (message.calldata.extract 48 88))
                          (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_stateGas_safe_builder_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.stateGas_le_safe_validator_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended :
    { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                          ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                            ↑{slot ∈
                                    PqRegistrationsFv.writtenSlots
                                      (PqRegistrationsFv.insertWrites
                                        (PqRegistrationsFv.validatorRequestWords message.caller message.calldata)
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state
                                          message.currentTarget)) |
                                  PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                    EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget slot =
                                      0}.card ∧
                        (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                          6 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.stateGas_le_safe_validator_from

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.stateGas_le_safe_builder_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verdict effective : ByteArray → Bool}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended :
    { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
      EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.calldata.size < 2 ^ 256 →
            PqRegistrationsFv.VerifierAt state verdict effective →
              (state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                    Except.ok PqRegistrationsFv.Verifier.CODE →
                  PqRegistrationsFv.VerifierSound fork verdict) →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    (↑ended).error = none →
                      (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                          ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
                            ↑{slot ∈
                                    PqRegistrationsFv.writtenSlots
                                      (PqRegistrationsFv.insertWrites
                                        (PqRegistrationsFv.builderWords message.caller (message.calldata.extract 0 48)
                                          (message.calldata.extract 48 88))
                                        (EthLib.Execution.Blocks.SystemContract.storageOf state
                                          message.currentTarget)) |
                                  PqRegistrationsFv.originalOf state message.currentTarget slot = 0 ∧
                                    EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget slot =
                                      0}.card ∧
                        (↑ended).gas.stateGasUsed - meter.stateGasUsed ≤
                          5 * ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.stateGas_le_safe_builder_from

/-! ## A creation with value -/

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Validator.INITCODE →
        message.codeAddress = none →
          message.value ≠ 0 →
            20 ≤ message.gas →
              (∀ (prepared : EthLib.Execution.State.TransactionState),
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared →
                    message.shouldTransferValue = true →
                      ∃ (moved : EthLib.Execution.State.TransactionState),
                        EthLib.Execution.State.TransactionState.moveEther fork prepared message.caller
                            message.currentTarget message.value =
                          Except.ok moved) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork ℕ //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = some EthLib.Execution.Evm.EvmError.revert ∧
                      (↑ended).output = ByteArray.empty ∧ (↑ended).gas = message.gas - 20 ∧ (↑ended).state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Builder.INITCODE →
        message.codeAddress = none →
          message.value ≠ 0 →
            20 ≤ message.gas →
              (∀ (prepared : EthLib.Execution.State.TransactionState),
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared →
                    message.shouldTransferValue = true →
                      ∃ (moved : EthLib.Execution.State.TransactionState),
                        EthLib.Execution.State.TransactionState.moveEther fork prepared message.caller
                            message.currentTarget message.value =
                          Except.ok moved) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork ℕ //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = some EthLib.Execution.Evm.EvmError.revert ∧
                      (↑ended).output = ByteArray.empty ∧ (↑ended).gas = message.gas - 20 ∧ (↑ended).state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Validator.INITCODE →
        message.codeAddress = none →
          message.value ≠ 0 →
            20 ≤ message.gas →
              (∀ (prepared : EthLib.Execution.State.TransactionState),
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared →
                    message.shouldTransferValue = true →
                      ∃ (moved : EthLib.Execution.State.TransactionState),
                        EthLib.Execution.State.TransactionState.moveEther fork prepared message.caller
                            message.currentTarget message.value =
                          Except.ok moved) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = some EthLib.Execution.Evm.EvmError.revert ∧
                      (↑ended).output = ByteArray.empty ∧
                        (↑ended).gas = EthLib.Execution.Evm.StateGasMeter.start (message.gas - 20) message.reservoir ∧
                          (↑ended).gas.stateGasUsed = 0 ∧ (↑ended).state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value_stateGas

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Builder.INITCODE →
        message.codeAddress = none →
          message.value ≠ 0 →
            20 ≤ message.gas →
              (∀ (prepared : EthLib.Execution.State.TransactionState),
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared →
                    message.shouldTransferValue = true →
                      ∃ (moved : EthLib.Execution.State.TransactionState),
                        EthLib.Execution.State.TransactionState.moveEther fork prepared message.caller
                            message.currentTarget message.value =
                          Except.ok moved) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = some EthLib.Execution.Evm.EvmError.revert ∧
                      (↑ended).output = ByteArray.empty ∧
                        (↑ended).gas = EthLib.Execution.Evm.StateGasMeter.start (message.gas - 20) message.reservoir ∧
                          (↑ended).gas.stateGasUsed = 0 ∧ (↑ended).state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value_stateGas

/-! ## The factory from Glamsterdam, with bounds on its start meter -/

/--
info: @PqRegistrationsFv.Validator.runFrame_factory_stateGas_of_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray} {meter : EthLib.Execution.Evm.StateGasMeter},
      message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
        message.calldata =
            EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Validator.SALT ++ PqRegistrationsFv.Validator.INITCODE →
          message.isStatic = false →
            message.value = 0 →
              (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                  EthLib.Execution.State.MAX_NONCE →
                message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                  state.accountDeployable PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true →
                    PqRegistrationsFv.Validator.FACTORY_EXEC_GAS +
                            (PqRegistrationsFv.Validator.newAccountGas state +
                                PqRegistrationsFv.Validator.DEPLOY_STATE_GAS -
                              meter.reservoir) +
                          64 * 44 ≤
                        meter.gasLeft →
                      64 *
                            (PqRegistrationsFv.Validator.FACTORY_EXEC_GAS +
                                PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS +
                              (PqRegistrationsFv.Validator.newAccountGas state +
                                  PqRegistrationsFv.Validator.DEPLOY_STATE_GAS -
                                meter.reservoir)) ≤
                          63 * meter.gasLeft →
                        ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                          EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode message 0
                              [] ByteArray.empty meter.gasLeft state substate returnData
                              (EthLib.Execution.Evm.Logic.asCounter evm meter.gasLeft) →
                            evm.gas = meter →
                              ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                                ∃ stopped,
                                  EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                        (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                      Except.ok stopped ∧
                                    stopped.running = false ∧
                                      stopped.error = none ∧
                                        stopped.output =
                                            {
                                              data :=
                                                PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                          stopped.gas =
                                              PqRegistrationsFv.factoryMeter meter
                                                PqRegistrationsFv.Validator.FACTORY_EXEC_GAS
                                                (PqRegistrationsFv.Validator.newAccountGas state)
                                                PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS
                                                PqRegistrationsFv.Validator.DEPLOY_STATE_GAS 44 ∧
                                            stopped.gas.stateGasUsed =
                                                meter.stateGasUsed +
                                                    ↑(PqRegistrationsFv.Validator.newAccountGas state) +
                                                  ↑PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ∧
                                              stopped.state.getAccountCode
                                                  PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                                Except.ok PqRegistrationsFv.Validator.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.runFrame_factory_stateGas_of_meter

/--
info: @PqRegistrationsFv.Builder.runFrame_factory_stateGas_of_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray} {meter : EthLib.Execution.Evm.StateGasMeter},
      message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
        message.calldata =
            EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Builder.SALT ++ PqRegistrationsFv.Builder.INITCODE →
          message.isStatic = false →
            message.value = 0 →
              (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                  EthLib.Execution.State.MAX_NONCE →
                message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                  state.accountDeployable PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true →
                    PqRegistrationsFv.Builder.FACTORY_EXEC_GAS +
                            (PqRegistrationsFv.Builder.newAccountGas state +
                                PqRegistrationsFv.Builder.DEPLOY_STATE_GAS -
                              meter.reservoir) +
                          64 * 44 ≤
                        meter.gasLeft →
                      64 *
                            (PqRegistrationsFv.Builder.FACTORY_EXEC_GAS + PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS +
                              (PqRegistrationsFv.Builder.newAccountGas state +
                                  PqRegistrationsFv.Builder.DEPLOY_STATE_GAS -
                                meter.reservoir)) ≤
                          63 * meter.gasLeft →
                        ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                          EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode message 0
                              [] ByteArray.empty meter.gasLeft state substate returnData
                              (EthLib.Execution.Evm.Logic.asCounter evm meter.gasLeft) →
                            evm.gas = meter →
                              ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                                ∃ stopped,
                                  EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                        (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                      Except.ok stopped ∧
                                    stopped.running = false ∧
                                      stopped.error = none ∧
                                        stopped.output =
                                            {
                                              data :=
                                                PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                          stopped.gas =
                                              PqRegistrationsFv.factoryMeter meter
                                                PqRegistrationsFv.Builder.FACTORY_EXEC_GAS
                                                (PqRegistrationsFv.Builder.newAccountGas state)
                                                PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS
                                                PqRegistrationsFv.Builder.DEPLOY_STATE_GAS 44 ∧
                                            stopped.gas.stateGasUsed =
                                                meter.stateGasUsed + ↑(PqRegistrationsFv.Builder.newAccountGas state) +
                                                  ↑PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ∧
                                              stopped.state.getAccountCode
                                                  PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                                Except.ok PqRegistrationsFv.Builder.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.runFrame_factory_stateGas_of_meter

/--
info: PqRegistrationsFv.writesStateGas.eq_1 : ∀ (fork : EthLib.Base.Fork) (original x : EthLib.Base.U256 → EthLib.Base.U256),
  PqRegistrationsFv.writesStateGas fork original [] x = 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.writesStateGas.eq_1

/--
info: PqRegistrationsFv.writesStateGas.eq_2 : ∀ (fork : EthLib.Base.Fork) (original x : EthLib.Base.U256 → EthLib.Base.U256)
  (slot word : EthLib.Base.U256) (rest : List (EthLib.Base.U256 × EthLib.Base.U256)),
  PqRegistrationsFv.writesStateGas fork original ((slot, word) :: rest) x =
    ↑(EthLib.Execution.Evm.sstoreStateGas fork (original slot) (x slot) word) -
        ↑(EthLib.Execution.Evm.sstoreStateRefill fork (original slot) (x slot) word) +
      PqRegistrationsFv.writesStateGas fork original rest (EthLib.Execution.Blocks.RequestQueue.setSlot x slot word)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.writesStateGas.eq_2

/--
info: @PqRegistrationsFv.writeStateGas_eq : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ (original current new : EthLib.Base.U256),
      ↑(EthLib.Execution.Evm.sstoreStateGas fork original current new) -
          ↑(EthLib.Execution.Evm.sstoreStateRefill fork original current new) =
        ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS *
          ((if original = 0 ∧ new ≠ 0 then 1 else 0) - if original = 0 ∧ current ≠ 0 then 1 else 0)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.writeStateGas_eq

/--
info: @PqRegistrationsFv.stateGasUsed_processMessage_of_error_from : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  meter.spill = 0 ∧ meter.baseline = meter.reservoir →
    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
      (↑ended).error ≠ none → (↑ended).gas.stateGasUsed = meter.stateGasUsed
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.stateGasUsed_processMessage_of_error_from

/-! ## The deployment from Glamsterdam, under the state gas meter -/

/--
info: @PqRegistrationsFv.Validator.processCreateMessage_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Validator.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS ≤ message.gas →
              PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ≤
                  message.reservoir + (message.gas - PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS) →
                ∃ prepared deployed ended,
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared ∧
                    EthLib.Execution.State.TransactionState.setCode fork prepared message.currentTarget
                          PqRegistrationsFv.Validator.CODE =
                        Except.ok deployed ∧
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧
                          (↑ended).state = deployed ∧
                            (↑ended).substate = substate ∧
                              (↑ended).gas =
                                PqRegistrationsFv.chargedMeter
                                  (EthLib.Execution.Evm.StateGasMeter.start message.gas message.reservoir)
                                  PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS
                                  PqRegistrationsFv.Validator.DEPLOY_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_stateGas

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.processCreateMessage_getAccountCode_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Validator.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS ≤ message.gas →
              PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ≤
                  message.reservoir + (message.gas - PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = none ∧
                      (↑ended).state.getAccountCode message.currentTarget = Except.ok PqRegistrationsFv.Validator.CODE ∧
                        (↑ended).gas =
                            PqRegistrationsFv.chargedMeter
                              (EthLib.Execution.Evm.StateGasMeter.start message.gas message.reservoir)
                              PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ∧
                          (↑ended).gas.stateGasUsed = ↑PqRegistrationsFv.Validator.DEPLOY_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.processCreateMessage_getAccountCode_stateGas

/--
info: @PqRegistrationsFv.Validator.runFrame_initcode_reverts_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas reservoir : ℕ}
      {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Validator.INITCODE →
        message.value ≠ 0 →
          20 ≤ gas →
            ∀ {bound : ℕ} {runChild : EthLib.Execution.Evm.MessageRunner fork EthLib.Execution.Evm.StateGasMeter bound}
              (within :
                EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.StateGasMeter.start gas reservoir) ≤ bound),
              ∃ stopped,
                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild
                      (EthLib.Execution.Evm.startFrame message state substate
                        (EthLib.Execution.Evm.StateGasMeter.start gas reservoir))
                      within =
                    Except.ok stopped ∧
                  stopped.running = false ∧
                    stopped.error = some EthLib.Execution.Evm.EvmError.revert ∧
                      stopped.output = ByteArray.empty ∧
                        stopped.gas = EthLib.Execution.Evm.StateGasMeter.start (gas - 20) reservoir ∧
                          stopped.state = state ∧ stopped.substate = substate
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.runFrame_initcode_reverts_stateGas

/--
info: @PqRegistrationsFv.Validator.runFrame_factory_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray} {meter : EthLib.Execution.Evm.StateGasMeter},
      message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
        message.calldata =
            EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Validator.SALT ++ PqRegistrationsFv.Validator.INITCODE →
          message.isStatic = false →
            message.value = 0 →
              (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                  EthLib.Execution.State.MAX_NONCE →
                message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                  state.accountDeployable PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true →
                    PqRegistrationsFv.Validator.FACTORY_EXEC_GAS ≤ meter.gasLeft →
                      PqRegistrationsFv.Validator.newAccountGas state ≤
                          meter.reservoir + (meter.gasLeft - PqRegistrationsFv.Validator.FACTORY_EXEC_GAS) →
                        64 * 44 ≤ (PqRegistrationsFv.Validator.stakedMeter meter state).gasLeft →
                          PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS ≤
                              (PqRegistrationsFv.Validator.stakedMeter meter state).gasLeft -
                                (PqRegistrationsFv.Validator.stakedMeter meter state).gasLeft / 64 →
                            PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ≤
                                (PqRegistrationsFv.Validator.stakedMeter meter state).reservoir +
                                  ((PqRegistrationsFv.Validator.stakedMeter meter state).gasLeft -
                                      (PqRegistrationsFv.Validator.stakedMeter meter state).gasLeft / 64 -
                                    PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS) →
                              ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                                EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode
                                    message 0 [] ByteArray.empty meter.gasLeft state substate returnData
                                    (EthLib.Execution.Evm.Logic.asCounter evm meter.gasLeft) →
                                  evm.gas = meter →
                                    ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                                      ∃ stopped,
                                        EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                              (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                            Except.ok stopped ∧
                                          stopped.running = false ∧
                                            stopped.error = none ∧
                                              stopped.output =
                                                  {
                                                    data :=
                                                      PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                                stopped.gas =
                                                    PqRegistrationsFv.factoryMeter meter
                                                      PqRegistrationsFv.Validator.FACTORY_EXEC_GAS
                                                      (PqRegistrationsFv.Validator.newAccountGas state)
                                                      PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS
                                                      PqRegistrationsFv.Validator.DEPLOY_STATE_GAS 44 ∧
                                                  stopped.gas.stateGasUsed =
                                                      meter.stateGasUsed +
                                                          ↑(PqRegistrationsFv.Validator.newAccountGas state) +
                                                        ↑PqRegistrationsFv.Validator.DEPLOY_STATE_GAS ∧
                                                    stopped.state.getAccountCode
                                                        PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                                      Except.ok PqRegistrationsFv.Validator.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.runFrame_factory_stateGas

/--
info: @PqRegistrationsFv.Builder.processCreateMessage_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Builder.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS ≤ message.gas →
              PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ≤
                  message.reservoir + (message.gas - PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS) →
                ∃ prepared deployed ended,
                  EthLib.Execution.Evm.prepareCreation fork state message.currentTarget = Except.ok prepared ∧
                    EthLib.Execution.State.TransactionState.setCode fork prepared message.currentTarget
                          PqRegistrationsFv.Builder.CODE =
                        Except.ok deployed ∧
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧
                          (↑ended).state = deployed ∧
                            (↑ended).substate = substate ∧
                              (↑ended).gas =
                                PqRegistrationsFv.chargedMeter
                                  (EthLib.Execution.Evm.StateGasMeter.start message.gas message.reservoir)
                                  PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS PqRegistrationsFv.Builder.DEPLOY_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_stateGas

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.processCreateMessage_getAccountCode_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Builder.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS ≤ message.gas →
              PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ≤
                  message.reservoir + (message.gas - PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS) →
                ∃ (ended :
                  { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                    EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processCreateMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    (↑ended).error = none ∧
                      (↑ended).state.getAccountCode message.currentTarget = Except.ok PqRegistrationsFv.Builder.CODE ∧
                        (↑ended).gas =
                            PqRegistrationsFv.chargedMeter
                              (EthLib.Execution.Evm.StateGasMeter.start message.gas message.reservoir)
                              PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ∧
                          (↑ended).gas.stateGasUsed = ↑PqRegistrationsFv.Builder.DEPLOY_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.processCreateMessage_getAccountCode_stateGas

/--
info: @PqRegistrationsFv.Builder.runFrame_initcode_reverts_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.shapella ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {gas reservoir : ℕ}
      {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
      message.code = PqRegistrationsFv.Builder.INITCODE →
        message.value ≠ 0 →
          20 ≤ gas →
            ∀ {bound : ℕ} {runChild : EthLib.Execution.Evm.MessageRunner fork EthLib.Execution.Evm.StateGasMeter bound}
              (within :
                EthLib.Execution.Evm.GasMeter.gasHeld (EthLib.Execution.Evm.StateGasMeter.start gas reservoir) ≤ bound),
              ∃ stopped,
                EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild
                      (EthLib.Execution.Evm.startFrame message state substate
                        (EthLib.Execution.Evm.StateGasMeter.start gas reservoir))
                      within =
                    Except.ok stopped ∧
                  stopped.running = false ∧
                    stopped.error = some EthLib.Execution.Evm.EvmError.revert ∧
                      stopped.output = ByteArray.empty ∧
                        stopped.gas = EthLib.Execution.Evm.StateGasMeter.start (gas - 20) reservoir ∧
                          stopped.state = state ∧ stopped.substate = substate
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.runFrame_initcode_reverts_stateGas

/--
info: @PqRegistrationsFv.Builder.runFrame_factory_stateGas : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray} {meter : EthLib.Execution.Evm.StateGasMeter},
      message.currentTarget = EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS →
        message.calldata =
            EthLib.Execution.Evm.wordBytes PqRegistrationsFv.Builder.SALT ++ PqRegistrationsFv.Builder.INITCODE →
          message.isStatic = false →
            message.value = 0 →
              (state.getAccount EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS).nonce ≠
                  EthLib.Execution.State.MAX_NONCE →
                message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                  state.accountDeployable PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = true →
                    PqRegistrationsFv.Builder.FACTORY_EXEC_GAS ≤ meter.gasLeft →
                      PqRegistrationsFv.Builder.newAccountGas state ≤
                          meter.reservoir + (meter.gasLeft - PqRegistrationsFv.Builder.FACTORY_EXEC_GAS) →
                        64 * 44 ≤ (PqRegistrationsFv.Builder.stakedMeter meter state).gasLeft →
                          PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS ≤
                              (PqRegistrationsFv.Builder.stakedMeter meter state).gasLeft -
                                (PqRegistrationsFv.Builder.stakedMeter meter state).gasLeft / 64 →
                            PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ≤
                                (PqRegistrationsFv.Builder.stakedMeter meter state).reservoir +
                                  ((PqRegistrationsFv.Builder.stakedMeter meter state).gasLeft -
                                      (PqRegistrationsFv.Builder.stakedMeter meter state).gasLeft / 64 -
                                    PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS) →
                              ∀ {bound : ℕ} {evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter},
                                EthLib.Execution.Evm.Logic.At EthLib.Execution.Evm.DeterministicFactory.runtimeCode
                                    message 0 [] ByteArray.empty meter.gasLeft state substate returnData
                                    (EthLib.Execution.Evm.Logic.asCounter evm meter.gasLeft) →
                                  evm.gas = meter →
                                    ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
                                      ∃ stopped,
                                        EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound
                                              (EthLib.Execution.Evm.processRunner fork bound) evm within =
                                            Except.ok stopped ∧
                                          stopped.running = false ∧
                                            stopped.error = none ∧
                                              stopped.output =
                                                  {
                                                    data :=
                                                      PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS.toArray } ∧
                                                stopped.gas =
                                                    PqRegistrationsFv.factoryMeter meter
                                                      PqRegistrationsFv.Builder.FACTORY_EXEC_GAS
                                                      (PqRegistrationsFv.Builder.newAccountGas state)
                                                      PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS
                                                      PqRegistrationsFv.Builder.DEPLOY_STATE_GAS 44 ∧
                                                  stopped.gas.stateGasUsed =
                                                      meter.stateGasUsed +
                                                          ↑(PqRegistrationsFv.Builder.newAccountGas state) +
                                                        ↑PqRegistrationsFv.Builder.DEPLOY_STATE_GAS ∧
                                                    stopped.state.getAccountCode
                                                        PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS =
                                                      Except.ok PqRegistrationsFv.Builder.CODE
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.runFrame_factory_stateGas

/-! ## The definitions they state -/

/--
info: @[expose] def PqRegistrationsFv.addValidator : (ByteArray → Bool) →
  EthLib.Base.U256 →
    EthLib.Base.Address →
      EthLib.Base.U256 →
        ByteArray →
          (EthLib.Base.U256 → EthLib.Base.U256) → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) :=
fun verdict chainId caller value input read =>
  have pubkey := input.extract 0 48;
  have pqData := input.extract 48 128;
  have consolidation := pqData.extract 0 32 == PqRegistrationsFv.zeros 32;
  if value ≠ 0 ∨ read 0 = PqRegistrationsFv.INHIBITOR then none
  else
    if input.size = 2394 then
      have sweep := input.extract 128 130;
      have xmssPubkey := pqData.extract 0 40;
      have message := PqRegistrationsFv.popMessage PqRegistrationsFv.VALIDATOR_POP_DOMAIN chainId pubkey xmssPubkey;
      if consolidation = true then none
      else
        if verdict (PqRegistrationsFv.verifyCalldata xmssPubkey message (input.extract 130 2394)) = true then
          some
            (PqRegistrationsFv.insert (PqRegistrationsFv.validatorWords caller pubkey pqData sweep) read,
              PqRegistrationsFv.validatorLog caller pubkey pqData sweep)
        else none
    else
      if input.size = 128 then
        if consolidation = true then
          some
            (PqRegistrationsFv.insert
                (PqRegistrationsFv.validatorWords caller pubkey pqData (PqRegistrationsFv.zeros 2)) read,
              PqRegistrationsFv.validatorLog caller pubkey pqData (PqRegistrationsFv.zeros 2))
        else none
      else none
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.addValidator

/--
info: @[expose] def PqRegistrationsFv.addBuilder : (ByteArray → Bool) →
  EthLib.Base.U256 →
    EthLib.Base.Address →
      EthLib.Base.U256 →
        ByteArray →
          (EthLib.Base.U256 → EthLib.Base.U256) → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) :=
fun verdict chainId caller value input read =>
  have pubkey := input.extract 0 48;
  have pqData := input.extract 48 88;
  have message := PqRegistrationsFv.popMessage PqRegistrationsFv.BUILDER_POP_DOMAIN chainId pubkey pqData;
  if
      value = 0 ∧
        read 0 ≠ PqRegistrationsFv.INHIBITOR ∧
          input.size = 2352 ∧
            verdict (PqRegistrationsFv.verifyCalldata pqData message (input.extract 88 2352)) = true then
    some
      (PqRegistrationsFv.insert (PqRegistrationsFv.builderWords caller pubkey pqData) read,
        PqRegistrationsFv.builderLog caller pubkey pqData)
  else none
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.addBuilder

/--
info: @[expose] def PqRegistrationsFv.insert : List EthLib.Base.U256 →
  (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256 :=
fun words read =>
  have start := 4 + read 3 * BitVec.ofNat 256 words.length;
  have stored :=
    List.foldl
      (fun r x =>
        match (motive := EthLib.Base.U256 × ℕ → EthLib.Base.U256 → EthLib.Base.U256) x with
        | (word, j) => EthLib.Execution.Blocks.RequestQueue.setSlot r (start + BitVec.ofNat 256 j) word)
      read words.zipIdx;
  EthLib.Execution.Blocks.RequestQueue.setSlot stored 3 (read 3 + 1)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.insert

/--
info: @[expose] def PqRegistrationsFv.afterDequeue : ℕ →
  (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256 :=
fun max read =>
  have next := BitVec.toNat (read 2) + EthLib.Execution.Blocks.RequestQueue.numDequeued max read;
  if next = BitVec.toNat (read 3) then
    EthLib.Execution.Blocks.RequestQueue.setSlot (EthLib.Execution.Blocks.RequestQueue.setSlot read 2 0) 3 0
  else EthLib.Execution.Blocks.RequestQueue.setSlot read 2 (BitVec.ofNat 256 next)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.afterDequeue

/--
info: @[expose] def PqRegistrationsFv.afterSystemCall : ℕ →
  ByteArray → (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256 :=
fun max input read =>
  if input.size = 0 then EthLib.Execution.Blocks.RequestQueue.setSlot (PqRegistrationsFv.afterDequeue max read) 0 0
  else EthLib.Execution.Blocks.RequestQueue.setSlot read 0 PqRegistrationsFv.INHIBITOR
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.afterSystemCall

/--
info: @[expose] def PqRegistrationsFv.systemCallOutput : ℕ →
  ((EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray) →
    ByteArray → (EthLib.Base.U256 → EthLib.Base.U256) → ByteArray :=
fun max record input read =>
  if input.size = 0 then
    EthLib.Execution.Blocks.RequestQueue.taken record read (EthLib.Execution.Blocks.RequestQueue.numDequeued max read)
  else ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.systemCallOutput

/--
info: @[expose] def PqRegistrationsFv.QueueBounded : (EthLib.Base.U256 → EthLib.Base.U256) → Prop :=
fun read => BitVec.toNat (read 2) ≤ BitVec.toNat (read 3)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.QueueBounded

/--
info: @[expose] def PqRegistrationsFv.validatorWords : EthLib.Base.Address →
  ByteArray → ByteArray → ByteArray → List EthLib.Base.U256 :=
fun caller pubkey pqData sweep =>
  [EthLib.Execution.Evm.loadWord (sweep ++ PqRegistrationsFv.zeros 10 ++ PqRegistrationsFv.addressBytes caller) 0 32,
    EthLib.Execution.Evm.loadWord pubkey 0 32,
    EthLib.Execution.Evm.loadWord (pubkey.extract 32 48 ++ pqData.extract 0 16) 0 32,
    EthLib.Execution.Evm.loadWord pqData 16 32, EthLib.Execution.Evm.loadWord pqData 48 32]
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorWords

/--
info: @[expose] def PqRegistrationsFv.validatorLog : EthLib.Base.Address → ByteArray → ByteArray → ByteArray → ByteArray :=
fun caller pubkey pqData sweep => PqRegistrationsFv.addressBytes caller ++ pubkey ++ pqData ++ sweep
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorLog

/--
info: @[expose] def PqRegistrationsFv.validatorRecord : (EthLib.Base.U256 → EthLib.Base.U256) →
  EthLib.Base.U256 → ByteArray :=
fun read index =>
  have slot := 4 + 5 * index;
  have first := EthLib.Execution.Evm.wordBytes (read slot);
  first.extract 12 32 ++ EthLib.Execution.Evm.wordBytes (read (slot + 1)) ++
            (EthLib.Execution.Evm.wordBytes (read (slot + 2))).extract 0 16 ++
          (EthLib.Execution.Evm.wordBytes (read (slot + 2))).extract 16 32 ++
        EthLib.Execution.Evm.wordBytes (read (slot + 3)) ++
      EthLib.Execution.Evm.wordBytes (read (slot + 4)) ++
    { data := (first.extract 0 2).data.reverse }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorRecord

/--
info: @[expose] def PqRegistrationsFv.builderWords : EthLib.Base.Address → ByteArray → ByteArray → List EthLib.Base.U256 :=
fun caller pubkey pqData =>
  [caller.toU256, EthLib.Execution.Evm.loadWord pubkey 0 32,
    EthLib.Execution.Evm.loadWord (pubkey.extract 32 48 ++ pqData.extract 0 16) 0 32,
    EthLib.Execution.Evm.loadWord (pqData.extract 16 40 ++ PqRegistrationsFv.zeros 8) 0 32]
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderWords

/--
info: @[expose] def PqRegistrationsFv.builderLog : EthLib.Base.Address → ByteArray → ByteArray → ByteArray :=
fun caller pubkey pqData => PqRegistrationsFv.addressBytes caller ++ pubkey ++ pqData
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderLog

/--
info: @[expose] def PqRegistrationsFv.builderRecord : (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray :=
fun read index =>
  have slot := 4 + 4 * index;
  (EthLib.Execution.Evm.wordBytes (read slot)).extract 12 32 ++ EthLib.Execution.Evm.wordBytes (read (slot + 1)) ++
        (EthLib.Execution.Evm.wordBytes (read (slot + 2))).extract 0 16 ++
      (EthLib.Execution.Evm.wordBytes (read (slot + 2))).extract 16 32 ++
    (EthLib.Execution.Evm.wordBytes (read (slot + 3))).extract 0 24
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderRecord

/--
info: @[expose] def PqRegistrationsFv.popMessage : EthLib.Base.U256 → EthLib.Base.U256 → ByteArray → ByteArray → ByteArray :=
fun domain chainId blsPubkey xmssPubkey =>
  EthLib.Execution.Evm.wordBytes
      (EthLib.Execution.Evm.keccak
        (EthLib.Execution.Evm.wordBytes domain ++ EthLib.Execution.Evm.wordBytes chainId ++ blsPubkey ++ xmssPubkey)) ++
    PqRegistrationsFv.zeros 8
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.popMessage

/--
info: @[expose] def PqRegistrationsFv.verifyCalldata : ByteArray → ByteArray → ByteArray → ByteArray :=
fun pk message sig =>
  have pkAt := 3 * 32;
  have messageAt := pkAt + (PqRegistrationsFv.abiBytes pk).size;
  have sigAt := messageAt + (PqRegistrationsFv.abiBytes message).size;
  PqRegistrationsFv.VERIFY_SELECTOR ++ EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 pkAt) ++
            EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 messageAt) ++
          EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 sigAt) ++
        PqRegistrationsFv.abiBytes pk ++
      PqRegistrationsFv.abiBytes message ++
    PqRegistrationsFv.abiBytes sig
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.verifyCalldata

/--
info: @[expose] def PqRegistrationsFv.abiBytes : ByteArray → ByteArray :=
fun bytes =>
  EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 bytes.size) ++ bytes ++
    PqRegistrationsFv.zeros ((32 - bytes.size % 32) % 32)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.abiBytes

/--
info: @[expose] def PqRegistrationsFv.zeros : ℕ → ByteArray :=
fun n => { data := Array.replicate n 0 }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.zeros

/--
info: @[expose] def PqRegistrationsFv.addressBytes : EthLib.Base.Address → ByteArray :=
fun address => (EthLib.Execution.Evm.wordBytes address.toU256).extract 12 32
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.addressBytes

/--
info: @[expose] def PqRegistrationsFv.INHIBITOR : EthLib.Base.U256 :=
BitVec.allOnes 256
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.INHIBITOR

/--
info: @[expose] def PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 1408972281111343184203052841954552627050088006787
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS

/--
info: @[expose] def PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 419280235654223452200800731119395195905930593411
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS

/--
info: @[expose] def PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 565656014970729247480714450931323317026814657667
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS

/--
info: @[expose] def PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK : ℕ :=
1024
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK

/--
info: @[expose] def PqRegistrationsFv.VALIDATOR_POP_DOMAIN : EthLib.Base.U256 :=
83687042065174572953891278515441280999042611935803560315931221644933411525427
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VALIDATOR_POP_DOMAIN

/--
info: @[expose] def PqRegistrationsFv.BUILDER_POP_DOMAIN : EthLib.Base.U256 :=
39049072628142413127292507308549251576870963072929947089472352901285025597555
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.BUILDER_POP_DOMAIN

/--
info: @[expose] def PqRegistrationsFv.VERIFY_SELECTOR : ByteArray :=
{ data := #[222, 143, 80, 161] }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VERIFY_SELECTOR

/--
info: @[expose] def PqRegistrationsFv.VERIFIER_GAS : ℕ :=
19847
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VERIFIER_GAS

/--
info: @[expose] def PqRegistrationsFv.VerifierCall : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 =>
  message.value = 0 ∧
    PqRegistrationsFv.VERIFIER_GAS ≤ message.gas ∧
      ∃ pk signed sig,
        pk.size = 40 ∧
          signed.size = 40 ∧ sig.size = 2264 ∧ message.calldata = PqRegistrationsFv.verifyCalldata pk signed sig
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierCall

/--
info: @[expose] def PqRegistrationsFv.VerifierAnswers : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState →
        EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} verdict message state substate stopped =>
  stopped.error = none ∧
    stopped.output = EthLib.Execution.Evm.wordBytes (if verdict message.calldata = true then 1 else 0) ∧
      stopped.state = state ∧ stopped.substate = substate ∧ message.gas - PqRegistrationsFv.VERIFIER_GAS ≤ stopped.gas
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierAnswers

/--
info: @[reducible, expose] def PqRegistrationsFv.Verifies : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Evm fork ℕ → EthLib.Execution.Evm.Message fork → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} verdict =>
  EthLib.Execution.Evm.Logic.RunsAs PqRegistrationsFv.Verifier.CODE PqRegistrationsFv.VerifierCall
    (PqRegistrationsFv.VerifierAnswers verdict)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Verifies

/--
info: @[reducible, expose] def PqRegistrationsFv.VerifiesUpToGas : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Evm fork ℕ → EthLib.Execution.Evm.Message fork → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} verdict =>
  EthLib.Execution.Evm.Logic.RunsAsUpToGas PqRegistrationsFv.Verifier.CODE PqRegistrationsFv.VerifierCall
    (PqRegistrationsFv.VerifierAnswers verdict)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifiesUpToGas

/--
info: @[reducible, expose] def PqRegistrationsFv.VerifiesMeter : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter →
      EthLib.Execution.Evm.Message fork → EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter → Prop :=
fun {fork} verdict =>
  EthLib.Execution.Evm.Logic.RunsAsMeter PqRegistrationsFv.Verifier.CODE PqRegistrationsFv.VerifierCall
    (PqRegistrationsFv.VerifierAnswers verdict)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifiesMeter

/--
info: @[expose] def EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 447301751254033913445893214690834296930546521452
-/
#guard_msgs (whitespace := lax) in
#print EthLib.Execution.Evm.DeterministicFactory.FACTORY_ADDRESS

/--
info: @[expose] def EthLib.Execution.Evm.DeterministicFactory.runtimeCode : ByteArray :=
{
  data :=
    (have y :=
        have y :=
          have y :=
            have y := [96, 20, 96, 12, 243];
            82 :: 80 :: 80 :: 80 :: y;
          have y := 130 :: 253 :: 91 :: 128 :: 130 :: y;
          96 :: 57 :: 87 :: 129 :: y;
        have y :=
          have y := 52 :: 245 :: 128 :: 21 :: 21 :: y;
          128 :: 53 :: 130 :: 130 :: y;
        have y := 96 :: 32 :: 130 :: 55 :: y;
        1 :: 96 :: 0 :: 129 :: y;
      have y :=
        have y :=
          have y := 255 :: 255 :: 255 :: 224 :: 54 :: y;
          255 :: 255 :: 255 :: 255 :: y;
        have y := 255 :: 255 :: 255 :: 255 :: y;
        255 :: 255 :: 255 :: 255 :: y;
      have y :=
        have y := 255 :: 255 :: 255 :: 255 :: 255 :: y;
        255 :: 255 :: 255 :: 255 :: y;
      have y := 255 :: 255 :: 255 :: 255 :: y;
      127 :: 255 :: 255 :: 255 :: y).toArray }
-/
#guard_msgs (whitespace := lax) in
#print EthLib.Execution.Evm.DeterministicFactory.runtimeCode

/--
info: @[expose] def PqRegistrationsFv.Validator.SALT : EthLib.Base.U256 :=
79058036
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.SALT

/--
info: @[expose] def PqRegistrationsFv.Validator.DEPLOY_GAS : ℕ :=
PqRegistrationsFv.Validator.INITCODE_GAS +
  PqRegistrationsFv.Validator.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CODE_DEPOSIT_PER_BYTE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.DEPLOY_GAS

/--
info: @[expose] def PqRegistrationsFv.Validator.FACTORY_GAS : ℕ :=
143566
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.FACTORY_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.SALT : EthLib.Base.U256 :=
58387999
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.SALT

/--
info: @[expose] def PqRegistrationsFv.Builder.DEPLOY_GAS : ℕ :=
PqRegistrationsFv.Builder.INITCODE_GAS +
  PqRegistrationsFv.Builder.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CODE_DEPOSIT_PER_BYTE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.DEPLOY_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.FACTORY_GAS : ℕ :=
129298
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.FACTORY_GAS

/--
info: @[expose] def PqRegistrationsFv.xmssVerdict : ByteArray → Bool :=
fun calldata =>
  match LeanXmssFv.decode calldata with
  | some call => LeanXmssFv.accepts call
  | none => false
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.xmssVerdict

/--
info: @[expose] def PqRegistrationsFv.AddLive : {fork : EthLib.Base.Fork} →
  Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState →
        EthLib.Execution.Evm.Substate →
          {Meter : Type} → [EthLib.Execution.Evm.GasMeter Meter] → EthLib.Execution.Evm.Evm fork Meter → Prop :=
fun {fork} add message state substate {Meter} [EthLib.Execution.Evm.GasMeter Meter] ended =>
  match add with
  | some (store, data) =>
    ended.error = none ∧
      ended.output = ByteArray.empty ∧
        EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state ended.state ∧
          ended.substate.logs = substate.logs.push { address := message.currentTarget, topics := [], data := data }
  | none =>
    ended.error = some EthLib.Execution.Evm.EvmError.revert ∧ ended.output = ByteArray.empty ∧ ended.state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.AddLive

/--
info: @[reducible, expose] def PqRegistrationsFv.ValueMoves : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → Prop :=
fun {fork} message state =>
  message.shouldTransferValue = true →
    message.value ≠ 0 →
      ∃ moved,
        EthLib.Execution.State.TransactionState.moveEther fork (EthLib.Execution.Evm.startState fork message state)
            message.caller message.currentTarget message.value =
          Except.ok moved
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.ValueMoves

/--
info: @[expose] def PqRegistrationsFv.insertWrites : List EthLib.Base.U256 →
  (EthLib.Base.U256 → EthLib.Base.U256) → List (EthLib.Base.U256 × EthLib.Base.U256) :=
fun words read =>
  have start := 4 + read 3 * BitVec.ofNat 256 words.length;
  List.map
      (fun x =>
        match x with
        | (word, j) => (start + BitVec.ofNat 256 j, word))
      words.zipIdx ++
    [(3, read 3 + 1)]
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.insertWrites

/--
info: @[expose] def PqRegistrationsFv.insertStateGas : EthLib.Base.Fork →
  (EthLib.Base.U256 → EthLib.Base.U256) → List EthLib.Base.U256 → (EthLib.Base.U256 → EthLib.Base.U256) → ℤ :=
fun fork original words read =>
  PqRegistrationsFv.writesStateGas fork original (PqRegistrationsFv.insertWrites words read) read
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.insertStateGas

/--
info: @[expose] def PqRegistrationsFv.validatorRequestWords : EthLib.Base.Address → ByteArray → List EthLib.Base.U256 :=
fun caller input =>
  PqRegistrationsFv.validatorWords caller (input.extract 0 48) (input.extract 48 128)
    (if input.size = 2394 then input.extract 128 130 else PqRegistrationsFv.zeros 2)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorRequestWords

/--
info: @[expose] def PqRegistrationsFv.originalOf : EthLib.Execution.State.TransactionState →
  EthLib.Base.Address → EthLib.Base.U256 → EthLib.Base.U256 :=
fun state address slot => state.getStorageOriginal address slot.toBeBytes
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.originalOf

/--
info: @[expose] def PqRegistrationsFv.writtenSlots : List (EthLib.Base.U256 × EthLib.Base.U256) → Finset EthLib.Base.U256 :=
fun writes => (List.map Prod.fst writes).toFinset
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.writtenSlots

/--
info: @[expose] def PqRegistrationsFv.chargedMeter : EthLib.Execution.Evm.StateGasMeter →
  ℕ → ℕ → EthLib.Execution.Evm.StateGasMeter :=
fun meter exec stateGas =>
  { gasLeft := meter.gasLeft - exec - (stateGas - meter.reservoir), reservoir := meter.reservoir - stateGas,
    baseline := meter.baseline, spill := meter.spill + (stateGas - meter.reservoir), committed := meter.committed,
    grant := meter.grant }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.chargedMeter

/--
info: @[expose] def PqRegistrationsFv.factoryMeter : EthLib.Execution.Evm.StateGasMeter →
  ℕ → ℕ → ℕ → ℕ → ℕ → EthLib.Execution.Evm.StateGasMeter :=
fun meter exec newAccount deployExec deployState toReturn =>
  have staked := PqRegistrationsFv.chargedMeter meter exec newAccount;
  have created :=
    PqRegistrationsFv.chargedMeter
      (EthLib.Execution.Evm.StateGasMeter.start (staked.gasLeft - staked.gasLeft / 64) staked.reservoir) deployExec
      deployState;
  have resumed :=
    { gasLeft := staked.gasLeft / 64, reservoir := 0, baseline := staked.baseline, spill := staked.spill,
          committed := staked.committed, grant := staked.grant }.absorb
      created true;
  { gasLeft := resumed.gasLeft - toReturn, reservoir := resumed.reservoir, baseline := resumed.baseline,
    spill := resumed.spill, committed := resumed.committed, grant := resumed.grant }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.factoryMeter

/--
info: @[expose] def PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS : ℕ :=
PqRegistrationsFv.Validator.INITCODE_GAS +
  EthLib.Execution.Evm.GasCosts.OPCODE_KECCAK256_PER_WORD *
    EthLib.Execution.Evm.wordCount PqRegistrationsFv.Validator.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.DEPLOY_EXEC_GAS

/--
info: @[expose] def PqRegistrationsFv.Validator.DEPLOY_STATE_GAS : ℕ :=
PqRegistrationsFv.Validator.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CPSB
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.DEPLOY_STATE_GAS

/--
info: @[expose] def PqRegistrationsFv.Validator.newAccountGas : EthLib.Execution.State.TransactionState → ℕ :=
fun state =>
  if (state.getAccount PqRegistrationsFv.VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS).balance = 0 then
    EthLib.Execution.Evm.GasCosts.NEW_ACCOUNT_STATE_GAS
  else 0
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.newAccountGas

/--
info: @[expose] def PqRegistrationsFv.Validator.FACTORY_EXEC_GAS : ℕ :=
12289
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.FACTORY_EXEC_GAS

/--
info: @[expose] def PqRegistrationsFv.Validator.stakedMeter : EthLib.Execution.Evm.StateGasMeter →
  EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.StateGasMeter :=
fun meter state =>
  PqRegistrationsFv.chargedMeter meter PqRegistrationsFv.Validator.FACTORY_EXEC_GAS
    (PqRegistrationsFv.Validator.newAccountGas state)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.stakedMeter

/--
info: @[expose] def PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS : ℕ :=
PqRegistrationsFv.Builder.INITCODE_GAS +
  EthLib.Execution.Evm.GasCosts.OPCODE_KECCAK256_PER_WORD *
    EthLib.Execution.Evm.wordCount PqRegistrationsFv.Builder.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.DEPLOY_EXEC_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.DEPLOY_STATE_GAS : ℕ :=
PqRegistrationsFv.Builder.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CPSB
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.DEPLOY_STATE_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.newAccountGas : EthLib.Execution.State.TransactionState → ℕ :=
fun state =>
  if (state.getAccount PqRegistrationsFv.BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS).balance = 0 then
    EthLib.Execution.Evm.GasCosts.NEW_ACCOUNT_STATE_GAS
  else 0
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.newAccountGas

/--
info: @[expose] def PqRegistrationsFv.Builder.FACTORY_EXEC_GAS : ℕ :=
12261
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.FACTORY_EXEC_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.stakedMeter : EthLib.Execution.Evm.StateGasMeter →
  EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.StateGasMeter :=
fun meter state =>
  PqRegistrationsFv.chargedMeter meter PqRegistrationsFv.Builder.FACTORY_EXEC_GAS
    (PqRegistrationsFv.Builder.newAccountGas state)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.stakedMeter

/-! ## The definitions behind the safety, liveness and state gas theorems -/

/--
info: @[expose] def PqRegistrationsFv.AddSafe : {fork : EthLib.Base.Fork} →
  Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState →
        EthLib.Execution.Evm.Substate →
          {Meter : Type} → [EthLib.Execution.Evm.GasMeter Meter] → EthLib.Execution.Evm.Evm fork Meter → Prop :=
fun {fork} add message state substate {Meter} [EthLib.Execution.Evm.GasMeter Meter] ended =>
  (ended.error = none →
      match add with
      | some (store, data) =>
        ended.output = ByteArray.empty ∧
          EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget store state ended.state ∧
            ended.substate.logs = substate.logs.push { address := message.currentTarget, topics := [], data := data }
      | none => False) ∧
    (ended.error ≠ none → ended.state.ReadsAs state ∧ ended.output = ByteArray.empty)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.AddSafe

/--
info: @[reducible, expose] def PqRegistrationsFv.addV : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) :=
fun {fork} verdict message state =>
  PqRegistrationsFv.addValidator verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
    message.calldata (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.addV

/--
info: @[reducible, expose] def PqRegistrationsFv.addB : {fork : EthLib.Base.Fork} →
  (ByteArray → Bool) →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray) :=
fun {fork} verdict message state =>
  PqRegistrationsFv.addBuilder verdict (BitVec.ofNat 256 message.blockEnv.chainId.toNat) message.caller message.value
    message.calldata (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.addB

/--
info: @[expose] def PqRegistrationsFv.VerifierAt : EthLib.Execution.State.TransactionState →
  (ByteArray → Bool) → (ByteArray → Bool) → Prop :=
fun state verdict effective =>
  state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
        Except.ok PqRegistrationsFv.Verifier.CODE ∧
      effective = verdict ∨
    state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash = Except.ok ByteArray.empty ∧
      effective = fun x => false
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierAt

/--
info: @[expose] def PqRegistrationsFv.VerifierSound : EthLib.Base.Fork → (ByteArray → Bool) → Prop :=
fun fork verdict =>
  ∀ {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter] [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter]
    (message : EthLib.Execution.Evm.Message fork) (state : EthLib.Execution.State.TransactionState)
    (substate : EthLib.Execution.Evm.Substate) (meter : Meter) (bound : ℕ)
    (runChild : EthLib.Execution.Evm.MessageRunner fork Meter bound)
    (within : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ bound) (stopped : EthLib.Execution.Evm.Evm fork Meter),
    message.code = PqRegistrationsFv.Verifier.CODE →
      PqRegistrationsFv.VerifierCallAnyGas message state substate →
        EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild
              (EthLib.Execution.Evm.startFrame message state substate meter) within =
            Except.ok stopped →
          stopped.error = none →
            stopped.output = EthLib.Execution.Evm.wordBytes (PqRegistrationsFv.answerWord verdict message.calldata) ∧
              stopped.state = state ∧ stopped.substate = substate
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierSound

/--
info: @[expose] def PqRegistrationsFv.VerifierCallAnyGas : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 =>
  message.value = 0 ∧
    ∃ pk signed sig,
      pk.size = 40 ∧
        signed.size = 40 ∧ sig.size = 2264 ∧ message.calldata = PqRegistrationsFv.verifyCalldata pk signed sig
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierCallAnyGas

/--
info: @[expose] def PqRegistrationsFv.NoPrecompileAtVerifier : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → Prop :=
fun {fork} message =>
  ∀ (address : EthLib.Base.Address),
    message.txEnv.precompiles PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS = some address →
      EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat address.toU256) = false
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.NoPrecompileAtVerifier

/--
info: @[expose] def PqRegistrationsFv.VerifierMessage : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Evm fork ℕ → EthLib.Execution.Evm.Message fork → Prop :=
fun {fork} caller message =>
  message.code = PqRegistrationsFv.Verifier.CODE ∧
    message.target.isSome = true ∧
      ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
        EthLib.Execution.Evm.precompileAddress fork message = none ∧
          PqRegistrationsFv.VerifierCall message caller.state caller.substate.child
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.VerifierMessage

/--
info: @[reducible, expose] def PqRegistrationsFv.answerWord : (ByteArray → Bool) → ByteArray → EthLib.Base.U256 :=
fun verdict calldata => if verdict calldata = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.answerWord

/--
info: @[reducible, expose] def PqRegistrationsFv.popKey : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → ByteArray :=
fun {fork} message => { data := (EthLib.Execution.Evm.bufferRead message.calldata 48 40).toArray }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.popKey

/--
info: @[reducible, expose] def PqRegistrationsFv.popSig : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → ℕ → ByteArray :=
fun {fork} message sigAt => { data := (EthLib.Execution.Evm.bufferRead message.calldata sigAt 2264).toArray }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.popSig

/--
info: @[reducible, expose] def PqRegistrationsFv.popHash : {fork : EthLib.Base.Fork} →
  EthLib.Base.U256 → EthLib.Execution.Evm.Message fork → EthLib.Base.U256 :=
fun {fork} domain message =>
  EthLib.Execution.Evm.keccak
    (EthLib.Execution.Evm.wordBytes domain ++
      (EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 message.blockEnv.chainId.toNat) ++
        { data := (EthLib.Execution.Evm.bufferRead message.calldata 0 88).toArray }))
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.popHash

/--
info: @[expose] def PqRegistrationsFv.Validator.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat PqRegistrationsFv.Validator.CODE_NUMBER PqRegistrationsFv.Validator.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.CODE

/--
info: @[expose] def PqRegistrationsFv.Validator.CODE_SIZE : ℕ :=
547
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.CODE_SIZE

/--
info: @[expose] def PqRegistrationsFv.Validator.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat PqRegistrationsFv.Validator.INITCODE_NUMBER
  PqRegistrationsFv.Validator.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.INITCODE

/--
info: @[expose] def PqRegistrationsFv.Validator.INITCODE_SIZE : ℕ :=
565
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.INITCODE_SIZE

/--
info: @[expose] def PqRegistrationsFv.Validator.INITCODE_GAS : ℕ :=
139
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Validator.INITCODE_GAS

/--
info: @[expose] def PqRegistrationsFv.Builder.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat PqRegistrationsFv.Builder.CODE_NUMBER PqRegistrationsFv.Builder.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.CODE

/--
info: @[expose] def PqRegistrationsFv.Builder.CODE_SIZE : ℕ :=
477
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.CODE_SIZE

/--
info: @[expose] def PqRegistrationsFv.Builder.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat PqRegistrationsFv.Builder.INITCODE_NUMBER
  PqRegistrationsFv.Builder.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.INITCODE

/--
info: @[expose] def PqRegistrationsFv.Builder.INITCODE_SIZE : ℕ :=
495
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.INITCODE_SIZE

/--
info: @[expose] def PqRegistrationsFv.Builder.INITCODE_GAS : ℕ :=
121
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Builder.INITCODE_GAS

/--
info: @[expose] def PqRegistrationsFv.Verifier.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat PqRegistrationsFv.Verifier.CODE_NUMBER PqRegistrationsFv.Verifier.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Verifier.CODE

/--
info: @[expose] def PqRegistrationsFv.Verifier.CODE_SIZE : ℕ :=
780
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Verifier.CODE_SIZE

/-! ## The queue is first in, first out -/

/--
info: @PqRegistrationsFv.queueOf_insert : ∀ {width : ℕ} {words : List EthLib.Base.U256}
  {read : EthLib.Base.U256 → EthLib.Base.U256},
  words.length = width →
    0 < width →
      PqRegistrationsFv.QueueBounded read →
        4 + (BitVec.toNat (read 3) + 1) * width ≤ 2 ^ 256 →
          PqRegistrationsFv.queueOf width (PqRegistrationsFv.insert words read) =
            PqRegistrationsFv.queueOf width read ++ [words]
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueOf_insert

/--
info: @PqRegistrationsFv.queueOf_afterSystemCall : ∀ {width max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.QueueBounded read →
    PqRegistrationsFv.QueueFits width read →
      PqRegistrationsFv.queueOf width (PqRegistrationsFv.afterSystemCall max ByteArray.empty read) =
        List.drop max (PqRegistrationsFv.queueOf width read)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueOf_afterSystemCall

/--
info: @PqRegistrationsFv.systemCallOutput_eq : ∀ {width max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256}
  {record : (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray}
  {recordOf : List EthLib.Base.U256 → ByteArray},
  (∀ (i : ℕ), record read (BitVec.ofNat 256 i) = recordOf (PqRegistrationsFv.requestAt width read i)) →
    PqRegistrationsFv.systemCallOutput max record ByteArray.empty read =
      PqRegistrationsFv.concatBytes (List.map recordOf (List.take max (PqRegistrationsFv.queueOf width read)))
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.systemCallOutput_eq

/--
info: @PqRegistrationsFv.takenRequests_empty : ∀ {width max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.takenRequests width max ByteArray.empty read = List.take max (PqRegistrationsFv.queueOf width read)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.takenRequests_empty

/--
info: @PqRegistrationsFv.afterSystemCall_reset : ∀ {max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.QueueBounded read →
    EthLib.Execution.Blocks.RequestQueue.numDequeued max read = BitVec.toNat (read 3) - BitVec.toNat (read 2) →
      PqRegistrationsFv.afterSystemCall max ByteArray.empty read 2 = 0 ∧
        PqRegistrationsFv.afterSystemCall max ByteArray.empty read 3 = 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.afterSystemCall_reset

/--
info: @PqRegistrationsFv.afterSystemCall_clears : ∀ {max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.afterSystemCall max ByteArray.empty read 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.afterSystemCall_clears

/--
info: @PqRegistrationsFv.afterSystemCall_inhibits : ∀ {max : ℕ} {read : EthLib.Base.U256 → EthLib.Base.U256}
  {record : (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray} {input : ByteArray},
  input.size ≠ 0 →
    PqRegistrationsFv.afterSystemCall max input read 0 = PqRegistrationsFv.INHIBITOR ∧
      (∀ (s : EthLib.Base.U256), s ≠ 0 → PqRegistrationsFv.afterSystemCall max input read s = read s) ∧
        PqRegistrationsFv.systemCallOutput max record input read = ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.afterSystemCall_inhibits

/--
info: @PqRegistrationsFv.chunks_concatBytes : ∀ {size : ℕ},
  0 < size →
    ∀ (parts : List ByteArray),
      (∀ part ∈ parts, part.size = size) → PqRegistrationsFv.chunks size (PqRegistrationsFv.concatBytes parts) = parts
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.chunks_concatBytes

/--
info: @PqRegistrationsFv.Contract.fifo : ∀ {c : PqRegistrationsFv.Contract} {recordOf : List EthLib.Base.U256 → ByteArray},
  0 < c.width →
    (∀ (call : PqRegistrationsFv.Call), (c.words call).length = c.width) →
      (∀ (call : PqRegistrationsFv.Call) (read store : EthLib.Base.U256 → EthLib.Base.U256) (data : ByteArray),
          c.add call read = some (store, data) → store = PqRegistrationsFv.insert (c.words call) read) →
        (∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (i : ℕ),
            c.record read (BitVec.ofNat 256 i) = recordOf (PqRegistrationsFv.requestAt c.width read i)) →
          ∀ (events : List PqRegistrationsFv.Event),
            4 + events.length * c.width ≤ 2 ^ 256 →
              (c.run events).taken.flatten ++ PqRegistrationsFv.queueOf c.width (c.run events).storage =
                  (c.run events).accepted ∧
                List.map List.length (c.run events).taken =
                    List.map
                      (fun block =>
                        if block.1.size = 0 then min block.2 PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK else 0)
                      (c.run events).blocks ∧
                  (c.run events).outputs =
                    List.map (fun requests => PqRegistrationsFv.concatBytes (List.map recordOf requests))
                      (c.run events).taken
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Contract.fifo

/--
info: @PqRegistrationsFv.Contract.bounded : ∀ {c : PqRegistrationsFv.Contract} {recordOf : List EthLib.Base.U256 → ByteArray},
  0 < c.width →
    (∀ (call : PqRegistrationsFv.Call), (c.words call).length = c.width) →
      (∀ (call : PqRegistrationsFv.Call) (read store : EthLib.Base.U256 → EthLib.Base.U256) (data : ByteArray),
          c.add call read = some (store, data) → store = PqRegistrationsFv.insert (c.words call) read) →
        (∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (i : ℕ),
            c.record read (BitVec.ofNat 256 i) = recordOf (PqRegistrationsFv.requestAt c.width read i)) →
          ∀ (events : List PqRegistrationsFv.Event),
            4 + events.length * c.width ≤ 2 ^ 256 → PqRegistrationsFv.QueueBounded (c.run events).storage
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Contract.bounded

/--
info: @PqRegistrationsFv.Contract.outputs_chunks : ∀ {recordOf : List EthLib.Base.U256 → ByteArray} {size : ℕ},
  0 < size →
    (∀ (words : List EthLib.Base.U256), (recordOf words).size = size) →
      ∀ {h : PqRegistrationsFv.History},
        h.outputs = List.map (fun requests => PqRegistrationsFv.concatBytes (List.map recordOf requests)) h.taken →
          List.flatMap (PqRegistrationsFv.chunks size) h.outputs = List.map recordOf h.taken.flatten
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Contract.outputs_chunks

/--
info: @PqRegistrationsFv.Contract.fifo_logs : ∀ {c : PqRegistrationsFv.Contract}
  {recordOf : List EthLib.Base.U256 → ByteArray} {toRecord : ByteArray → ByteArray} {size : ℕ},
  0 < c.width →
    (∀ (call : PqRegistrationsFv.Call), (c.words call).length = c.width) →
      (∀ (call : PqRegistrationsFv.Call) (read store : EthLib.Base.U256 → EthLib.Base.U256) (data : ByteArray),
          c.add call read = some (store, data) → store = PqRegistrationsFv.insert (c.words call) read) →
        (∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (i : ℕ),
            c.record read (BitVec.ofNat 256 i) = recordOf (PqRegistrationsFv.requestAt c.width read i)) →
          (∀ (call : PqRegistrationsFv.Call) (read store : EthLib.Base.U256 → EthLib.Base.U256) (data : ByteArray),
              c.add call read = some (store, data) → recordOf (c.words call) = toRecord data) →
            0 < size →
              (∀ (words : List EthLib.Base.U256), (recordOf words).size = size) →
                ∀ (events : List PqRegistrationsFv.Event),
                  4 + events.length * c.width ≤ 2 ^ 256 →
                    List.flatMap (PqRegistrationsFv.chunks size) (c.run events).outputs ++
                        List.map recordOf (PqRegistrationsFv.queueOf c.width (c.run events).storage) =
                      List.map toRecord (c.run events).logs
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Contract.fifo_logs

/--
info: PqRegistrationsFv.validatorRecord_ofNat : ∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (i : ℕ),
  PqRegistrationsFv.validatorRecord read (BitVec.ofNat 256 i) =
    PqRegistrationsFv.validatorRecordOf (PqRegistrationsFv.requestAt 5 read i)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.validatorRecord_ofNat

/--
info: PqRegistrationsFv.size_validatorRecord : ∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (index : EthLib.Base.U256),
  (PqRegistrationsFv.validatorRecord read index).size = 150
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.size_validatorRecord

/--
info: @PqRegistrationsFv.queueOf_addValidator : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addValidator verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.QueueBounded read →
      4 + (BitVec.toNat (read 3) + 1) * 5 ≤ 2 ^ 256 →
        PqRegistrationsFv.queueOf 5 store =
            PqRegistrationsFv.queueOf 5 read ++ [PqRegistrationsFv.validatorRequestWords caller input] ∧
          store 2 = read 2
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueOf_addValidator

/--
info: @PqRegistrationsFv.drain_validator : ∀ {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.QueueBounded read →
    PqRegistrationsFv.QueueFits 5 read →
      PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK PqRegistrationsFv.validatorRecord
            ByteArray.empty read =
          PqRegistrationsFv.concatBytes
            (List.map PqRegistrationsFv.validatorRecordOf
              (List.take PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK (PqRegistrationsFv.queueOf 5 read))) ∧
        PqRegistrationsFv.queueOf 5
            (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK ByteArray.empty read) =
          List.drop PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK (PqRegistrationsFv.queueOf 5 read)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.drain_validator

/--
info: @PqRegistrationsFv.addValidator_inhibited : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input : ByteArray} {read : EthLib.Base.U256 → EthLib.Base.U256},
  read 0 = PqRegistrationsFv.INHIBITOR → PqRegistrationsFv.addValidator verdict chainId caller value input read = none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.addValidator_inhibited

/--
info: PqRegistrationsFv.fifo_validator : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 5 ≤ 2 ^ 256 →
    (PqRegistrationsFv.validatorContract.run events).taken.flatten ++
          PqRegistrationsFv.queueOf 5 (PqRegistrationsFv.validatorContract.run events).storage =
        (PqRegistrationsFv.validatorContract.run events).accepted ∧
      List.map List.length (PqRegistrationsFv.validatorContract.run events).taken =
          List.map (fun block => if block.1.size = 0 then min block.2 PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK else 0)
            (PqRegistrationsFv.validatorContract.run events).blocks ∧
        (PqRegistrationsFv.validatorContract.run events).outputs =
          List.map
            (fun requests => PqRegistrationsFv.concatBytes (List.map PqRegistrationsFv.validatorRecordOf requests))
            (PqRegistrationsFv.validatorContract.run events).taken
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.fifo_validator

/--
info: PqRegistrationsFv.queueBounded_validator : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 5 ≤ 2 ^ 256 →
    PqRegistrationsFv.QueueBounded (PqRegistrationsFv.validatorContract.run events).storage
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueBounded_validator

/--
info: PqRegistrationsFv.builderRecord_ofNat : ∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (i : ℕ),
  PqRegistrationsFv.builderRecord read (BitVec.ofNat 256 i) =
    PqRegistrationsFv.builderRecordOf (PqRegistrationsFv.requestAt 4 read i)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.builderRecord_ofNat

/--
info: PqRegistrationsFv.size_builderRecord : ∀ (read : EthLib.Base.U256 → EthLib.Base.U256) (index : EthLib.Base.U256),
  (PqRegistrationsFv.builderRecord read index).size = 108
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.size_builderRecord

/--
info: @PqRegistrationsFv.queueOf_addBuilder : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addBuilder verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.QueueBounded read →
      4 + (BitVec.toNat (read 3) + 1) * 4 ≤ 2 ^ 256 →
        PqRegistrationsFv.queueOf 4 store =
            PqRegistrationsFv.queueOf 4 read ++ [PqRegistrationsFv.builderRequestWords caller input] ∧
          store 2 = read 2
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueOf_addBuilder

/--
info: @PqRegistrationsFv.drain_builder : ∀ {read : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.QueueBounded read →
    PqRegistrationsFv.QueueFits 4 read →
      PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK PqRegistrationsFv.builderRecord
            ByteArray.empty read =
          PqRegistrationsFv.concatBytes
            (List.map PqRegistrationsFv.builderRecordOf
              (List.take PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK (PqRegistrationsFv.queueOf 4 read))) ∧
        PqRegistrationsFv.queueOf 4
            (PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK ByteArray.empty read) =
          List.drop PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK (PqRegistrationsFv.queueOf 4 read)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.drain_builder

/--
info: @PqRegistrationsFv.addBuilder_inhibited : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input : ByteArray} {read : EthLib.Base.U256 → EthLib.Base.U256},
  read 0 = PqRegistrationsFv.INHIBITOR → PqRegistrationsFv.addBuilder verdict chainId caller value input read = none
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.addBuilder_inhibited

/--
info: PqRegistrationsFv.fifo_builder : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 4 ≤ 2 ^ 256 →
    (PqRegistrationsFv.builderContract.run events).taken.flatten ++
          PqRegistrationsFv.queueOf 4 (PqRegistrationsFv.builderContract.run events).storage =
        (PqRegistrationsFv.builderContract.run events).accepted ∧
      List.map List.length (PqRegistrationsFv.builderContract.run events).taken =
          List.map (fun block => if block.1.size = 0 then min block.2 PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK else 0)
            (PqRegistrationsFv.builderContract.run events).blocks ∧
        (PqRegistrationsFv.builderContract.run events).outputs =
          List.map (fun requests => PqRegistrationsFv.concatBytes (List.map PqRegistrationsFv.builderRecordOf requests))
            (PqRegistrationsFv.builderContract.run events).taken
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.fifo_builder

/--
info: PqRegistrationsFv.queueBounded_builder : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 4 ≤ 2 ^ 256 →
    PqRegistrationsFv.QueueBounded (PqRegistrationsFv.builderContract.run events).storage
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.queueBounded_builder

/--
info: PqRegistrationsFv.builderRecordOf_requestWords : ∀ (caller : EthLib.Base.Address) {input : ByteArray},
  88 ≤ input.size →
    PqRegistrationsFv.builderRecordOf (PqRegistrationsFv.builderRequestWords caller input) =
      PqRegistrationsFv.builderLog caller (input.extract 0 48) (input.extract 48 88)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.builderRecordOf_requestWords

/--
info: PqRegistrationsFv.validatorRecordOf_words : ∀ (caller : EthLib.Base.Address) {input sweep : ByteArray},
  128 ≤ input.size →
    sweep.size = 2 →
      PqRegistrationsFv.validatorRecordOf
          (PqRegistrationsFv.validatorWords caller (input.extract 0 48) (input.extract 48 128) sweep) =
        PqRegistrationsFv.addressBytes caller ++ input.extract 0 48 ++ input.extract 48 128 ++
          { data := sweep.data.reverse }
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.validatorRecordOf_words

/--
info: PqRegistrationsFv.validatorRecordOf_log : ∀ (caller : EthLib.Base.Address) {input sweep : ByteArray},
  128 ≤ input.size →
    sweep.size = 2 →
      PqRegistrationsFv.validatorRecordOf
          (PqRegistrationsFv.validatorWords caller (input.extract 0 48) (input.extract 48 128) sweep) =
        (PqRegistrationsFv.validatorLog caller (input.extract 0 48) (input.extract 48 128) sweep).extract 0 148 ++
          {
            data :=
              ((PqRegistrationsFv.validatorLog caller (input.extract 0 48) (input.extract 48 128) sweep).extract 148
                    150).data.reverse }
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.validatorRecordOf_log

/--
info: @PqRegistrationsFv.validatorRecordOf_added : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addValidator verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.validatorRecordOf (PqRegistrationsFv.validatorRequestWords caller input) =
      PqRegistrationsFv.validatorRecordOfLog data
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.validatorRecordOf_added

/--
info: @PqRegistrationsFv.builderRecordOf_added : ∀ {verdict : ByteArray → Bool} {chainId value : EthLib.Base.U256}
  {caller : EthLib.Base.Address} {input data : ByteArray} {read store : EthLib.Base.U256 → EthLib.Base.U256},
  PqRegistrationsFv.addBuilder verdict chainId caller value input read = some (store, data) →
    PqRegistrationsFv.builderRecordOf (PqRegistrationsFv.builderRequestWords caller input) = data
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.builderRecordOf_added

/--
info: PqRegistrationsFv.fifo_validator_logs : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 5 ≤ 2 ^ 256 →
    List.flatMap (PqRegistrationsFv.chunks 150) (PqRegistrationsFv.validatorContract.run events).outputs ++
        List.map PqRegistrationsFv.validatorRecordOf
          (PqRegistrationsFv.queueOf 5 (PqRegistrationsFv.validatorContract.run events).storage) =
      List.map PqRegistrationsFv.validatorRecordOfLog (PqRegistrationsFv.validatorContract.run events).logs
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.fifo_validator_logs

/--
info: PqRegistrationsFv.fifo_builder_logs : ∀ (events : List PqRegistrationsFv.Event),
  4 + events.length * 4 ≤ 2 ^ 256 →
    List.flatMap (PqRegistrationsFv.chunks 108) (PqRegistrationsFv.builderContract.run events).outputs ++
        List.map PqRegistrationsFv.builderRecordOf
          (PqRegistrationsFv.queueOf 4 (PqRegistrationsFv.builderContract.run events).storage) =
      (PqRegistrationsFv.builderContract.run events).logs
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.fifo_builder_logs

/-! ## The definitions behind the queue theorems -/

/--
info: @[expose] def PqRegistrationsFv.requestSlot : ℕ → ℕ → ℕ → EthLib.Base.U256 :=
fun width i j => 4 + BitVec.ofNat 256 i * BitVec.ofNat 256 width + BitVec.ofNat 256 j
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.requestSlot

/--
info: @[expose] def PqRegistrationsFv.requestAt : ℕ → (EthLib.Base.U256 → EthLib.Base.U256) → ℕ → List EthLib.Base.U256 :=
fun width read i => List.map (fun j => read (PqRegistrationsFv.requestSlot width i j)) (List.range width)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.requestAt

/--
info: @[expose] def PqRegistrationsFv.queueOf : ℕ → (EthLib.Base.U256 → EthLib.Base.U256) → List (List EthLib.Base.U256) :=
fun width read =>
  List.map (fun k => PqRegistrationsFv.requestAt width read (BitVec.toNat (read 2) + k))
    (List.range (BitVec.toNat (read 3) - BitVec.toNat (read 2)))
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.queueOf

/--
info: @[expose] def PqRegistrationsFv.QueueFits : ℕ → (EthLib.Base.U256 → EthLib.Base.U256) → Prop :=
fun width read => 4 + BitVec.toNat (read 3) * width ≤ 2 ^ 256
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.QueueFits

/--
info: @[expose] def PqRegistrationsFv.concatBytes : List ByteArray → ByteArray :=
fun parts => List.foldl (fun x1 x2 => x1 ++ x2) ByteArray.empty parts
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.concatBytes

/--
info: @[expose] def PqRegistrationsFv.takenRequests : ℕ →
  ℕ → ByteArray → (EthLib.Base.U256 → EthLib.Base.U256) → List (List EthLib.Base.U256) :=
fun width max input read =>
  if input.size = 0 then
    List.map (fun k => PqRegistrationsFv.requestAt width read (BitVec.toNat (read 2) + k))
      (List.range (EthLib.Execution.Blocks.RequestQueue.numDequeued max read))
  else []
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.takenRequests

/--
info: @[irreducible, expose] def PqRegistrationsFv.chunks : ℕ → ByteArray → List ByteArray :=
fun size =>
  WellFounded.Nat.fix (fun x => x.size) fun bytes a =>
    if h : 0 < size ∧ 0 < bytes.size then bytes.extract 0 size :: a (bytes.extract size bytes.size) ⋯ else []
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.chunks

/--
info: structure PqRegistrationsFv.Call : Type
number of parameters: 0
fields:
  PqRegistrationsFv.Call.verdict : ByteArray → Bool
  PqRegistrationsFv.Call.chainId : EthLib.Base.U256
  PqRegistrationsFv.Call.caller : EthLib.Base.Address
  PqRegistrationsFv.Call.value : EthLib.Base.U256
  PqRegistrationsFv.Call.input : ByteArray
constructor:
  PqRegistrationsFv.Call.mk (verdict : ByteArray → Bool) (chainId : EthLib.Base.U256) (caller : EthLib.Base.Address)
    (value : EthLib.Base.U256) (input : ByteArray) : PqRegistrationsFv.Call
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Call

/--
info: inductive PqRegistrationsFv.Event : Type
number of parameters: 0
constructors:
PqRegistrationsFv.Event.add : PqRegistrationsFv.Call → PqRegistrationsFv.Event
PqRegistrationsFv.Event.block : ByteArray → PqRegistrationsFv.Event
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Event

/--
info: structure PqRegistrationsFv.History : Type
number of parameters: 0
fields:
  PqRegistrationsFv.History.storage : EthLib.Base.U256 → EthLib.Base.U256
  PqRegistrationsFv.History.outputs : List ByteArray
  PqRegistrationsFv.History.taken : List (List (List EthLib.Base.U256))
  PqRegistrationsFv.History.blocks : List (ByteArray × ℕ)
  PqRegistrationsFv.History.accepted : List (List EthLib.Base.U256)
  PqRegistrationsFv.History.logs : List ByteArray
constructor:
  PqRegistrationsFv.History.mk (storage : EthLib.Base.U256 → EthLib.Base.U256) (outputs : List ByteArray)
    (taken : List (List (List EthLib.Base.U256))) (blocks : List (ByteArray × ℕ))
    (accepted : List (List EthLib.Base.U256)) (logs : List ByteArray) : PqRegistrationsFv.History
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.History

/--
info: structure PqRegistrationsFv.Contract : Type
number of parameters: 0
fields:
  PqRegistrationsFv.Contract.width : ℕ
  PqRegistrationsFv.Contract.add : PqRegistrationsFv.Call →
      (EthLib.Base.U256 → EthLib.Base.U256) → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray)
  PqRegistrationsFv.Contract.words : PqRegistrationsFv.Call → List EthLib.Base.U256
  PqRegistrationsFv.Contract.record : (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray
constructor:
  PqRegistrationsFv.Contract.mk (width : ℕ)
    (add :
      PqRegistrationsFv.Call →
        (EthLib.Base.U256 → EthLib.Base.U256) → Option ((EthLib.Base.U256 → EthLib.Base.U256) × ByteArray))
    (words : PqRegistrationsFv.Call → List EthLib.Base.U256)
    (record : (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → ByteArray) : PqRegistrationsFv.Contract
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Contract

/--
info: @[expose] def PqRegistrationsFv.Contract.step : PqRegistrationsFv.Contract →
  PqRegistrationsFv.History → PqRegistrationsFv.Event → PqRegistrationsFv.History :=
fun c h x =>
  match x with
  | PqRegistrationsFv.Event.add call =>
    match c.add call h.storage with
    | some (store, data) =>
      { storage := store, outputs := h.outputs, taken := h.taken, blocks := h.blocks,
        accepted := h.accepted ++ [c.words call], logs := h.logs ++ [data] }
    | none => h
  | PqRegistrationsFv.Event.block input =>
    { storage := PqRegistrationsFv.afterSystemCall PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK input h.storage,
      outputs :=
        h.outputs ++
          [PqRegistrationsFv.systemCallOutput PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK c.record input h.storage],
      taken :=
        h.taken ++ [PqRegistrationsFv.takenRequests c.width PqRegistrationsFv.MAX_REQUESTS_PER_BLOCK input h.storage],
      blocks := h.blocks ++ [(input, BitVec.toNat (h.storage 3) - BitVec.toNat (h.storage 2))], accepted := h.accepted,
      logs := h.logs }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Contract.step

/--
info: @[expose] def PqRegistrationsFv.Contract.run : PqRegistrationsFv.Contract →
  List PqRegistrationsFv.Event → PqRegistrationsFv.History :=
fun c events =>
  List.foldl c.step { storage := fun x => 0, outputs := [], taken := [], blocks := [], accepted := [], logs := [] }
    events
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.Contract.run

/--
info: @[expose] def PqRegistrationsFv.validatorRecordOf : List EthLib.Base.U256 → ByteArray :=
fun words => PqRegistrationsFv.validatorRecord (fun slot => words.getD (BitVec.toNat slot - 4) 0) 0
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorRecordOf

/--
info: @[expose] def PqRegistrationsFv.validatorContract : PqRegistrationsFv.Contract :=
{ width := 5,
  add := fun call => PqRegistrationsFv.addValidator call.verdict call.chainId call.caller call.value call.input,
  words := fun call => PqRegistrationsFv.validatorRequestWords call.caller call.input,
  record := PqRegistrationsFv.validatorRecord }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorContract

/--
info: @[expose] def PqRegistrationsFv.builderRecordOf : List EthLib.Base.U256 → ByteArray :=
fun words => PqRegistrationsFv.builderRecord (fun slot => words.getD (BitVec.toNat slot - 4) 0) 0
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderRecordOf

/--
info: @[expose] def PqRegistrationsFv.builderRequestWords : EthLib.Base.Address → ByteArray → List EthLib.Base.U256 :=
fun caller input => PqRegistrationsFv.builderWords caller (input.extract 0 48) (input.extract 48 88)
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderRequestWords

/--
info: @[expose] def PqRegistrationsFv.builderContract : PqRegistrationsFv.Contract :=
{ width := 4,
  add := fun call => PqRegistrationsFv.addBuilder call.verdict call.chainId call.caller call.value call.input,
  words := fun call => PqRegistrationsFv.builderRequestWords call.caller call.input,
  record := PqRegistrationsFv.builderRecord }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.builderContract

/--
info: @[expose] def PqRegistrationsFv.validatorRecordOfLog : ByteArray → ByteArray :=
fun data => data.extract 0 148 ++ { data := (data.extract 148 150).data.reverse }
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.validatorRecordOfLog

/-! ## Liveness with execution gas and reservoir apart -/

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator_split : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_VALIDATOR ≤ meter.gasLeft →
                        PqRegistrationsFv.EXEC_GAS_VALIDATOR + 6 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            meter.gasLeft + (meter.reservoir - meter.spill) →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator_split

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.add_live_validator_split_start : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_VALIDATOR ≤ message.gas →
                        PqRegistrationsFv.EXEC_GAS_VALIDATOR + 6 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            message.gas + message.reservoir →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.add_live_validator_split_start

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator_split : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_VALIDATOR ≤ meter.gasLeft →
                        PqRegistrationsFv.EXEC_GAS_VALIDATOR + 6 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            meter.gasLeft + (meter.reservoir - meter.spill) →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator_split

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Validator.ok_iff_accepts_validator_split_start : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Validator.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_VALIDATOR ≤ message.gas →
                        PqRegistrationsFv.EXEC_GAS_VALIDATOR + 6 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            message.gas + message.reservoir →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addV PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Validator.ok_iff_accepts_validator_split_start

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder_split : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_BUILDER ≤ meter.gasLeft →
                        PqRegistrationsFv.EXEC_GAS_BUILDER + 5 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            meter.gasLeft + (meter.reservoir - meter.spill) →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder_split

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.add_live_builder_split_start : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_BUILDER ≤ message.gas →
                        PqRegistrationsFv.EXEC_GAS_BUILDER + 5 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            message.gas + message.reservoir →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  PqRegistrationsFv.AddLive
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state) message state
                                    substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.add_live_builder_split_start

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder_split : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_BUILDER ≤ meter.gasLeft →
                        PqRegistrationsFv.EXEC_GAS_BUILDER + 5 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            meter.gasLeft + (meter.reservoir - meter.spill) →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder_split

set_option pp.funBinderTypes true in
/--
info: @PqRegistrationsFv.Builder.ok_iff_accepts_builder_split_start : ∀ {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = PqRegistrationsFv.Builder.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.caller ≠ EthLib.Execution.Evm.SYSTEM_ADDRESS →
          message.isStatic = false →
            (state.getAccountOptional message.currentTarget).isSome = true →
              state.getCode (state.getAccount PqRegistrationsFv.LEANXMSS_VERIFIER_ADDRESS).codeHash =
                  Except.ok PqRegistrationsFv.Verifier.CODE →
                PqRegistrationsFv.NoPrecompileAtVerifier message →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    message.calldata.size < 2 ^ 256 →
                      PqRegistrationsFv.EXEC_GAS_BUILDER ≤ message.gas →
                        PqRegistrationsFv.EXEC_GAS_BUILDER + 5 * EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
                            message.gas + message.reservoir →
                          message.gas < 2 ^ 256 →
                            PqRegistrationsFv.ValueMoves message state →
                              ∃ (ended :
                                { evm : EthLib.Execution.Evm.Evm fork EthLib.Execution.Evm.StateGasMeter //
                                  EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                                EthLib.Execution.Evm.processMessage fork message state substate
                                      (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                                    Except.ok ended ∧
                                  ((↑ended).error = none ↔
                                    (PqRegistrationsFv.addB PqRegistrationsFv.xmssVerdict message state).isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @PqRegistrationsFv.Builder.ok_iff_accepts_builder_split_start

/--
info: @[expose] def PqRegistrationsFv.EXEC_GAS_VALIDATOR : ℕ :=
110000
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.EXEC_GAS_VALIDATOR

/--
info: @[expose] def PqRegistrationsFv.EXEC_GAS_BUILDER : ℕ :=
100000
-/
#guard_msgs (whitespace := lax) in
#print PqRegistrationsFv.EXEC_GAS_BUILDER
