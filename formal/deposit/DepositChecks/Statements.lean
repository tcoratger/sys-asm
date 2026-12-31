module

public import DepositFv

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of the statements is not the one written here.
-/

/-! ## The theorems -/

/--
info: @DepositFv.call_safe_meter : ∀ {fork : EthLib.Base.Fork} {M : Type} [inst : EthLib.Execution.Evm.GasMeter M]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter M] {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray} {meter : M} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          DepositFv.Installed message state verifierCode →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              DepositFv.Safe message state substate verifierCode ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.call_safe_meter

/--
info: @DepositFv.call_safe : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          DepositFv.Installed message state verifierCode →
            EthLib.Execution.Evm.withForkMeter fork
              fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
              ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                  DepositFv.Safe message state substate verifierCode ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.call_safe

/--
info: @DepositFv.call_live : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state entry : EthLib.Execution.State.TransactionState} {substate entrySubstate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray} {request : DepositFv.Request} {limit : ℕ} {held : message.gas ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        DepositFv.Installed message state verifierCode →
          DepositFv.decode message.calldata = some request →
            EthLib.Execution.Evm.Entered fork message state substate entry entrySubstate →
              (entry.getAccountOptional message.currentTarget).isSome = true →
                DepositFv.Request.Accepted
                    (DepositFv.contextOf message (DepositFv.VerifierAnswers ℕ fork verifierCode limit))
                    (DepositFv.storagesOf entry message.currentTarget) request →
                  (request.writes = true → message.isStatic = false) →
                    message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                      DepositFv.callGas fork limit ≤ message.gas →
                        message.gas < 2 ^ 256 →
                          ∃ ended,
                            EthLib.Execution.Evm.processMessage fork message state substate message.gas held =
                                Except.ok ended ∧
                              (↑ended).error = none
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.call_live

/--
info: @DepositFv.call_live_meter : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state entry : EthLib.Execution.State.TransactionState} {substate entrySubstate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray} {request : DepositFv.Request} {limit : ℕ} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        DepositFv.Installed message state verifierCode →
          DepositFv.decode message.calldata = some request →
            EthLib.Execution.Evm.Entered fork message state substate entry entrySubstate →
              (entry.getAccountOptional message.currentTarget).isSome = true →
                DepositFv.Request.Accepted
                    (DepositFv.contextOf message
                      (DepositFv.VerifierAnswers EthLib.Execution.Evm.StateGasMeter fork verifierCode limit))
                    (DepositFv.storagesOf entry message.currentTarget) request →
                  (request.writes = true → message.isStatic = false) →
                    message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                      DepositFv.callGas fork limit ≤ meter.gasLeft →
                        message.gas < 2 ^ 256 →
                          ∃ ended,
                            EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                Except.ok ended ∧
                              (↑ended).error = none
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.call_live_meter

/--
info: @DepositFv.succeeds_iff_accepted : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state entry : EthLib.Execution.State.TransactionState} {substate entrySubstate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray} {request : DepositFv.Request} {limit : ℕ} {held : message.gas ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        DepositFv.Installed message state verifierCode →
          DepositFv.decode message.calldata = some request →
            EthLib.Execution.Evm.Entered fork message state substate entry entrySubstate →
              (entry.getAccountOptional message.currentTarget).isSome = true →
                (∀ (role : DepositFv.Role) (config proof : ByteArray),
                    DepositFv.VerifierAccepts ℕ message entry verifierCode
                        (DepositFv.verifierInput role (DepositFv.chainIdWord message) config proof) →
                      DepositFv.VerifierAnswers ℕ fork verifierCode limit
                        (DepositFv.verifierInput role (DepositFv.chainIdWord message) config proof)) →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    DepositFv.callGas fork limit ≤ message.gas →
                      message.gas < 2 ^ 256 →
                        ((∃ ended,
                            EthLib.Execution.Evm.processMessage fork message state substate message.gas held =
                                Except.ok ended ∧
                              (↑ended).error = none) ↔
                          DepositFv.Request.Accepted
                              (DepositFv.contextOf message (DepositFv.VerifierAccepts ℕ message entry verifierCode))
                              (DepositFv.storagesOf entry message.currentTarget) request ∧
                            (request.writes = true → message.isStatic = false))
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.succeeds_iff_accepted

/--
info: @DepositFv.succeeds_iff_accepted_meter : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state entry : EthLib.Execution.State.TransactionState} {substate entrySubstate : EthLib.Execution.Evm.Substate}
  {verifierCode : ByteArray} {request : DepositFv.Request} {limit : ℕ} {meter : EthLib.Execution.Evm.StateGasMeter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        DepositFv.Installed message state verifierCode →
          DepositFv.decode message.calldata = some request →
            EthLib.Execution.Evm.Entered fork message state substate entry entrySubstate →
              (entry.getAccountOptional message.currentTarget).isSome = true →
                (∀ (role : DepositFv.Role) (config proof : ByteArray),
                    DepositFv.VerifierAccepts EthLib.Execution.Evm.StateGasMeter message entry verifierCode
                        (DepositFv.verifierInput role (DepositFv.chainIdWord message) config proof) →
                      DepositFv.VerifierAnswers EthLib.Execution.Evm.StateGasMeter fork verifierCode limit
                        (DepositFv.verifierInput role (DepositFv.chainIdWord message) config proof)) →
                  message.depth + 1 ≤ EthLib.Execution.Evm.STACK_DEPTH_LIMIT →
                    DepositFv.callGas fork limit ≤ meter.gasLeft →
                      message.gas < 2 ^ 256 →
                        ((∃ ended,
                            EthLib.Execution.Evm.processMessage fork message state substate meter held =
                                Except.ok ended ∧
                              (↑ended).error = none) ↔
                          DepositFv.Request.Accepted
                              (DepositFv.contextOf message
                                (DepositFv.VerifierAccepts EthLib.Execution.Evm.StateGasMeter message entry
                                  verifierCode))
                              (DepositFv.storagesOf entry message.currentTarget) request ∧
                            (request.writes = true → message.isStatic = false))
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.succeeds_iff_accepted_meter

/--
info: @DepositFv.systemCall_deposit : ∀ {fork : EthLib.Base.Fork} {env : EthLib.Execution.Evm.BlockEnvironment fork}
  {block : EthLib.Execution.State.BlockState} {target : EthLib.Base.Address} {data : ByteArray}
  {request : DepositFv.Request},
  EthLib.Base.Fork.shapella ≤ fork →
    (EthLib.Execution.State.TransactionState.ofBlock block).getAccountCode target = Except.ok DepositFv.CODE →
      EthLib.Execution.Evm.Precompiles.addedAt (BitVec.toNat target.toU256) = none →
        DepositFv.decode data = some request →
          (request = DepositFv.Request.resetCounts ∨ ∃ inhibited, request = DepositFv.Request.setInhibited inhibited) →
            ∃ out,
              EthLib.Execution.Blocks.systemCall env block target data = Except.ok out ∧
                out.error = none ∧
                  out.returnData = ByteArray.empty ∧
                    EthLib.Execution.Blocks.SystemContract.WritesStorage target
                      (DepositFv.Request.after 0
                          (DepositFv.storagesOf (EthLib.Execution.State.TransactionState.ofBlock block) target)
                          request).own
                      (EthLib.Execution.State.TransactionState.ofBlock block) out.postState
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.systemCall_deposit

/--
info: @DepositFv.Safe.balanceOf : ∀ {request : DepositFv.Request} {fork : EthLib.Base.Fork} {M : Type}
  [inst : EthLib.Execution.Evm.GasMeter M] [inst_1 : EthLib.Execution.Evm.LawfulGasMeter M]
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {verifierCode : ByteArray} {ended : EthLib.Execution.Evm.Evm fork M},
  EthLib.Base.Fork.paris ≤ fork →
    DepositFv.Safe message state substate verifierCode ended →
      ended.error = none →
        DepositFv.decode message.calldata = some request →
          message.shouldTransferValue = true →
            message.caller ≠ message.currentTarget →
              ended.state.balanceOf message.currentTarget =
                state.balanceOf message.currentTarget + request.payment.getD 0 * DepositFv.WEI_PER_GWEI
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Safe.balanceOf

/--
info: @DepositFv.Request.Accepted.value_eq : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request},
  DepositFv.Request.Accepted context storages request →
    BitVec.toNat context.value = request.payment.getD 0 * DepositFv.WEI_PER_GWEI ∧
      ∀ gwei ∈ request.payment, DepositFv.MIN_AMOUNT_GWEI ≤ gwei
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.value_eq

/--
info: @DepositFv.Request.Accepted.open_of_user : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request},
  DepositFv.Request.Accepted context storages request →
    (request.countedRole ≠ none ∨ ∃ config proof, request = DepositFv.Request.preregister config proof) → storages.Open
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.open_of_user

/--
info: @DepositFv.Request.Accepted.caller_of_inhibited : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request},
  DepositFv.Request.Accepted context storages request →
    (DepositFv.Request.after context.chainId storages request).own DepositFv.INHIBITED_SLOT ≠
        storages.own DepositFv.INHIBITED_SLOT →
      context.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.caller_of_inhibited

/--
info: @DepositFv.Request.Accepted.count_after : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request} {role : DepositFv.Role},
  DepositFv.Request.Accepted context storages request →
    request.countedRole = some role →
      BitVec.toNat ((DepositFv.Request.after context.chainId storages request).own role.countSlot) =
          BitVec.toNat (storages.own role.countSlot) + 1 ∧
        BitVec.toNat ((DepositFv.Request.after context.chainId storages request).own role.countSlot) ≤
          DepositFv.CAPACITY
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.count_after

/--
info: @DepositFv.Request.count_eq : ∀ {storages : DepositFv.Storages} {request : DepositFv.Request} {role : DepositFv.Role}
  (chainId : EthLib.Base.U256),
  request ≠ DepositFv.Request.resetCounts →
    request.countedRole ≠ some role →
      (DepositFv.Request.after chainId storages request).own role.countSlot = storages.own role.countSlot
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.count_eq

/--
info: @DepositFv.Request.Accepted.count_le : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request} {role : DepositFv.Role},
  DepositFv.Request.Accepted context storages request →
    BitVec.toNat (storages.own role.countSlot) ≤ DepositFv.CAPACITY →
      BitVec.toNat ((DepositFv.Request.after context.chainId storages request).own role.countSlot) ≤ DepositFv.CAPACITY
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.count_le

/--
info: @DepositFv.Request.Accepted.word_moves : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request},
  DepositFv.Request.Accepted context storages request →
    ∀ (slot : EthLib.Base.U256),
      (DepositFv.Request.after context.chainId storages request).registry slot ≠ storages.registry slot →
        (storages.registry slot = 0 ∧
            (DepositFv.Request.after context.chainId storages request).registry slot = DepositFv.OCCUPIED ∧
              ∃ role config amount proof,
                request = DepositFv.Request.deposit role config amount proof ∧
                  slot = DepositFv.keySlot role (DepositFv.keyOf config)) ∨
          (storages.registry slot = 0 ∧
              ∃ config proof,
                request = DepositFv.Request.preregister config proof ∧
                  slot = DepositFv.keySlot DepositFv.Role.validator (DepositFv.keyOf config) ∧
                    (DepositFv.Request.after context.chainId storages request).registry slot =
                        DepositFv.configDigest DepositFv.Role.validator context.chainId config ∧
                      BitVec.toNat DepositFv.OCCUPIED <
                        BitVec.toNat (DepositFv.configDigest DepositFv.Role.validator context.chainId config)) ∨
            ∃ config amount,
              request = DepositFv.Request.finalize config amount ∧
                slot = DepositFv.keySlot DepositFv.Role.validator (DepositFv.keyOf config) ∧
                  storages.registry slot = DepositFv.configDigest DepositFv.Role.validator context.chainId config ∧
                    (DepositFv.Request.after context.chainId storages request).registry slot = DepositFv.OCCUPIED
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.word_moves

/--
info: @DepositFv.Request.Accepted.not_occupied : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request} {role : DepositFv.Role},
  DepositFv.Request.Accepted context storages request →
    ∀ {config : ByteArray},
      (∃ amount proof, request = DepositFv.Request.deposit role config amount proof) ∨
          role = DepositFv.Role.validator ∧
            ((∃ proof, request = DepositFv.Request.preregister config proof) ∨
              ∃ amount, request = DepositFv.Request.finalize config amount) →
        storages.registry (DepositFv.keySlot role (DepositFv.keyOf config)) ≠ DepositFv.OCCUPIED
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.not_occupied

/--
info: @DepositFv.Request.Accepted.not_reserved : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {request : DepositFv.Request} {role : DepositFv.Role},
  DepositFv.Request.Accepted context storages request →
    ∀ {key : ByteArray},
      BitVec.toNat DepositFv.OCCUPIED < BitVec.toNat (storages.registry (DepositFv.keySlot role key)) →
        (∀ (config amount proof : ByteArray),
            request = DepositFv.Request.deposit role config amount proof → DepositFv.keyOf config ≠ key) ∧
          (∀ (amount : ByteArray), request ≠ DepositFv.Request.topUp role key amount) ∧
            (role = DepositFv.Role.validator →
              ∀ (config proof : ByteArray),
                request = DepositFv.Request.preregister config proof → DepositFv.keyOf config ≠ key)
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.not_reserved

/--
info: @DepositFv.Request.Accepted.config_of_reserved : ∀ {context : DepositFv.CallContext} {storages : DepositFv.Storages}
  {config reserved amount : ByteArray},
  DepositFv.Request.Accepted context storages (DepositFv.Request.finalize config amount) →
    storages.registry (DepositFv.keySlot DepositFv.Role.validator (DepositFv.keyOf config)) =
        DepositFv.configDigest DepositFv.Role.validator context.chainId reserved →
      (DepositFv.configDigest DepositFv.Role.validator context.chainId config =
            DepositFv.configDigest DepositFv.Role.validator context.chainId reserved →
          DepositFv.digestInput DepositFv.Role.validator context.chainId config =
            DepositFv.digestInput DepositFv.Role.validator context.chainId reserved) →
        config = reserved
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.Request.Accepted.config_of_reserved

/--
info: @DepositFv.occupancyKey_injective : ∀ {first second : DepositFv.Role} {key key' : ByteArray},
  (DepositFv.occupancyKey first key = DepositFv.occupancyKey second key' →
      DepositFv.occupancyInput first key = DepositFv.occupancyInput second key') →
    DepositFv.occupancyKey first key = DepositFv.occupancyKey second key' → first = second ∧ key = key'
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.occupancyKey_injective

/--
info: @DepositFv.keySlot_injective : ∀ {first second : DepositFv.Role} {key key' : ByteArray},
  (DepositFv.occupancyKey first key = DepositFv.occupancyKey second key' →
      DepositFv.occupancyInput first key = DepositFv.occupancyInput second key') →
    (DepositFv.keySlot first key = DepositFv.keySlot second key' →
        DepositFv.occupancyKey first key = DepositFv.occupancyKey second key') →
      DepositFv.keySlot first key = DepositFv.keySlot second key' → first = second ∧ key = key'
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.keySlot_injective

/--
info: @DepositFv.size_log : ∀ {request : DepositFv.Request} {input data : ByteArray},
  DepositFv.decode input = some request →
    request.log = some data →
      (data.size, EthLib.Base.byteAtOrZero data 0) ∈ [(117, 7), (69, 8), (49, 9), (49, 10), (109, 11)]
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.size_log

/--
info: @DepositFv.gweiOf_log : ∀ {request : DepositFv.Request} {input data : ByteArray} {gwei : ℕ},
  DepositFv.decode input = some request →
    request.payment = some gwei →
      request.log = some data → DepositFv.gweiOf (data.extract (data.size - 8) data.size) = gwei
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.gweiOf_log

/--
info: @DepositFv.create_safe_meter : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {M : Type}
  [inst : EthLib.Execution.Evm.GasMeter M] [inst_1 : EthLib.Execution.Evm.LawfulGasMeter M]
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.INITCODE →
      message.codeAddress = none →
        EthLib.Execution.Evm.processCreateMessage fork message state substate
              (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
            Except.ok ended →
          (↑ended).error = none → message.value = 0 ∧ DepositFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.create_safe_meter

/--
info: @DepositFv.create_safe : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = DepositFv.INITCODE →
      message.codeAddress = none →
        EthLib.Execution.Evm.withForkMeter fork
          fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
          ∀ (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
            EthLib.Execution.Evm.processCreateMessage fork message state substate
                  (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                Except.ok ended →
              (↑ended).error = none → message.value = 0 ∧ DepositFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.create_safe

/--
info: @DepositFv.create_live : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      message.code = DepositFv.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            message.isStatic = false →
              (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
                DepositFv.DEPLOY_GAS ≤ message.gas →
                  ∃ ended,
                    EthLib.Execution.Evm.processCreateMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                        Except.ok ended ∧
                      (↑ended).error = none ∧ DepositFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.create_live

/--
info: @DepositFv.create_live_stateGas : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = DepositFv.INITCODE →
      message.codeAddress = none →
        message.value = 0 →
          message.isStatic = false →
            (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
              DepositFv.DEPLOY_EXECUTION_GAS ≤ message.gas →
                DepositFv.DEPLOY_EXECUTION_GAS + DepositFv.DEPLOY_STATE_GAS ≤ message.gas + message.reservoir →
                  message.gas < 2 ^ 256 →
                    ∃ ended,
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧ DepositFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @DepositFv.create_live_stateGas

/-! ## The definitions that they use -/

/--
info: @[expose] def DepositFv.VERIFIER_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 24035823826777786695689094643343893815043589251
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.VERIFIER_ADDRESS

/--
info: @[expose] def DepositFv.REGISTRY_ADDRESS : EthLib.Base.Address :=
EthLib.Base.Address.ofNat 33685
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.REGISTRY_ADDRESS

/--
info: @[expose] def DepositFv.MIN_AMOUNT_GWEI : ℕ :=
1000000000
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.MIN_AMOUNT_GWEI

/--
info: @[expose] def DepositFv.WEI_PER_GWEI : ℕ :=
1000000000
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.WEI_PER_GWEI

/--
info: @[expose] def DepositFv.CAPACITY : ℕ :=
64
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.CAPACITY

/--
info: @[expose] def DepositFv.INHIBITED_SLOT : EthLib.Base.U256 :=
0
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.INHIBITED_SLOT

/--
info: @[expose] def DepositFv.OCCUPIED : EthLib.Base.U256 :=
1
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.OCCUPIED

/--
info: @[expose] def DepositFv.PROOF_SIZE : ℕ :=
2264
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.PROOF_SIZE

/--
info: @[expose] def DepositFv.labelHash : String → EthLib.Base.U256 :=
fun label => EthLib.Execution.Evm.keccak label.toUTF8
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.labelHash

/--
info: @[expose] def DepositFv.VERIFY_SELECTOR : ByteArray :=
(EthLib.Execution.Evm.wordBytes (DepositFv.labelHash "verify(bytes,bytes,bytes)")).extract 0 4
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.VERIFY_SELECTOR

/--
info: inductive DepositFv.Role : Type
number of parameters: 0
constructors:
DepositFv.Role.validator : DepositFv.Role
DepositFv.Role.builder : DepositFv.Role
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Role

/--
info: @[expose] def DepositFv.Role.configSize : DepositFv.Role → ℕ :=
fun x =>
  match x with
  | DepositFv.Role.validator => 108
  | DepositFv.Role.builder => 60
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Role.configSize

/--
info: @[expose] def DepositFv.Role.proofDomain : DepositFv.Role → EthLib.Base.U256 :=
fun x =>
  match x with
  | DepositFv.Role.validator => DepositFv.labelHash "PQ validator deposit v1"
  | DepositFv.Role.builder => DepositFv.labelHash "PQ builder deposit v1"
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Role.proofDomain

/--
info: @[expose] def DepositFv.Role.occupancyDomain : DepositFv.Role → EthLib.Base.U256 :=
fun x =>
  match x with
  | DepositFv.Role.validator => DepositFv.labelHash "PQ validator key occupancy v1"
  | DepositFv.Role.builder => DepositFv.labelHash "PQ builder key occupancy v1"
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Role.occupancyDomain

/--
info: @[expose] def DepositFv.Role.countSlot : DepositFv.Role → EthLib.Base.U256 :=
fun x =>
  match x with
  | DepositFv.Role.validator => 1
  | DepositFv.Role.builder => 2
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Role.countSlot

/--
info: inductive DepositFv.Request : Type
number of parameters: 0
constructors:
DepositFv.Request.deposit : DepositFv.Role → ByteArray → ByteArray → ByteArray → DepositFv.Request
DepositFv.Request.topUp : DepositFv.Role → ByteArray → ByteArray → DepositFv.Request
DepositFv.Request.preregister : ByteArray → ByteArray → DepositFv.Request
DepositFv.Request.finalize : ByteArray → ByteArray → DepositFv.Request
DepositFv.Request.setInhibited : Bool → DepositFv.Request
DepositFv.Request.capacity : DepositFv.Role → DepositFv.Request
DepositFv.Request.resetCounts : DepositFv.Request
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request

/--
info: @[expose] def DepositFv.decode : ByteArray → Option DepositFv.Request :=
fun input =>
  have tag := EthLib.Base.byteAtOrZero input 0;
  have deposit := fun role =>
    have amountAt := 1 + role.configSize;
    if input.size = amountAt + 8 + DepositFv.PROOF_SIZE then
      some
        (DepositFv.Request.deposit role (input.extract 1 amountAt) (input.extract amountAt (amountAt + 8))
          (input.extract (amountAt + 8) (amountAt + 8 + DepositFv.PROOF_SIZE)))
    else none;
  have topUp := fun role =>
    if input.size = 49 then some (DepositFv.Request.topUp role (input.extract 1 41) (input.extract 41 49)) else none;
  if input.size = 0 then some DepositFv.Request.resetCounts
  else
    if tag = 7 then deposit DepositFv.Role.validator
    else
      if tag = 8 then deposit DepositFv.Role.builder
      else
        if tag = 9 then topUp DepositFv.Role.validator
        else
          if tag = 10 then topUp DepositFv.Role.builder
          else
            if tag = 11 ∧ input.size = 109 + DepositFv.PROOF_SIZE then
              some
                (DepositFv.Request.preregister (input.extract 1 109) (input.extract 109 (109 + DepositFv.PROOF_SIZE)))
            else
              if tag = 12 ∧ input.size = 117 then
                some (DepositFv.Request.finalize (input.extract 1 109) (input.extract 109 117))
              else
                if tag = 128 ∧ input.size = 2 ∧ EthLib.Base.byteAtOrZero input 1 = 0 then
                  some (DepositFv.Request.setInhibited false)
                else
                  if tag = 128 ∧ input.size = 2 ∧ EthLib.Base.byteAtOrZero input 1 = 1 then
                    some (DepositFv.Request.setInhibited true)
                  else
                    if tag = 129 ∧ input.size = 1 then some (DepositFv.Request.capacity DepositFv.Role.validator)
                    else
                      if tag = 130 ∧ input.size = 1 then some (DepositFv.Request.capacity DepositFv.Role.builder)
                      else none
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.decode

/--
info: @[expose] def DepositFv.keyOf : ByteArray → ByteArray :=
fun config => config.extract 0 40
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.keyOf

/--
info: @[expose] def DepositFv.gweiOf : ByteArray → ℕ :=
fun amount => EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i => EthLib.Base.byteAtOrZero amount ↑i)
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.gweiOf

/--
info: @[expose] def DepositFv.Paid : ByteArray → EthLib.Base.U256 → Prop :=
fun amount value =>
  DepositFv.MIN_AMOUNT_GWEI ≤ DepositFv.gweiOf amount ∧
    BitVec.toNat value = DepositFv.gweiOf amount * DepositFv.WEI_PER_GWEI
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Paid

/--
info: @[expose] def DepositFv.occupancyKey : DepositFv.Role → ByteArray → EthLib.Base.U256 :=
fun role key => EthLib.Execution.Evm.keccak (DepositFv.occupancyInput role key)
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.occupancyKey

/--
info: @[expose] def DepositFv.keySlot : DepositFv.Role → ByteArray → EthLib.Base.U256 :=
fun role key => SystemRegistryFv.valueSlot (DepositFv.occupancyKey role key)
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.keySlot

/--
info: @[expose] def DepositFv.configDigest : DepositFv.Role → EthLib.Base.U256 → ByteArray → EthLib.Base.U256 :=
fun role chainId config => EthLib.Execution.Evm.keccak (DepositFv.digestInput role chainId config)
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.configDigest

/--
info: @[expose] def DepositFv.zeros : ℕ → ByteArray :=
fun n => { data := Array.replicate n 0 }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.zeros

/--
info: @[expose] def DepositFv.abiBytes : ByteArray → ByteArray :=
fun bytes =>
  EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 bytes.size) ++ bytes ++ DepositFv.zeros ((32 - bytes.size % 32) % 32)
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.abiBytes

/--
info: @[expose] def DepositFv.verifyCalldata : ByteArray → ByteArray → ByteArray → ByteArray :=
fun key message proof =>
  have keyAt := 3 * 32;
  have messageAt := keyAt + (DepositFv.abiBytes key).size;
  have proofAt := messageAt + (DepositFv.abiBytes message).size;
  DepositFv.VERIFY_SELECTOR ++ EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 keyAt) ++
            EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 messageAt) ++
          EthLib.Execution.Evm.wordBytes (BitVec.ofNat 256 proofAt) ++
        DepositFv.abiBytes key ++
      DepositFv.abiBytes message ++
    DepositFv.abiBytes proof
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.verifyCalldata

/--
info: @[expose] def DepositFv.verifierInput : DepositFv.Role → EthLib.Base.U256 → ByteArray → ByteArray → ByteArray :=
fun role chainId config proof =>
  DepositFv.verifyCalldata (DepositFv.keyOf config)
    (EthLib.Execution.Evm.wordBytes (DepositFv.configDigest role chainId config) ++ DepositFv.zeros 8) proof
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.verifierInput

/--
info: structure DepositFv.CallContext : Type
number of parameters: 0
fields:
  DepositFv.CallContext.verified : ByteArray → Prop
  DepositFv.CallContext.chainId : EthLib.Base.U256
  DepositFv.CallContext.value : EthLib.Base.U256
  DepositFv.CallContext.caller : EthLib.Base.Address
  DepositFv.CallContext.self : EthLib.Base.Address
constructor:
  DepositFv.CallContext.mk (verified : ByteArray → Prop) (chainId value : EthLib.Base.U256)
    (caller self : EthLib.Base.Address) : DepositFv.CallContext
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.CallContext

/--
info: structure DepositFv.Storages : Type
number of parameters: 0
fields:
  DepositFv.Storages.own : EthLib.Base.U256 → EthLib.Base.U256
  DepositFv.Storages.registry : EthLib.Base.U256 → EthLib.Base.U256
constructor:
  DepositFv.Storages.mk (own registry : EthLib.Base.U256 → EthLib.Base.U256) : DepositFv.Storages
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages

/--
info: @[expose] def DepositFv.Storages.Open : DepositFv.Storages → Prop :=
fun storages => storages.own DepositFv.INHIBITED_SLOT = 0
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages.Open

/--
info: @[expose] def DepositFv.Storages.Admits : DepositFv.Storages → DepositFv.Role → Prop :=
fun storages role => storages.Open ∧ BitVec.toNat (storages.own role.countSlot) < DepositFv.CAPACITY
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages.Admits

/--
info: @[expose] def DepositFv.Storages.Grants : DepositFv.Storages → EthLib.Base.Address → Prop :=
fun storages writer => storages.registry (SystemRegistryFv.authoritySlot writer) = 1
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages.Grants

/--
info: @[expose] def DepositFv.Request.Accepted : DepositFv.CallContext → DepositFv.Storages → DepositFv.Request → Prop :=
fun context storages x =>
  match x with
  | DepositFv.Request.deposit role config amount proof =>
    DepositFv.Paid amount context.value ∧
      storages.Admits role ∧
        context.verified (DepositFv.verifierInput role context.chainId config proof) ∧
          storages.registry (DepositFv.keySlot role (DepositFv.keyOf config)) = 0 ∧ storages.Grants context.self
  | DepositFv.Request.topUp role key amount =>
    DepositFv.Paid amount context.value ∧
      storages.Admits role ∧ storages.registry (DepositFv.keySlot role key) = DepositFv.OCCUPIED
  | DepositFv.Request.preregister config proof =>
    context.value = 0 ∧
      storages.Open ∧
        storages.registry (DepositFv.keySlot DepositFv.Role.validator (DepositFv.keyOf config)) = 0 ∧
          BitVec.toNat DepositFv.OCCUPIED <
              BitVec.toNat (DepositFv.configDigest DepositFv.Role.validator context.chainId config) ∧
            context.verified (DepositFv.verifierInput DepositFv.Role.validator context.chainId config proof) ∧
              storages.Grants context.self
  | DepositFv.Request.finalize config amount =>
    DepositFv.Paid amount context.value ∧
      storages.Admits DepositFv.Role.validator ∧
        BitVec.toNat DepositFv.OCCUPIED <
            BitVec.toNat (DepositFv.configDigest DepositFv.Role.validator context.chainId config) ∧
          storages.registry (DepositFv.keySlot DepositFv.Role.validator (DepositFv.keyOf config)) =
              DepositFv.configDigest DepositFv.Role.validator context.chainId config ∧
            storages.Grants context.self
  | DepositFv.Request.setInhibited inhibited => context.value = 0 ∧ context.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS
  | DepositFv.Request.resetCounts => context.value = 0 ∧ context.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS
  | DepositFv.Request.capacity role => context.value = 0
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.Accepted

/--
info: @[expose] def DepositFv.Request.writes : DepositFv.Request → Bool :=
fun x =>
  match x with
  | DepositFv.Request.capacity role => false
  | x => true
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.writes

/--
info: @[expose] def DepositFv.Storages.count : DepositFv.Storages → DepositFv.Role → DepositFv.Storages :=
fun storages role =>
  { own := EthLib.Execution.Blocks.RequestQueue.setSlot storages.own role.countSlot (storages.own role.countSlot + 1),
    registry := storages.registry }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages.count

/--
info: @[expose] def DepositFv.Storages.setKey : DepositFv.Storages →
  DepositFv.Role → ByteArray → EthLib.Base.U256 → DepositFv.Storages :=
fun storages role key word =>
  { own := storages.own,
    registry := EthLib.Execution.Blocks.RequestQueue.setSlot storages.registry (DepositFv.keySlot role key) word }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Storages.setKey

/--
info: @[expose] def DepositFv.Request.after : EthLib.Base.U256 →
  DepositFv.Storages → DepositFv.Request → DepositFv.Storages :=
fun chainId storages x =>
  match x with
  | DepositFv.Request.deposit role config amount proof =>
    (storages.count role).setKey role (DepositFv.keyOf config) DepositFv.OCCUPIED
  | DepositFv.Request.topUp role key amount => storages.count role
  | DepositFv.Request.preregister config proof =>
    storages.setKey DepositFv.Role.validator (DepositFv.keyOf config)
      (DepositFv.configDigest DepositFv.Role.validator chainId config)
  | DepositFv.Request.finalize config amount =>
    (storages.count DepositFv.Role.validator).setKey DepositFv.Role.validator (DepositFv.keyOf config)
      DepositFv.OCCUPIED
  | DepositFv.Request.setInhibited inhibited =>
    {
      own :=
        EthLib.Execution.Blocks.RequestQueue.setSlot storages.own DepositFv.INHIBITED_SLOT
          (if inhibited = true then 1 else 0),
      registry := storages.registry }
  | DepositFv.Request.capacity role => storages
  | DepositFv.Request.resetCounts =>
    {
      own :=
        EthLib.Execution.Blocks.RequestQueue.setSlot
          (EthLib.Execution.Blocks.RequestQueue.setSlot storages.own DepositFv.Role.validator.countSlot 0)
          DepositFv.Role.builder.countSlot 0,
      registry := storages.registry }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.after

/--
info: @[expose] def DepositFv.Request.log : DepositFv.Request → Option ByteArray :=
fun x =>
  match x with
  | DepositFv.Request.deposit DepositFv.Role.validator config amount proof =>
    some ({ data := #[7] } ++ config ++ amount)
  | DepositFv.Request.deposit DepositFv.Role.builder config amount proof => some ({ data := #[8] } ++ config ++ amount)
  | DepositFv.Request.topUp DepositFv.Role.validator key amount => some ({ data := #[9] } ++ key ++ amount)
  | DepositFv.Request.topUp DepositFv.Role.builder key amount => some ({ data := #[10] } ++ key ++ amount)
  | DepositFv.Request.preregister config proof => some ({ data := #[11] } ++ config)
  | DepositFv.Request.finalize config amount => some ({ data := #[7] } ++ config ++ amount)
  | DepositFv.Request.setInhibited inhibited => none
  | DepositFv.Request.capacity role => none
  | DepositFv.Request.resetCounts => none
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.log

/--
info: @[expose] def DepositFv.Request.output : DepositFv.Storages → DepositFv.Request → ByteArray :=
fun storages x =>
  match x with
  | DepositFv.Request.capacity role =>
    have left := BitVec.ofNat 256 DepositFv.CAPACITY - storages.own role.countSlot;
    EthLib.Execution.Evm.wordBytes (if storages.own DepositFv.INHIBITED_SLOT = 0 then left else 0)
  | x => ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.output

/--
info: @[expose] def DepositFv.initialStorage : EthLib.Base.U256 → EthLib.Base.U256 :=
EthLib.Execution.Blocks.RequestQueue.setSlot (fun x => 0) DepositFv.INHIBITED_SLOT 1
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.initialStorage

/--
info: @[expose] def DepositFv.storagesOf : EthLib.Execution.State.TransactionState →
  EthLib.Base.Address → DepositFv.Storages :=
fun state self =>
  { own := EthLib.Execution.Blocks.SystemContract.storageOf state self,
    registry := EthLib.Execution.Blocks.SystemContract.storageOf state DepositFv.REGISTRY_ADDRESS }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.storagesOf

/--
info: structure DepositFv.Sent {fork : EthLib.Base.Fork} (message : EthLib.Execution.Evm.Message fork)
  (kind : EthLib.Execution.Evm.CallKind) (dest : EthLib.Base.Address) (calleeCode input : ByteArray)
  (msg : EthLib.Execution.Evm.Message fork) : Prop
number of parameters: 7
fields:
  DepositFv.Sent.caller : msg.caller = message.currentTarget
  DepositFv.Sent.currentTarget : msg.currentTarget = dest
  DepositFv.Sent.target : msg.target = some dest
  DepositFv.Sent.codeAddress : msg.codeAddress = some dest
  DepositFv.Sent.code : msg.code = calleeCode
  DepositFv.Sent.calldata : msg.calldata = input
  DepositFv.Sent.value : msg.value = 0
  DepositFv.Sent.depth : msg.depth = message.depth + 1
  DepositFv.Sent.isStatic : msg.isStatic = (kind == EthLib.Execution.Evm.CallKind.staticcall || message.isStatic)
  DepositFv.Sent.blockEnv : msg.blockEnv = message.blockEnv
  DepositFv.Sent.txEnv : msg.txEnv = message.txEnv
constructor:
  DepositFv.Sent.mk {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
    {kind : EthLib.Execution.Evm.CallKind} {dest : EthLib.Base.Address} {calleeCode input : ByteArray}
    {msg : EthLib.Execution.Evm.Message fork} (caller : msg.caller = message.currentTarget)
    (currentTarget : msg.currentTarget = dest) (target : msg.target = some dest)
    (codeAddress : msg.codeAddress = some dest) (code : msg.code = calleeCode) (calldata : msg.calldata = input)
    (value : msg.value = 0) (depth : msg.depth = message.depth + 1)
    (isStatic : msg.isStatic = (kind == EthLib.Execution.Evm.CallKind.staticcall || message.isStatic))
    (blockEnv : msg.blockEnv = message.blockEnv) (txEnv : msg.txEnv = message.txEnv) :
    DepositFv.Sent message kind dest calleeCode input msg
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Sent

/--
info: @[expose] def DepositFv.VerifierAccepts : {fork : EthLib.Base.Fork} →
  (M : Type) →
    [inst : EthLib.Execution.Evm.GasMeter M] →
      [EthLib.Execution.Evm.LawfulGasMeter M] →
        EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → ByteArray → ByteArray → Prop :=
fun {fork} M [EthLib.Execution.Evm.GasMeter M] [EthLib.Execution.Evm.LawfulGasMeter M] message state verifierCode
    input =>
  ∃ call before substate meter,
    ∃ (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ call.gas),
      ∃ ended,
        DepositFv.Sent message EthLib.Execution.Evm.CallKind.staticcall DepositFv.VERIFIER_ADDRESS verifierCode input
            call ∧
          call.gas < message.gas ∧
            EthLib.Execution.Evm.precompileAddress fork call = none ∧
              (∃ stored,
                  (stored = DepositFv.storagesOf state message.currentTarget ∨
                      ∃ role, stored = (DepositFv.storagesOf state message.currentTarget).count role) ∧
                    EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget stored.own state
                      before) ∧
                EthLib.Execution.Evm.processMessage fork call before substate meter held = Except.ok ended ∧
                  (↑ended).error = none ∧
                    BitVec.ofNat 256 (↑ended).output.size = 32 ∧
                      (↑ended).output.extract 0 32 = EthLib.Execution.Evm.wordBytes 1
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.VerifierAccepts

/--
info: @[expose] def DepositFv.VerifierAnswers : (M : Type) →
  [inst : EthLib.Execution.Evm.GasMeter M] →
    [EthLib.Execution.Evm.LawfulGasMeter M] → EthLib.Base.Fork → ByteArray → ℕ → ByteArray → Prop :=
fun M [EthLib.Execution.Evm.GasMeter M] [EthLib.Execution.Evm.LawfulGasMeter M] fork verifierCode limit input =>
  ∀ (call : EthLib.Execution.Evm.Message fork) (before : EthLib.Execution.State.TransactionState)
    (substate : EthLib.Execution.Evm.Substate) (meter : M)
    (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ call.gas),
    call.code = verifierCode →
      call.target.isSome = true →
        call.calldata = input →
          call.value = 0 →
            call.isStatic = true →
              EthLib.Execution.Evm.precompileAddress fork call = none →
                call.gas < 2 ^ 256 →
                  limit ≤ EthLib.Execution.Evm.GasMeter.gasLeft meter →
                    ∃ ended,
                      EthLib.Execution.Evm.processMessage fork call before substate meter held = Except.ok ended ∧
                        (↑ended).error = none ∧
                          (↑ended).output = EthLib.Execution.Evm.wordBytes 1 ∧
                            EthLib.Execution.Evm.GasMeter.gasLeft meter ≤
                              EthLib.Execution.Evm.GasMeter.gasLeft (↑ended).gas + limit
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.VerifierAnswers

/--
info: @[expose] def DepositFv.chainIdWord : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Base.U256 :=
fun {fork} message => BitVec.ofNat 256 message.blockEnv.chainId.toNat
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.chainIdWord

/--
info: @[expose] def DepositFv.contextOf : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → (ByteArray → Prop) → DepositFv.CallContext :=
fun {fork} message verified =>
  { verified := verified, chainId := DepositFv.chainIdWord message, value := message.value, caller := message.caller,
    self := message.currentTarget }
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.contextOf

/--
info: structure DepositFv.Leaves (contract : EthLib.Base.Address) (storages : DepositFv.Storages)
  (before after : EthLib.Execution.State.TransactionState) : Prop
number of parameters: 4
fields:
  DepositFv.Leaves.own : EthLib.Execution.Blocks.SystemContract.storageOf after contract = storages.own
  DepositFv.Leaves.registry : EthLib.Execution.Blocks.SystemContract.storageOf after DepositFv.REGISTRY_ADDRESS =
      storages.registry
  DepositFv.Leaves.others : ∀ (other : EthLib.Base.Address) (key : EthLib.Base.Bytes32),
      other ≠ contract → other ≠ DepositFv.REGISTRY_ADDRESS → after.getStorage other key = before.getStorage other key
  DepositFv.Leaves.accounts : ∀ (other : EthLib.Base.Address),
      after.getAccountOptional other = before.getAccountOptional other
  DepositFv.Leaves.codes : ∀ (codeHash : EthLib.Base.Hash32), after.getCode codeHash = before.getCode codeHash
constructor:
  DepositFv.Leaves.mk {contract : EthLib.Base.Address} {storages : DepositFv.Storages}
    {before after : EthLib.Execution.State.TransactionState}
    (own : EthLib.Execution.Blocks.SystemContract.storageOf after contract = storages.own)
    (registry : EthLib.Execution.Blocks.SystemContract.storageOf after DepositFv.REGISTRY_ADDRESS = storages.registry)
    (others :
      ∀ (other : EthLib.Base.Address) (key : EthLib.Base.Bytes32),
        other ≠ contract →
          other ≠ DepositFv.REGISTRY_ADDRESS → after.getStorage other key = before.getStorage other key)
    (accounts : ∀ (other : EthLib.Base.Address), after.getAccountOptional other = before.getAccountOptional other)
    (codes : ∀ (codeHash : EthLib.Base.Hash32), after.getCode codeHash = before.getCode codeHash) :
    DepositFv.Leaves contract storages before after
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Leaves

/--
info: structure DepositFv.Fulfilled {fork : EthLib.Base.Fork} {M : Type} [EthLib.Execution.Evm.GasMeter M]
  [EthLib.Execution.Evm.LawfulGasMeter M] (message : EthLib.Execution.Evm.Message fork)
  (entry : EthLib.Execution.State.TransactionState) (entrySubstate : EthLib.Execution.Evm.Substate)
  (verifierCode : ByteArray) (request : DepositFv.Request) (ended : EthLib.Execution.Evm.Evm fork M) : Prop
number of parameters: 10
fields:
  DepositFv.Fulfilled.decoded : DepositFv.decode message.calldata = some request
  DepositFv.Fulfilled.accepted : DepositFv.Request.Accepted
      (DepositFv.contextOf message (DepositFv.VerifierAccepts M message entry verifierCode))
      (DepositFv.storagesOf entry message.currentTarget) request
  DepositFv.Fulfilled.writable : request.writes = true → message.isStatic = false
  DepositFv.Fulfilled.output : ended.output =
      DepositFv.Request.output (DepositFv.storagesOf entry message.currentTarget) request
  DepositFv.Fulfilled.logs : ended.substate.logs =
      entrySubstate.logs ++
        Array.map (fun data => { address := message.currentTarget, topics := [], data := data }) request.log.toArray
  DepositFv.Fulfilled.state : DepositFv.Leaves message.currentTarget
      (DepositFv.Request.after (DepositFv.chainIdWord message) (DepositFv.storagesOf entry message.currentTarget)
        request)
      entry ended.state
constructor:
  DepositFv.Fulfilled.mk {fork : EthLib.Base.Fork} {M : Type} [EthLib.Execution.Evm.GasMeter M]
    [EthLib.Execution.Evm.LawfulGasMeter M] {message : EthLib.Execution.Evm.Message fork}
    {entry : EthLib.Execution.State.TransactionState} {entrySubstate : EthLib.Execution.Evm.Substate}
    {verifierCode : ByteArray} {request : DepositFv.Request} {ended : EthLib.Execution.Evm.Evm fork M}
    (decoded : DepositFv.decode message.calldata = some request)
    (accepted :
      DepositFv.Request.Accepted (DepositFv.contextOf message (DepositFv.VerifierAccepts M message entry verifierCode))
        (DepositFv.storagesOf entry message.currentTarget) request)
    (writable : request.writes = true → message.isStatic = false)
    (output : ended.output = DepositFv.Request.output (DepositFv.storagesOf entry message.currentTarget) request)
    (logs :
      ended.substate.logs =
        entrySubstate.logs ++
          Array.map (fun data => { address := message.currentTarget, topics := [], data := data }) request.log.toArray)
    (state :
      DepositFv.Leaves message.currentTarget
        (DepositFv.Request.after (DepositFv.chainIdWord message) (DepositFv.storagesOf entry message.currentTarget)
          request)
        entry ended.state) :
    DepositFv.Fulfilled message entry entrySubstate verifierCode request ended
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Fulfilled

/--
info: @[expose] def DepositFv.FailsClean : {fork : EthLib.Base.Fork} →
  {M : Type} →
    [EthLib.Execution.Evm.GasMeter M] →
      EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Evm fork M → Prop :=
fun {fork} {M} [EthLib.Execution.Evm.GasMeter M] state ended =>
  ended.error ≠ none → ended.output = ByteArray.empty ∧ ended.state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.FailsClean

/--
info: @[expose] def DepositFv.Safe : {fork : EthLib.Base.Fork} →
  {M : Type} →
    [inst : EthLib.Execution.Evm.GasMeter M] →
      [EthLib.Execution.Evm.LawfulGasMeter M] →
        EthLib.Execution.Evm.Message fork →
          EthLib.Execution.State.TransactionState →
            EthLib.Execution.Evm.Substate → ByteArray → EthLib.Execution.Evm.Evm fork M → Prop :=
fun {fork} {M} [EthLib.Execution.Evm.GasMeter M] [EthLib.Execution.Evm.LawfulGasMeter M] message state substate
    verifierCode ended =>
  (ended.error = none →
      ∃ entry entrySubstate request,
        EthLib.Execution.Evm.Entered fork message state substate entry entrySubstate ∧
          DepositFv.Fulfilled message entry entrySubstate verifierCode request ended) ∧
    DepositFv.FailsClean state ended
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Safe

/--
info: @[expose] def DepositFv.NoPrecompileAt : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Base.Address → Prop :=
fun {fork} message address =>
  ∀ (moved : EthLib.Base.Address),
    message.txEnv.precompiles address = some moved →
      EthLib.Execution.Evm.Precompiles.isPrecompile fork (BitVec.toNat moved.toU256) = false
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.NoPrecompileAt

/--
info: structure DepositFv.Installed {fork : EthLib.Base.Fork} (message : EthLib.Execution.Evm.Message fork)
  (state : EthLib.Execution.State.TransactionState) (verifierCode : ByteArray) : Prop
number of parameters: 4
fields:
  DepositFv.Installed.verifier : state.getCode (state.getAccount DepositFv.VERIFIER_ADDRESS).codeHash =
      Except.ok verifierCode
  DepositFv.Installed.plain : EthLib.Execution.Evm.delegatedAddress verifierCode = none
  DepositFv.Installed.verifierFree : DepositFv.NoPrecompileAt message DepositFv.VERIFIER_ADDRESS
  DepositFv.Installed.registry : state.getCode (state.getAccount DepositFv.REGISTRY_ADDRESS).codeHash =
      Except.ok SystemRegistryFv.CODE
  DepositFv.Installed.registryFree : DepositFv.NoPrecompileAt message DepositFv.REGISTRY_ADDRESS
  DepositFv.Installed.apart : DepositFv.REGISTRY_ADDRESS ≠ message.currentTarget
constructor:
  DepositFv.Installed.mk {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
    {state : EthLib.Execution.State.TransactionState} {verifierCode : ByteArray}
    (verifier : state.getCode (state.getAccount DepositFv.VERIFIER_ADDRESS).codeHash = Except.ok verifierCode)
    (plain : EthLib.Execution.Evm.delegatedAddress verifierCode = none)
    (verifierFree : DepositFv.NoPrecompileAt message DepositFv.VERIFIER_ADDRESS)
    (registry : state.getCode (state.getAccount DepositFv.REGISTRY_ADDRESS).codeHash = Except.ok SystemRegistryFv.CODE)
    (registryFree : DepositFv.NoPrecompileAt message DepositFv.REGISTRY_ADDRESS)
    (apart : DepositFv.REGISTRY_ADDRESS ≠ message.currentTarget) : DepositFv.Installed message state verifierCode
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Installed

/--
info: @[expose] def DepositFv.callGas : EthLib.Base.Fork → ℕ → ℕ :=
fun fork limit => limit + limit / 63 + 52000 * EthLib.Execution.Evm.storageGasScale fork + 60000
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.callGas

/--
info: @[expose] def DepositFv.Request.payment : DepositFv.Request → Option ℕ :=
fun x =>
  match x with
  | DepositFv.Request.deposit role config amount proof => some (DepositFv.gweiOf amount)
  | DepositFv.Request.topUp role key amount => some (DepositFv.gweiOf amount)
  | DepositFv.Request.finalize config amount => some (DepositFv.gweiOf amount)
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.payment

/--
info: @[expose] def DepositFv.Request.countedRole : DepositFv.Request → Option DepositFv.Role :=
fun x =>
  match x with
  | DepositFv.Request.deposit role config amount proof => some role
  | DepositFv.Request.topUp role key amount => some role
  | DepositFv.Request.finalize config amount => some DepositFv.Role.validator
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Request.countedRole

/--
info: @[expose] def DepositFv.digestInput : DepositFv.Role → EthLib.Base.U256 → ByteArray → ByteArray :=
fun role chainId config =>
  EthLib.Execution.Evm.wordBytes role.proofDomain ++ EthLib.Execution.Evm.wordBytes chainId ++ config
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.digestInput

/--
info: @[expose] def DepositFv.occupancyInput : DepositFv.Role → ByteArray → ByteArray :=
fun role key => EthLib.Execution.Evm.wordBytes role.occupancyDomain ++ key
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.occupancyInput

/--
info: @[expose] def DepositFv.Deployed : EthLib.Base.Address →
  EthLib.Execution.State.TransactionState → EthLib.Execution.State.TransactionState → Prop :=
fun address state post =>
  post.getAccountCode address = Except.ok DepositFv.CODE ∧
    (∀ (slot : EthLib.Base.U256),
        EthLib.Execution.Blocks.SystemContract.storageOf post address slot = DepositFv.initialStorage slot) ∧
      ∀ (other : EthLib.Base.Address) (key : EthLib.Base.Bytes32),
        other ≠ address → post.getStorage other key = state.getStorage other key
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.Deployed

/--
info: @[expose] def DepositFv.DEPLOY_GAS : ℕ :=
563000
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.DEPLOY_GAS

/--
info: @[expose] def DepositFv.DEPLOY_EXECUTION_GAS : ℕ :=
32000
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.DEPLOY_EXECUTION_GAS

/--
info: @[expose] def DepositFv.DEPLOY_STATE_GAS : ℕ :=
EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS + DepositFv.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CPSB
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.DEPLOY_STATE_GAS

/--
info: @[expose] def DepositFv.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat DepositFv.CODE_NUMBER DepositFv.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.CODE

/--
info: @[expose] def DepositFv.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat DepositFv.INITCODE_NUMBER DepositFv.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.INITCODE

/--
info: @[expose] def DepositFv.CODE_SIZE : ℕ :=
2700
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.CODE_SIZE

/--
info: @[expose] def DepositFv.INITCODE_SIZE : ℕ :=
2722
-/
#guard_msgs (whitespace := lax) in
#print DepositFv.INITCODE_SIZE
