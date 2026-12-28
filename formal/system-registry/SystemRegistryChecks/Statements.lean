module

public import SystemRegistryFv

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of the statements is not the one written here.
-/

/-! ## The theorems -/

/--
info: @SystemRegistryFv.runtime_run : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork} {gas : ℕ}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {returnData : ByteArray},
  EthLib.Base.Fork.shapella ≤ fork →
    message.calldata.size < 2 ^ 256 →
      SystemRegistryFv.GasSuffices message state gas →
        EthLib.Execution.Evm.Logic.HoareG fork
          (EthLib.Execution.Evm.Logic.At SystemRegistryFv.CODE message 0 [] ByteArray.empty gas state substate
            returnData)
          fun z =>
          z.running = false ∧
              ¬SystemRegistryFv.Blocked message state ∧
                SystemRegistryFv.EndsAs (SystemRegistryFv.callOf message state) message state substate z ∨
            EthLib.Execution.Evm.Logic.Stuck z ∧ SystemRegistryFv.Blocked message state
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.runtime_run

/--
info: @SystemRegistryFv.call_safe_meter : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {Meter : Type}
  [inst : EthLib.Execution.Evm.GasMeter Meter] [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
            SystemRegistryFv.Safe message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_safe_meter

/--
info: @SystemRegistryFv.call_safe : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          EthLib.Execution.Evm.withForkMeter fork
            fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
            ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
              (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
              EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                SystemRegistryFv.Safe message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_safe

/--
info: @SystemRegistryFv.call_live : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          ¬SystemRegistryFv.Blocked message state →
            SystemRegistryFv.GasSuffices message state message.gas →
              SystemRegistryFv.ValueMoves message state →
                ∃ ended,
                  EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                      Except.ok ended ∧
                    SystemRegistryFv.EndsAs (SystemRegistryFv.callOf message state) message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_live

/--
info: @SystemRegistryFv.call_live_meter : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          ¬SystemRegistryFv.Blocked message state →
            SystemRegistryFv.GasSuffices message state meter.gasLeft →
              message.gas < 2 ^ 256 →
                SystemRegistryFv.ValueMoves message state →
                  ∃ ended,
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended ∧
                      SystemRegistryFv.EndsAs (SystemRegistryFv.callOf message state) message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_live_meter

/--
info: @SystemRegistryFv.call_live_split : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          ¬SystemRegistryFv.Blocked message state →
            SystemRegistryFv.MeterSuffices message state meter →
              message.gas < 2 ^ 256 →
                SystemRegistryFv.ValueMoves message state →
                  ∃ ended,
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended ∧
                      SystemRegistryFv.EndsAs (SystemRegistryFv.callOf message state) message state substate ↑ended
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_live_split

/--
info: @SystemRegistryFv.EndsAs.error_eq_none_iff : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {outcome : Option SystemRegistryFv.Outcome} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  {ended : EthLib.Execution.Evm.Evm fork Meter},
  SystemRegistryFv.EndsAs outcome message state substate ended → (ended.error = none ↔ outcome.isSome = true)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.EndsAs.error_eq_none_iff

/--
info: @SystemRegistryFv.call_stateGas : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate}
  {meter : EthLib.Execution.Evm.StateGasMeter} {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          meter.spill = 0 ∧ meter.baseline = meter.reservoir →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              ((↑ended).error = none →
                  ∃ outcome,
                    SystemRegistryFv.callOf message state = some outcome ∧
                      (↑ended).gas.stateGasUsed =
                        meter.stateGasUsed +
                          SystemRegistryFv.Outcome.stateGas fork
                            (SystemRegistryFv.originalOf state message.currentTarget)
                            (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) outcome) ∧
                ((↑ended).error ≠ none → (↑ended).gas.stateGasUsed = meter.stateGasUsed)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.call_stateGas

/--
info: @SystemRegistryFv.stateGas_le : ∀ {fork : EthLib.Base.Fork} (outcome : SystemRegistryFv.Outcome)
  (original read : EthLib.Base.U256 → EthLib.Base.U256),
  SystemRegistryFv.Outcome.stateGas fork original read outcome ≤ ↑EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.stateGas_le

/--
info: @SystemRegistryFv.changes_only_authorized : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          EthLib.Execution.Evm.withForkMeter fork
            fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
            ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
              (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
              EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                (∀ (slot : EthLib.Base.U256),
                    EthLib.Execution.Blocks.SystemContract.storageOf (↑ended).state message.currentTarget slot ≠
                        EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget slot →
                      (↑ended).error = none ∧
                        message.value = 0 ∧
                          message.isStatic = false ∧
                            SystemRegistryFv.MayWrite message.caller message.calldata
                              (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) slot
                              (EthLib.Execution.Blocks.SystemContract.storageOf (↑ended).state message.currentTarget
                                slot)) ∧
                  ∀ (other : EthLib.Base.Address) (key : EthLib.Base.Bytes32),
                    other ≠ message.currentTarget → (↑ended).state.getStorage other key = state.getStorage other key
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.changes_only_authorized

/--
info: @SystemRegistryFv.static_write_fails : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          message.isStatic = true →
            SystemRegistryFv.Writes message state →
              EthLib.Execution.Evm.withForkMeter fork
                fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                  (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                  EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                    (↑ended).error ≠ none ∧ (↑ended).output = ByteArray.empty ∧ (↑ended).state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.static_write_fails

/--
info: @SystemRegistryFv.read_open : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {key : EthLib.Base.U256},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.value = 0 →
          SystemRegistryFv.decode message.calldata = some (SystemRegistryFv.Request.getValue key) →
            3000 ≤ message.gas →
              message.gas < 2 ^ 256 →
                EthLib.Execution.Evm.withForkMeter fork
                  fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∃ ended,
                    EthLib.Execution.Evm.processMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                        Except.ok ended ∧
                      (↑ended).error = none ∧
                        (↑ended).output =
                            EthLib.Execution.Evm.wordBytes
                              (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget
                                (SystemRegistryFv.valueSlot key)) ∧
                          ∀ (address : EthLib.Base.Address) (slot : EthLib.Base.Bytes32),
                            (↑ended).state.getStorage address slot = state.getStorage address slot
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.read_open

/--
info: @SystemRegistryFv.systemCall_registry : ∀ {fork : EthLib.Base.Fork} {env : EthLib.Execution.Evm.BlockEnvironment fork}
  {block : EthLib.Execution.State.BlockState} {target : EthLib.Base.Address} {data : ByteArray}
  {outcome : SystemRegistryFv.Outcome},
  EthLib.Base.Fork.shapella ≤ fork →
    (EthLib.Execution.State.TransactionState.ofBlock block).getAccountCode target = Except.ok SystemRegistryFv.CODE →
      EthLib.Execution.Evm.Precompiles.addedAt (BitVec.toNat target.toU256) = none →
        data.size < 2 ^ 256 →
          SystemRegistryFv.call EthLib.Execution.Evm.SYSTEM_ADDRESS 0 data
                (EthLib.Execution.Blocks.SystemContract.storageOf
                  (EthLib.Execution.State.TransactionState.ofBlock block) target) =
              some outcome →
            ∃ out,
              EthLib.Execution.Blocks.systemCall env block target data = Except.ok out ∧
                out.error = none ∧
                  out.returnData = outcome.output ∧
                    EthLib.Execution.Blocks.SystemContract.WritesStorage target
                      (outcome.store
                        (EthLib.Execution.Blocks.SystemContract.storageOf
                          (EthLib.Execution.State.TransactionState.ofBlock block) target))
                      (EthLib.Execution.State.TransactionState.ofBlock block) out.postState
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.systemCall_registry

/--
info: @SystemRegistryFv.valueSlot_inj : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    ∀ {first second : EthLib.Base.U256},
      first ∈ keys →
        second ∈ keys → SystemRegistryFv.valueSlot first = SystemRegistryFv.valueSlot second → first = second
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.valueSlot_inj

/--
info: @SystemRegistryFv.authoritySlot_inj : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    ∀ {first second : EthLib.Base.Address},
      first ∈ writers →
        second ∈ writers → SystemRegistryFv.authoritySlot first = SystemRegistryFv.authoritySlot second → first = second
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.authoritySlot_inj

/--
info: @SystemRegistryFv.valueSlot_ne_authoritySlot : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    ∀ {key : EthLib.Base.U256} {writer : EthLib.Base.Address},
      key ∈ keys → writer ∈ writers → SystemRegistryFv.valueSlot key ≠ SystemRegistryFv.authoritySlot writer
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.valueSlot_ne_authoritySlot

/--
info: @SystemRegistryFv.holds_initial : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    EthLib.Execution.Evm.SYSTEM_ADDRESS ∈ writers →
      SystemRegistryFv.Holds keys writers SystemRegistryFv.initialStorage SystemRegistryFv.Registry.initial
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.holds_initial

/--
info: @SystemRegistryFv.Holds.after : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    ∀ {read : EthLib.Base.U256 → EthLib.Base.U256} {registry : SystemRegistryFv.Registry}
      {received : SystemRegistryFv.Received},
      SystemRegistryFv.Holds keys writers read registry →
        SystemRegistryFv.NamesInUse keys writers received →
          SystemRegistryFv.Holds keys writers (SystemRegistryFv.storageAfter read received) (registry.after received)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.Holds.after

/--
info: @SystemRegistryFv.holds_run : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address},
  SystemRegistryFv.NoCollision keys writers →
    EthLib.Execution.Evm.SYSTEM_ADDRESS ∈ writers →
      ∀ (run : List SystemRegistryFv.Received),
        (∀ received ∈ run, SystemRegistryFv.NamesInUse keys writers received) →
          SystemRegistryFv.Holds keys writers
            (List.foldl SystemRegistryFv.storageAfter SystemRegistryFv.initialStorage run)
            (List.foldl SystemRegistryFv.Registry.after SystemRegistryFv.Registry.initial run)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.holds_run

/--
info: @SystemRegistryFv.Trace.last_eq : ∀ {target : EthLib.Base.Address} {read last : EthLib.Base.U256 → EthLib.Base.U256}
  {run : List SystemRegistryFv.Received},
  SystemRegistryFv.Trace target read run last → last = List.foldl SystemRegistryFv.storageAfter read run
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.Trace.last_eq

/--
info: @SystemRegistryFv.holds_trace : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address}
  {target : EthLib.Base.Address} {run : List SystemRegistryFv.Received} {last : EthLib.Base.U256 → EthLib.Base.U256},
  SystemRegistryFv.Trace target SystemRegistryFv.initialStorage run last →
    SystemRegistryFv.NoCollision keys writers →
      EthLib.Execution.Evm.SYSTEM_ADDRESS ∈ writers →
        (∀ received ∈ run, SystemRegistryFv.NamesInUse keys writers received) →
          SystemRegistryFv.Holds keys writers last
            (List.foldl SystemRegistryFv.Registry.after SystemRegistryFv.Registry.initial run)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.holds_trace

/--
info: @SystemRegistryFv.storageOf_processMessage : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {Meter : Type}
  [inst : EthLib.Execution.Evm.GasMeter Meter] [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
            EthLib.Execution.Blocks.SystemContract.storageOf (↑ended).state message.currentTarget =
              SystemRegistryFv.storageAfter
                (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
                { caller := message.caller, value := message.value, input := message.calldata,
                  completed := (↑ended).error.isNone }
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.storageOf_processMessage

/--
info: @SystemRegistryFv.output_getValue : ∀ {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address}
  {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate} {key : EthLib.Base.U256}
  {registry : SystemRegistryFv.Registry},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          SystemRegistryFv.Holds keys writers
              (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget) registry →
            key ∈ keys →
              SystemRegistryFv.decode message.calldata = some (SystemRegistryFv.Request.getValue key) →
                EthLib.Execution.Evm.withForkMeter fork
                  fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
                  ∀ (meter : Meter) (held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas)
                    (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
                    EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
                      (↑ended).error = none → (↑ended).output = EthLib.Execution.Evm.wordBytes (registry.values key)
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.output_getValue

/--
info: @SystemRegistryFv.grants_after_ne : ∀ {registry : SystemRegistryFv.Registry} {received : SystemRegistryFv.Received}
  {writer : EthLib.Base.Address},
  (registry.after received).grants writer ≠ registry.grants writer →
    received.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS ∧
      received.completed = true ∧
        received.value = 0 ∧
          SystemRegistryFv.decode received.input =
            some (SystemRegistryFv.Request.setAuthority writer ((registry.after received).grants writer))
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.grants_after_ne

/--
info: @SystemRegistryFv.values_after_ne : ∀ {registry : SystemRegistryFv.Registry} {received : SystemRegistryFv.Received}
  {key : EthLib.Base.U256},
  (registry.after received).values key ≠ registry.values key →
    registry.grants received.caller = true ∧
      received.completed = true ∧
        received.value = 0 ∧
          SystemRegistryFv.decode received.input =
            some (SystemRegistryFv.Request.setValue key ((registry.after received).values key))
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.values_after_ne

/--
info: @SystemRegistryFv.create_safe : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.INITCODE →
      message.codeAddress = none →
        EthLib.Execution.Evm.withForkMeter fork
          fun Meter [EthLib.Execution.Evm.GasMeter Meter] [EthLib.Execution.Evm.LawfulGasMeter Meter] =>
          ∀ (ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }),
            EthLib.Execution.Evm.processCreateMessage fork message state substate
                  (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                Except.ok ended →
              (↑ended).error = none →
                message.value = 0 ∧ SystemRegistryFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.create_safe

/--
info: @SystemRegistryFv.create_live : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.shapella ≤ fork →
    fork < EthLib.Base.Fork.glamsterdam →
      message.code = SystemRegistryFv.INITCODE →
        message.codeAddress = none →
          message.value = 0 →
            message.isStatic = false →
              (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
                SystemRegistryFv.DEPLOY_GAS ≤ message.gas →
                  ∃ ended,
                    EthLib.Execution.Evm.processCreateMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                        Except.ok ended ∧
                      (↑ended).error = none ∧ SystemRegistryFv.Deployed message.currentTarget state (↑ended).state
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.create_live

/--
info: @SystemRegistryFv.create_live_stateGas : ∀ {fork : EthLib.Base.Fork} {message : EthLib.Execution.Evm.Message fork}
  {state : EthLib.Execution.State.TransactionState} {substate : EthLib.Execution.Evm.Substate},
  EthLib.Base.Fork.glamsterdam ≤ fork →
    message.code = SystemRegistryFv.INITCODE →
      message.codeAddress = none →
        message.value = 0 →
          message.isStatic = false →
            (state.getAccount message.currentTarget).nonce ≠ EthLib.Execution.State.MAX_NONCE →
              SystemRegistryFv.DEPLOY_EXECUTION_GAS ≤ message.gas →
                SystemRegistryFv.DEPLOY_EXECUTION_GAS + SystemRegistryFv.DEPLOY_STATE_GAS ≤
                    message.gas + message.reservoir →
                  message.gas < 2 ^ 256 →
                    ∃ ended,
                      EthLib.Execution.Evm.processCreateMessage fork message state substate
                            (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯ =
                          Except.ok ended ∧
                        (↑ended).error = none ∧
                          SystemRegistryFv.Deployed message.currentTarget state (↑ended).state ∧
                            (↑ended).gas.stateGasUsed = ↑SystemRegistryFv.DEPLOY_STATE_GAS
-/
#guard_msgs (whitespace := lax) in
#check @SystemRegistryFv.create_live_stateGas

/-! ## The definitions that they use -/

/--
info: @[expose] def SystemRegistryFv.VALUE_DOMAIN : EthLib.Base.U256 :=
0
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.VALUE_DOMAIN

/--
info: @[expose] def SystemRegistryFv.AUTHORITY_DOMAIN : EthLib.Base.U256 :=
1
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.AUTHORITY_DOMAIN

/--
info: @[expose] def SystemRegistryFv.GET_VALUE_SELECTOR : ByteArray :=
{ data := #[105, 132, 57, 64] }
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.GET_VALUE_SELECTOR

/--
info: @[expose] def SystemRegistryFv.SET_VALUE_SELECTOR : ByteArray :=
{ data := #[21, 69, 157, 185] }
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.SET_VALUE_SELECTOR

/--
info: @[expose] def SystemRegistryFv.SET_AUTHORITY_SELECTOR : ByteArray :=
{ data := #[181, 240, 211, 92] }
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.SET_AUTHORITY_SELECTOR

/--
info: @[expose] def SystemRegistryFv.slotOf : EthLib.Base.U256 → EthLib.Base.U256 → EthLib.Base.U256 :=
fun key domain =>
  EthLib.Execution.Evm.keccak (EthLib.Execution.Evm.wordBytes key ++ EthLib.Execution.Evm.wordBytes domain)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.slotOf

/--
info: @[expose] def SystemRegistryFv.valueSlot : EthLib.Base.U256 → EthLib.Base.U256 :=
fun key => SystemRegistryFv.slotOf key SystemRegistryFv.VALUE_DOMAIN
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.valueSlot

/--
info: @[expose] def SystemRegistryFv.authoritySlot : EthLib.Base.Address → EthLib.Base.U256 :=
fun writer => SystemRegistryFv.slotOf writer.toU256 SystemRegistryFv.AUTHORITY_DOMAIN
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.authoritySlot

/--
info: inductive SystemRegistryFv.Request : Type
number of parameters: 0
constructors:
SystemRegistryFv.Request.getValue : EthLib.Base.U256 → SystemRegistryFv.Request
SystemRegistryFv.Request.setValue : EthLib.Base.U256 → EthLib.Base.U256 → SystemRegistryFv.Request
SystemRegistryFv.Request.setAuthority : EthLib.Base.Address → Bool → SystemRegistryFv.Request
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Request

/--
info: @[expose] def SystemRegistryFv.decode : ByteArray → Option SystemRegistryFv.Request :=
fun input =>
  have selector := input.extract 0 4;
  have first := EthLib.Execution.Evm.loadWord input 4 32;
  have second := EthLib.Execution.Evm.loadWord input 36 32;
  if selector = SystemRegistryFv.GET_VALUE_SELECTOR ∧ input.size = 36 then
    some (SystemRegistryFv.Request.getValue first)
  else
    if selector = SystemRegistryFv.SET_VALUE_SELECTOR ∧ input.size = 68 then
      some (SystemRegistryFv.Request.setValue first second)
    else
      if
          selector = SystemRegistryFv.SET_AUTHORITY_SELECTOR ∧
            input.size = 68 ∧ BitVec.toNat first < 2 ^ 160 ∧ BitVec.toNat second < 2 then
        some
          (SystemRegistryFv.Request.setAuthority (EthLib.Base.Address.ofNat (BitVec.toNat first))
            (decide (BitVec.toNat second = 1)))
      else none
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.decode

/--
info: @[expose] def SystemRegistryFv.Request.write : EthLib.Base.Address →
  (EthLib.Base.U256 → EthLib.Base.U256) →
    SystemRegistryFv.Request → Option (Option (EthLib.Base.U256 × EthLib.Base.U256)) :=
fun caller read x =>
  match x with
  | SystemRegistryFv.Request.getValue key => some none
  | SystemRegistryFv.Request.setValue key value =>
    if read (SystemRegistryFv.authoritySlot caller) = 1 then some (some (SystemRegistryFv.valueSlot key, value))
    else none
  | SystemRegistryFv.Request.setAuthority writer enabled =>
    if caller = EthLib.Execution.Evm.SYSTEM_ADDRESS then
      some (some (SystemRegistryFv.authoritySlot writer, if enabled = true then 1 else 0))
    else none
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Request.write

/--
info: @[expose] def SystemRegistryFv.Request.output : (EthLib.Base.U256 → EthLib.Base.U256) →
  SystemRegistryFv.Request → ByteArray :=
fun read x =>
  match x with
  | SystemRegistryFv.Request.getValue key => EthLib.Execution.Evm.wordBytes (read (SystemRegistryFv.valueSlot key))
  | SystemRegistryFv.Request.setValue key value => ByteArray.empty
  | SystemRegistryFv.Request.setAuthority writer enabled => ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Request.output

/--
info: structure SystemRegistryFv.Outcome : Type
number of parameters: 0
fields:
  SystemRegistryFv.Outcome.write : Option (EthLib.Base.U256 × EthLib.Base.U256)
  SystemRegistryFv.Outcome.output : ByteArray
constructor:
  SystemRegistryFv.Outcome.mk (write : Option (EthLib.Base.U256 × EthLib.Base.U256)) (output : ByteArray) :
    SystemRegistryFv.Outcome
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Outcome

/--
info: @[expose] def SystemRegistryFv.call : EthLib.Base.Address →
  EthLib.Base.U256 → ByteArray → (EthLib.Base.U256 → EthLib.Base.U256) → Option SystemRegistryFv.Outcome :=
fun caller value input read =>
  if value ≠ 0 then none
  else
    (SystemRegistryFv.decode input).bind fun request =>
      Option.map (fun write => { write := write, output := SystemRegistryFv.Request.output read request })
        (SystemRegistryFv.Request.write caller read request)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.call

/--
info: @[expose] def SystemRegistryFv.Outcome.store : SystemRegistryFv.Outcome →
  (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256 :=
fun outcome read =>
  match (motive := Option (EthLib.Base.U256 × EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256)
    outcome.write with
  | none => read
  | some (slot, word) => EthLib.Execution.Blocks.RequestQueue.setSlot read slot word
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Outcome.store

/--
info: @[expose] def SystemRegistryFv.Outcome.stateGas : EthLib.Base.Fork →
  (EthLib.Base.U256 → EthLib.Base.U256) → (EthLib.Base.U256 → EthLib.Base.U256) → SystemRegistryFv.Outcome → ℤ :=
fun fork original read outcome =>
  match outcome.write with
  | none => 0
  | some (slot, word) =>
    ↑(EthLib.Execution.Evm.sstoreStateGas fork (original slot) (read slot) word) -
      ↑(EthLib.Execution.Evm.sstoreStateRefill fork (original slot) (read slot) word)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Outcome.stateGas

/--
info: @[expose] def SystemRegistryFv.initialStorage : EthLib.Base.U256 → EthLib.Base.U256 :=
EthLib.Execution.Blocks.RequestQueue.setSlot (fun x => 0)
  (SystemRegistryFv.authoritySlot EthLib.Execution.Evm.SYSTEM_ADDRESS) 1
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.initialStorage

/--
info: @[expose] def SystemRegistryFv.CODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat SystemRegistryFv.CODE_NUMBER SystemRegistryFv.CODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.CODE

/--
info: @[expose] def SystemRegistryFv.INITCODE : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat SystemRegistryFv.INITCODE_NUMBER SystemRegistryFv.INITCODE_SIZE
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.INITCODE

/--
info: @[expose] def SystemRegistryFv.CODE_SIZE : ℕ :=
191
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.CODE_SIZE

/--
info: @[expose] def SystemRegistryFv.INITCODE_SIZE : ℕ :=
243
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.INITCODE_SIZE

/--
info: @[expose] def SystemRegistryFv.callOf : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → Option SystemRegistryFv.Outcome :=
fun {fork} message state =>
  SystemRegistryFv.call message.caller message.value message.calldata
    (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.callOf

/--
info: @[expose] def SystemRegistryFv.EndsAs : {fork : EthLib.Base.Fork} →
  Option SystemRegistryFv.Outcome →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState →
        EthLib.Execution.Evm.Substate →
          {Meter : Type} → [EthLib.Execution.Evm.GasMeter Meter] → EthLib.Execution.Evm.Evm fork Meter → Prop :=
fun {fork} outcome message state substate {Meter} [EthLib.Execution.Evm.GasMeter Meter] ended =>
  match outcome with
  | some outcome =>
    ended.error = none ∧
      ended.output = outcome.output ∧
        EthLib.Execution.Blocks.SystemContract.WritesStorage message.currentTarget
            (outcome.store (EthLib.Execution.Blocks.SystemContract.storageOf state message.currentTarget)) state
            ended.state ∧
          ended.substate.logs = substate.logs ∧ ended.state.getStorageOriginal = state.getStorageOriginal
  | none =>
    ended.error = some EthLib.Execution.Evm.EvmError.revert ∧ ended.output = ByteArray.empty ∧ ended.state.ReadsAs state
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.EndsAs

/--
info: @[expose] def SystemRegistryFv.Writes : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → Prop :=
fun {fork} message state =>
  ∃ outcome, SystemRegistryFv.callOf message state = some outcome ∧ outcome.write.isSome = true
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Writes

/--
info: @[expose] def SystemRegistryFv.CannotWrite : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → Prop :=
fun {fork} message state => message.isStatic = true ∨ state.getAccountOptional message.currentTarget = none
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.CannotWrite

/--
info: @[expose] def SystemRegistryFv.Blocked : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → Prop :=
fun {fork} message state => SystemRegistryFv.CannotWrite message state ∧ SystemRegistryFv.Writes message state
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Blocked

/--
info: @[expose] def SystemRegistryFv.GasSuffices : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → ℕ → Prop :=
fun {fork} message state gas =>
  3000 ≤ gas ∧ (SystemRegistryFv.Writes message state → 25000 * EthLib.Execution.Evm.storageGasScale fork + 3000 ≤ gas)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.GasSuffices

/--
info: @[reducible, expose] def SystemRegistryFv.ValueMoves : {fork : EthLib.Base.Fork} →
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
#print SystemRegistryFv.ValueMoves

/--
info: @[expose] def SystemRegistryFv.Safe : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState →
      EthLib.Execution.Evm.Substate →
        {Meter : Type} → [EthLib.Execution.Evm.GasMeter Meter] → EthLib.Execution.Evm.Evm fork Meter → Prop :=
fun {fork} message state substate {Meter} [EthLib.Execution.Evm.GasMeter Meter] ended =>
  (ended.error = none →
      ∃ outcome,
        SystemRegistryFv.callOf message state = some outcome ∧
          SystemRegistryFv.EndsAs (some outcome) message state substate ended ∧
            (outcome.write.isSome = true → message.isStatic = false)) ∧
    (ended.error ≠ none → ended.output = ByteArray.empty ∧ ended.state.ReadsAs state)
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Safe

/--
info: @[expose] def SystemRegistryFv.WRITE_EXECUTION_GAS : ℕ :=
15100
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.WRITE_EXECUTION_GAS

/--
info: @[expose] def SystemRegistryFv.MeterSuffices : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.StateGasMeter → Prop :=
fun {fork} message state meter =>
  3000 ≤ meter.gasLeft ∧
    (SystemRegistryFv.Writes message state →
      SystemRegistryFv.WRITE_EXECUTION_GAS ≤ meter.gasLeft ∧
        SystemRegistryFv.WRITE_EXECUTION_GAS + EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS ≤
          meter.gasLeft + (meter.reservoir - meter.spill))
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.MeterSuffices

/--
info: @[expose] def SystemRegistryFv.originalOf : EthLib.Execution.State.TransactionState →
  EthLib.Base.Address → EthLib.Base.U256 → EthLib.Base.U256 :=
fun state address slot => state.getStorageOriginal address slot.toBeBytes
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.originalOf

/--
info: @[expose] def SystemRegistryFv.MayWrite : EthLib.Base.Address →
  ByteArray → (EthLib.Base.U256 → EthLib.Base.U256) → EthLib.Base.U256 → EthLib.Base.U256 → Prop :=
fun caller input read slot word =>
  (∃ key,
      SystemRegistryFv.decode input = some (SystemRegistryFv.Request.setValue key word) ∧
        slot = SystemRegistryFv.valueSlot key ∧ read (SystemRegistryFv.authoritySlot caller) = 1) ∨
    ∃ writer enabled,
      SystemRegistryFv.decode input = some (SystemRegistryFv.Request.setAuthority writer enabled) ∧
        slot = SystemRegistryFv.authoritySlot writer ∧
          (word = if enabled = true then 1 else 0) ∧ caller = EthLib.Execution.Evm.SYSTEM_ADDRESS
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.MayWrite

/--
info: structure SystemRegistryFv.Registry : Type
number of parameters: 0
fields:
  SystemRegistryFv.Registry.values : EthLib.Base.U256 → EthLib.Base.U256
  SystemRegistryFv.Registry.grants : EthLib.Base.Address → Bool
constructor:
  SystemRegistryFv.Registry.mk (values : EthLib.Base.U256 → EthLib.Base.U256) (grants : EthLib.Base.Address → Bool) :
    SystemRegistryFv.Registry
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Registry

/--
info: @[expose] def SystemRegistryFv.Registry.initial : SystemRegistryFv.Registry :=
{ values := fun x => 0, grants := fun writer => decide (writer = EthLib.Execution.Evm.SYSTEM_ADDRESS) }
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Registry.initial

/--
info: structure SystemRegistryFv.Received : Type
number of parameters: 0
fields:
  SystemRegistryFv.Received.caller : EthLib.Base.Address
  SystemRegistryFv.Received.value : EthLib.Base.U256
  SystemRegistryFv.Received.input : ByteArray
  SystemRegistryFv.Received.completed : Bool
constructor:
  SystemRegistryFv.Received.mk (caller : EthLib.Base.Address) (value : EthLib.Base.U256) (input : ByteArray)
    (completed : Bool) : SystemRegistryFv.Received
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Received

/--
info: @[expose] def SystemRegistryFv.Registry.after : SystemRegistryFv.Registry →
  SystemRegistryFv.Received → SystemRegistryFv.Registry :=
fun registry received =>
  if received.completed = true ∧ received.value = 0 then
    match SystemRegistryFv.decode received.input with
    | some (SystemRegistryFv.Request.setValue key value) =>
      if registry.grants received.caller = true then
        { values := fun other => if other = key then value else registry.values other, grants := registry.grants }
      else registry
    | some (SystemRegistryFv.Request.setAuthority writer enabled) =>
      if received.caller = EthLib.Execution.Evm.SYSTEM_ADDRESS then
        { values := registry.values, grants := fun other => if other = writer then enabled else registry.grants other }
      else registry
    | x => registry
  else registry
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Registry.after

/--
info: @[expose] def SystemRegistryFv.storageAfter : (EthLib.Base.U256 → EthLib.Base.U256) →
  SystemRegistryFv.Received → EthLib.Base.U256 → EthLib.Base.U256 :=
fun read received =>
  if received.completed = true then
    match (motive := Option SystemRegistryFv.Outcome → EthLib.Base.U256 → EthLib.Base.U256)
      SystemRegistryFv.call received.caller received.value received.input read with
    | some outcome => outcome.store read
    | none => read
  else read
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.storageAfter

/--
info: @[expose] def SystemRegistryFv.SlotInputs : Set EthLib.Base.U256 → Set EthLib.Base.Address → Set ByteArray :=
fun keys writers =>
  {input |
    (∃ key ∈ keys,
        input = EthLib.Execution.Evm.wordBytes key ++ EthLib.Execution.Evm.wordBytes SystemRegistryFv.VALUE_DOMAIN) ∨
      ∃ writer ∈ writers,
        input =
          EthLib.Execution.Evm.wordBytes writer.toU256 ++
            EthLib.Execution.Evm.wordBytes SystemRegistryFv.AUTHORITY_DOMAIN}
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.SlotInputs

/--
info: @[expose] def SystemRegistryFv.NoCollision : Set EthLib.Base.U256 → Set EthLib.Base.Address → Prop :=
fun keys writers =>
  ∀ first ∈ SystemRegistryFv.SlotInputs keys writers,
    ∀ second ∈ SystemRegistryFv.SlotInputs keys writers,
      EthLib.Execution.Evm.keccak first = EthLib.Execution.Evm.keccak second → first = second
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.NoCollision

/--
info: structure SystemRegistryFv.Holds (keys : Set EthLib.Base.U256) (writers : Set EthLib.Base.Address)
  (read : EthLib.Base.U256 → EthLib.Base.U256) (registry : SystemRegistryFv.Registry) : Prop
number of parameters: 4
fields:
  SystemRegistryFv.Holds.values : ∀ key ∈ keys, read (SystemRegistryFv.valueSlot key) = registry.values key
  SystemRegistryFv.Holds.grants : ∀ writer ∈ writers,
      read (SystemRegistryFv.authoritySlot writer) = if registry.grants writer = true then 1 else 0
constructor:
  SystemRegistryFv.Holds.mk {keys : Set EthLib.Base.U256} {writers : Set EthLib.Base.Address}
    {read : EthLib.Base.U256 → EthLib.Base.U256} {registry : SystemRegistryFv.Registry}
    (values : ∀ key ∈ keys, read (SystemRegistryFv.valueSlot key) = registry.values key)
    (grants :
      ∀ writer ∈ writers,
        read (SystemRegistryFv.authoritySlot writer) = if registry.grants writer = true then 1 else 0) :
    SystemRegistryFv.Holds keys writers read registry
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Holds

/--
info: @[expose] def SystemRegistryFv.NamesInUse : Set EthLib.Base.U256 →
  Set EthLib.Base.Address → SystemRegistryFv.Received → Prop :=
fun keys writers received =>
  match SystemRegistryFv.decode received.input with
  | some (SystemRegistryFv.Request.setValue key value) => key ∈ keys ∧ received.caller ∈ writers
  | some (SystemRegistryFv.Request.setAuthority writer enabled) => writer ∈ writers
  | x => True
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.NamesInUse

/--
info: inductive SystemRegistryFv.Trace : EthLib.Base.Address →
  (EthLib.Base.U256 → EthLib.Base.U256) → List SystemRegistryFv.Received → (EthLib.Base.U256 → EthLib.Base.U256) → Prop
number of parameters: 1
constructors:
SystemRegistryFv.Trace.nil : ∀ {target : EthLib.Base.Address} (read : EthLib.Base.U256 → EthLib.Base.U256),
  SystemRegistryFv.Trace target read [] read
SystemRegistryFv.Trace.cons : ∀ {target : EthLib.Base.Address} {fork : EthLib.Base.Fork}
  {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
  {substate : EthLib.Execution.Evm.Substate} {Meter : Type} [inst : EthLib.Execution.Evm.GasMeter Meter]
  [inst_1 : EthLib.Execution.Evm.LawfulGasMeter Meter] {meter : Meter}
  {held : EthLib.Execution.Evm.GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm // EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ message.gas }}
  {rest : List SystemRegistryFv.Received} {last : EthLib.Base.U256 → EthLib.Base.U256},
  EthLib.Base.Fork.shapella ≤ fork →
    message.code = SystemRegistryFv.CODE →
      EthLib.Execution.Evm.precompileAddress fork message = none →
        message.calldata.size < 2 ^ 256 →
          message.currentTarget = target →
            EthLib.Execution.Evm.processMessage fork message state substate meter held = Except.ok ended →
              SystemRegistryFv.Trace target (EthLib.Execution.Blocks.SystemContract.storageOf (↑ended).state target)
                  rest last →
                SystemRegistryFv.Trace target (EthLib.Execution.Blocks.SystemContract.storageOf state target)
                  ({ caller := message.caller, value := message.value, input := message.calldata,
                      completed := (↑ended).error.isNone } ::
                    rest)
                  last
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Trace

/--
info: @[expose] def SystemRegistryFv.Deployed : EthLib.Base.Address →
  EthLib.Execution.State.TransactionState → EthLib.Execution.State.TransactionState → Prop :=
fun address state post =>
  post.getAccountCode address = Except.ok SystemRegistryFv.CODE ∧
    (∀ (slot : EthLib.Base.U256),
        EthLib.Execution.Blocks.SystemContract.storageOf post address slot = SystemRegistryFv.initialStorage slot) ∧
      ∀ (other : EthLib.Base.Address) (key : EthLib.Base.Bytes32),
        other ≠ address → post.getStorage other key = state.getStorage other key
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.Deployed

/--
info: @[expose] def SystemRegistryFv.DEPLOY_GAS : ℕ :=
61000
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.DEPLOY_GAS

/--
info: @[expose] def SystemRegistryFv.DEPLOY_EXECUTION_GAS : ℕ :=
13000
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.DEPLOY_EXECUTION_GAS

/--
info: @[expose] def SystemRegistryFv.DEPLOY_STATE_GAS : ℕ :=
EthLib.Execution.Evm.GasCosts.STORAGE_SET_STATE_GAS + SystemRegistryFv.CODE_SIZE * EthLib.Execution.Evm.GasCosts.CPSB
-/
#guard_msgs (whitespace := lax) in
#print SystemRegistryFv.DEPLOY_STATE_GAS
