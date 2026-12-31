module

public import DepositFv.Entry
public import DepositFv.RegistryRuns
public import EthLib.Execution.Proofs.Evm.Logic.Route
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter

/-!
# A call that forwards all its gas, to a code that answers

- An answer is assumed of the interpreter, for each message that has at least the gas of the call.
- The run of the caller uses one counter, and the interpreter runs the message under any meter.
- The caller then goes on with the flag 1, the output, and all but the gas that the answer needs.
- The registry gives such an answer, by its own proof.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (valueSlot authoritySlot callOf EndsAs Blocked GasSuffices Outcome
  Request.write)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {code : ByteArray}
  {message : Message fork} {pc gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)}

/-! ## The answer to a message -/

/-- A frame that ends a message well, and uses at most `need` gas of it. -/
structure Served (message : Message fork) (need : Nat) (output : ByteArray)
    (effect : TransactionState → Prop) (ended : Evm fork M) : Prop where
  /-- It has no error. -/
  ok : ended.error = none
  /-- It returns the output. -/
  output : ended.output = output
  /-- Its state has the effect. -/
  state : effect ended.state
  /-- It has no log. -/
  logs : ended.substate.logs = #[]
  /-- It uses at most the gas that it needs. -/
  gas : message.gas ≤ GasMeter.gasLeft ended.gas + need

/-- **The interpreter answers a message well**, with that gas or more, and with any reservoir. -/
def Serves (M : Type) [GasMeter M] [LawfulGasMeter M] (message : Message fork)
    (before : TransactionState) (substate : Substate) (need : Nat) (output : ByteArray)
    (effect : TransactionState → Prop) : Prop :=
  ∀ more, MessageCovers message more → more.gas < 2 ^ 256 →
    ∃ ended, processMessage (Meter := M) fork more before substate
        (GasMeter.start more.gas more.reservoir)
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok ended ∧
      Served more need output effect ended.val

/-- A message that the interpreter answers well: the only kind that a runner may fail on. -/
def Asked (M : Type) [GasMeter M] [LawfulGasMeter M] {N : Type} (caller : Evm fork N)
    (message : Message fork) : Prop :=
  message.target.isSome = true ∧ ∃ need output effect,
    Serves M message caller.state caller.substate.child need output effect

/-- The frame that ends a message ends it well, when the interpreter answers it well. -/
def Answering (M : Type) [GasMeter M] [LawfulGasMeter M] {N : Type} [GasMeter N]
    (caller : Evm fork N) (message : Message fork) (child : Evm fork N) : Prop :=
  message.target.isSome = true → message.gas < 2 ^ 256 → ∀ need output effect,
    Serves M message caller.state caller.substate.child need output effect →
      Served message need output effect child

/-- A message covers itself. -/
theorem messageCovers_refl (message : Message fork) : MessageCovers message message :=
  ⟨Nat.le_refl _, rfl⟩

/-- A message that covers a covering message covers the first one. -/
theorem messageCovers_trans {low middle high : Message fork} (first : MessageCovers low middle)
    (second : MessageCovers middle high) : MessageCovers low high :=
  ⟨Nat.le_trans first.1 second.1, by rw [second.2, first.2]⟩

/-- The runner of the interpreter ends well each message that the interpreter answers well. -/
theorem meetsOk_answering (bound : Nat) :
    MeetsOk (Answering M) (processRunner (Meter := M) fork bound) := by
  intro caller msg lt child ran target fits need output effect serves
  obtain ⟨address, found⟩ := Option.isSome_iff_exists.mp target
  simp only [processRunner, found] at ran
  obtain ⟨ended, run, served⟩ := serves msg (messageCovers_refl msg) fits
  have same := ran.symm.trans run
  cases same
  exact served

/-- The runner of the interpreter never fails on a message that it answers well. -/
theorem processRunner_ne_error_of_asked (bound : Nat) {caller : Evm fork M} {msg : Message fork}
    (lt : msg.gas < bound) (fits : msg.gas < 2 ^ 256) (e : EvmError) (asked : Asked M caller msg) :
    processRunner (Meter := M) fork bound caller msg lt ≠ .error e := by
  obtain ⟨target, need, output, effect, serves⟩ := asked
  obtain ⟨address, found⟩ := Option.isSome_iff_exists.mp target
  obtain ⟨ended, run, -⟩ := serves msg (messageCovers_refl msg) fits
  simp only [processRunner, found]
  intro failed
  cases failed.symm.trans run

/-! ## The call -/

/-- A call to an account pays at most 3,000 for the access, the cold price from Glamsterdam. -/
theorem callBaseCost_le_3000 (fork : Fork) (access : AccessKind) :
    callBaseCost fork access ≤ 3000 := by
  unfold callBaseCost accountAccessCost
  cases access <;> repeat' split
  all_goals decide

/-- A call that asks for all its gas passes on what is needed, and costs what it passes on. -/
private theorem callGas_bounds (hfork : .tangerineWhistle ≤ fork) {need memoryCost extra : Nat}
    (hextra : extra ≤ 3000) (hgas : need + need / 63 + 3001 + memoryCost ≤ gas) :
    need ≤ (messageCallGas fork 0 gas gas memoryCost extra).subCall ∧
      (messageCallGas fork 0 gas gas memoryCost extra).cost + memoryCost ≤ gas ∧
      (messageCallGas fork 0 gas gas memoryCost extra).cost =
        (messageCallGas fork 0 gas gas memoryCost extra).subCall + extra := by
  simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas,
    ite_eq_left (And.intro (show fork ≥ .tangerineWhistle from hfork)
      (show extra + memoryCost ≤ gas by omega)), ite_true, Nat.add_zero, and_true]
  rw [Nat.min_def]
  split <;> omega

/-- **A call that forwards all its gas to a code that answers goes on with the flag 1.** -/
theorem call_run {kind : CallKind} {op : Op} {byte : UInt8} {dest i isz o osz : U256}
    {address : Address} {rest : List U256} {calleeCode input memory output : ByteArray} {need : Nat}
    {effect : TransactionState → Prop} (hfork : .shapella ≤ fork)
    -- It is a CALL with no value or a STATICCALL.
    (hkind : (kind = .call ∧ op = .call) ∨ (kind = .staticcall ∧ op = .staticcall))
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (hop : Op.ofByte fork byte = some op)
    (haddress : toAddressMasked dest = address)
    -- Memory holds the input.
    (hinput : Holds memory i.toNat input) (hisz : input.size = isz.toNat)
    -- The address holds a code that is no delegation.
    (hcode : state.getCode (state.getAccount address).codeHash = .ok calleeCode)
    (hplain : delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the call, the growth of memory, and the 64th that the frame keeps.
    (hgas : need + need / 63 + 3001 +
      (extendMemory memory.size [(i, isz), (o, osz)]).cost ≤ gas) (hword : gas < 2 ^ 256)
    -- The interpreter answers each such message well.
    (serves : ∀ msg, Sent message kind address calleeCode input msg → need ≤ msg.gas →
      ∀ sub : Substate, sub.logs = #[] →
        Serves M msg (calledState state message address) sub need output effect) :
    HoareOn fork (Answering M) (Asked M)
      (At code message pc (BitVec.ofNat 256 gas :: dest ::
        ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest)) memory gas state
          substate returnData)
      (fun z => ∃ g after afterLogs,
        gas ≤ g + (need + 3000 + (extendMemory memory.size [(i, isz), (o, osz)]).cost) ∧
        effect after ∧ afterLogs.logs = substate.logs ∧
        At code message (pc + 1) (1 :: rest) (callMemory memory output i isz o osz) g after
          afterLogs output z) := by
  subst haddress
  have asked : (BitVec.ofNat 256 gas).toNat = gas := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword]
  have hbase := callBaseCost_le_3000 fork (AccessKind.of (toAddressMasked dest)
    substate.accessedAddresses)
  have notDelegate : kind ≠ .delegatecall := by rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have plainCall : kind = .call ∨ kind = .staticcall := hkind.imp And.left And.left
  have hnone : instruction (Meter := Nat) fork op = none := by
    rcases hkind with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact instruction_call
    · exact instruction_staticcall
  have hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind) := by
    rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact messageInstruction_call
    · exact messageInstruction_staticcall (Nat.le_trans (by decide) hfork)
  obtain ⟨enough, paid, costs⟩ := callGas_bounds (fork := fork)
    (Nat.le_trans (by decide) hfork) hbase hgas
  have held := (hinput.memoryExtend
    (extendMemory memory.size [(i, isz), (o, osz)]).expandBy).2
  rw [hisz] at held
  -- The message is one that the interpreter answers well.
  have hsends : ∀ caller msg, CallSends kind message memory gas state substate
      (BitVec.ofNat 256 gas) dest i isz o osz calleeCode none caller msg →
      caller.state = calledState state message (toAddressMasked dest) ∧
        caller.substate.logs = substate.logs ∧ msg.target.isSome = true ∧
        msg.gas = (messageCallGas fork 0 gas gas
          (extendMemory memory.size [(i, isz), (o, osz)]).cost (callBaseCost fork
            (AccessKind.of (toAddressMasked dest) substate.accessedAddresses))).subCall ∧
        Serves M msg caller.state caller.substate.child need output effect := by
    rintro caller msg ⟨s1, s2, s3, -, s5, s6, s7, s8, s9, -, s11, s12, -, s14, s15, s16, s17⟩
    rw [asked] at s3
    simp only [routeCost, Nat.add_zero] at s3
    refine ⟨s1, by rw [s2]; rfl, by rw [s7]; rfl, s3, ?_⟩
    rw [s1]
    refine serves msg ⟨?_, ?_, ?_, s8, s9, s11.trans held, ?_, s14, s15, s16, s17⟩
      (by rw [s3]; exact enough) _ rfl
    · rw [s5, ite_eq_right notDelegate]
    · rw [s6, ite_eq_left plainCall]
    · rw [s7, ite_eq_left plainCall]
    · rw [s12, ite_eq_right notDelegate]
  refine ((callKindRoute (callee := Answering M) (Nat.le_trans (by decide) hfork) hlt hbyte hop
    hnone hrun hcode (route := none) (fun _ => hplain) (fun h => by cases h) hdepth
    (by simp only [routeCost]; omega)).mono fun caller msg sends => ?_).consequence
      (fun _ h => h) ?_
  · obtain ⟨-, -, target, -, served⟩ := hsends caller msg sends
    exact ⟨target, need, output, effect, served⟩
  rintro z ⟨caller, msg, child, sends, answering, -, hat⟩
  obtain ⟨callerState, callerLogs, target, msgGas, serves'⟩ := hsends caller msg sends
  have fits : msg.gas < 2 ^ 256 := by omega
  obtain ⟨ok, out, eff, logs, left⟩ := answering target fits need output effect serves'
  have left : msg.gas ≤ child.gas + need := left
  simp only [asked, routeCost, Nat.add_zero, ok, out, Option.isNone_none, ite_true] at hat
  refine ⟨_, _, _, ?_, ?_, ?_, hat⟩
  · omega
  · simpa [incorporateChild, ok] using eff
  · simp [incorporateChild, ok, logs, callerLogs]

/-! ## Triples whose runner may fail -/

/-- A triple whose precondition names the frame that it starts from. -/
private theorem on_each {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {S : Evm fork Nat → Message fork → Prop} {P Q : Evm fork Nat → Prop}
    (each : ∀ evm, P evm → HoareOn fork callee S (· = evm) Q) : HoareOn fork callee S P Q :=
  fun bound runChild meets evm hp within => each evm hp bound runChild meets evm rfl within

/-- A triple that goes on from each frame that a first triple reaches, whose gas fits a word. -/
theorem on_seq {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {S : Evm fork Nat → Message fork → Prop} {P Q R : Evm fork Nat → Prop}
    (first : HoareOn fork callee S P Q) (fits : ∀ evm, P evm → evm.gas < 2 ^ 256)
    (each : ∀ evm, Q evm → evm.gas < 2 ^ 256 → ∃ P', P' evm ∧ HoareOn fork callee S P' R) :
    HoareOn fork callee S P R := by
  have bounded : HoareOn fork callee S P fun evm => Q evm ∧ evm.gas < 2 ^ 256 := by
    intro bound runChild meets evm hp within
    obtain ⟨after, reach, hq⟩ := first bound runChild meets evm hp within
    exact ⟨after, reach, hq.imp_left fun hq =>
      ⟨hq, Nat.lt_of_le_of_lt (reach.gasHeld_le StepBy.gasHeld_le) (fits evm hp)⟩⟩
  exact HoareOn.seq bounded (on_each fun evm ⟨hq, small⟩ =>
    let ⟨_, hp, next⟩ := each evm hq small
    next.consequence (fun _ same => same ▸ hp) fun _ h => h)

/-- The gas of a frame of a code is the gas that it names. -/
theorem at_gas {stack : List U256} {memory : ByteArray} {m : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData m) : m.gas = gas :=
  hat.2.2.2.2.2.2.1

/-- GAS pushes the gas left, from a frame that knows ranges of memory. -/
theorem gas_run {stack : List U256} (hlt : pc < code.size) (hbyte : code[pc] = 0x5a)
    (hgas : 2 ≤ gas) (hstack : stack.length < STACK_LIMIT) :
    Hoare fork (Known code message pc stack size facts gas state substate returnData)
      (Known code message (pc + 1) (BitVec.ofNat 256 (gas - 2) :: stack) size facts (gas - 2) state
        substate returnData) :=
  Known.of_at fun _ => gas_rule hlt hbyte hgas hstack

/-- A frame that knows its ranges under every counter knows them under its own. -/
theorem KnownAny.own {stack : List U256} {m : Evm fork Nat} (same : m.gas = gas)
    (known : KnownAny code message pc stack size facts state substate returnData m) :
    Known code message pc stack size facts gas state substate returnData m := by
  subst same
  exact known m.gas

/-- A frame under one counter is itself under every counter. -/
theorem at_every_counter {stack : List U256} {memory : ByteArray} {m : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData m) (g : Nat) :
    At code message pc stack memory g state substate returnData (asCounter m g) :=
  At.counter (g := gas) (gas := gas) (m := m) (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hat
    exact ⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩) g

/-! ## The messages of the registry -/

/-- The interpreter ends each accepted call of the registry as specified, within a bound of gas. -/
def RegistryRuns (M : Type) [GasMeter M] [LawfulGasMeter M] (fork : Fork) : Prop :=
  ∀ (msg : Message fork) (before : TransactionState) (sub : Substate) (need : Nat)
    (outcome : Outcome), msg.code = SystemRegistryFv.CODE → precompileAddress fork msg = none →
    msg.value = 0 → msg.calldata.size < 2 ^ 256 → callOf msg before = some outcome →
    ¬Blocked msg before → GasSuffices msg before need → need ≤ msg.gas → msg.gas < 2 ^ 256 →
    ∃ ended, processMessage (Meter := M) fork msg before sub (GasMeter.start msg.gas msg.reservoir)
        (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) = .ok ended ∧
      EndsAs (some outcome) msg before sub ended.val ∧
      msg.gas ≤ GasMeter.gasLeft ended.val.gas + need

/-- A code with a run that needs `need` gas leaves the rest of a larger gas. -/
private theorem specG_gas_left {stack : List U256} {memory : ByteArray} {pc need extra : Nat}
    {Q R : Evm fork Nat → Prop}
    (low : SpecG fork (At code message pc stack memory need state substate returnData) Q)
    (ok : ∀ z, Q z → z.error = none)
    (high : SpecG fork (At code message pc stack memory (need + extra) state substate returnData)
      R) :
    SpecG fork (At code message pc stack memory (need + extra) state substate returnData)
      fun z => R z ∧ extra ≤ z.gas := by
  intro evm hat
  obtain ⟨z, reach, stopped, hz⟩ := high evm hat
  refine ⟨z, reach, stopped, hz, ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hat
  obtain ⟨s, run, hs⟩ := low.runFrame (evm := { evm with gas := need }) (bound := need)
    (runChild := fun _ _ _ => .error .outOfGas)
    ⟨a1, a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13⟩ (Nat.le_refl _)
  have same := low_of_reaches reach stopped extra { evm with gas := need }
    (by unfold addGas; simp only [← a7]) (Nat.le_refl _) run (.inl (ok s hs))
  rw [same]
  exact Nat.le_add_left _ _

/-- The registry stops as specified, and uses at most the gas that it needs. -/
private theorem registry_spec {msg : Message fork} {before : TransactionState} {sub : Substate}
    {need : Nat} {outcome : Outcome} (hfork : .shapella ≤ fork)
    (hdata : msg.calldata.size < 2 ^ 256) (called : callOf msg before = some outcome)
    (free : ¬Blocked msg before) (gasCovers : GasSuffices msg before need) (enough : need ≤ gas) :
    SpecG fork (At SystemRegistryFv.CODE msg 0 [] .empty gas before sub .empty)
      fun z => EndsAs (some outcome) msg before sub z ∧ gas ≤ z.gas + need := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  have spec : ∀ g, GasSuffices msg before g →
      SpecG fork (At SystemRegistryFv.CODE msg 0 [] .empty g before sub .empty)
        (EndsAs (some outcome) msg before sub) := fun g hg =>
    Triple.consequence (SystemRegistryFv.runtime_run hfork hdata hg) (fun _ h => h) fun _ h =>
      h.elim (fun h => ⟨h.1, called ▸ h.2.2⟩) fun h => absurd h.2 free
  refine SpecG.consequence (specG_gas_left (spec need gasCovers) (fun _ h => h.1)
    (spec _ ⟨Nat.le_trans gasCovers.1 (Nat.le_add_right _ _),
      fun w => Nat.le_trans (gasCovers.2 w) (Nat.le_add_right _ _)⟩))
    (fun _ h => h) fun z hz => ⟨hz.1, by have := hz.2; omega⟩

/-- The interpreter with one counter ends each accepted call of the registry as specified. -/
theorem registryRuns_nat (hfork : .shapella ≤ fork) : RegistryRuns Nat fork := by
  intro msg before sub need outcome hcode hself hvalue hdata called free gasCovers enough _
  obtain ⟨stopped, run, ends, left⟩ := (registry_spec (sub := sub) hfork hdata called free
    gasCovers enough).toSpec.runFrame (bound := msg.gas)
    (runChild := processRunner fork msg.gas) (at_startFrame hcode before sub) (Nat.le_refl _)
  obtain ⟨ended, ran, same⟩ := processMessage_of_entered hself
    (entered_of_noValue (Nat.le_trans (by decide) hfork) hvalue) run ends.1
  exact ⟨ended, ran, by rw [same]; exact ends, by rw [same]; exact left⟩

/-- The interpreter with state gas ends each accepted call of the registry as specified. -/
theorem registryRuns_meter (hfork : .shapella ≤ fork) : RegistryRuns StateGasMeter fork := by
  intro msg before sub need outcome hcode hself hvalue hdata called free gasCovers enough fits
  have held : GasMeter.gasHeld (GasMeter.start (Meter := StateGasMeter) msg.gas msg.reservoir) =
    msg.gas := LawfulGasMeter.gasHeld_start _ _
  obtain ⟨stopped, run, low, ⟨ends, left⟩, meter, below, rfl⟩ :=
    SystemRegistryFv.runFrame_covered_noMessage (bound := msg.gas)
      (runChild := processRunner fork msg.gas)
      (SpecOn.of_spec (registry_spec (sub := sub) hfork hdata called free gasCovers enough).toSpec)
      (fun _ hat => hat.ready SystemRegistryFv.supportedCode_CODE (zero_boundary _))
      (fun _ h => .inl h.1.1)
      (SystemRegistryFv.covered_startFrame_from
        (meter := GasMeter.start msg.gas msg.reservoir) hcode before sub (by rw [held]; exact fits))
      (Nat.le_of_eq held)
  obtain ⟨ended, ran, same⟩ := processMessage_of_entered hself
    (entered_of_noValue (Nat.le_trans (by decide) hfork) hvalue) run ends.1
  exact ⟨ended, ran, by rw [same]; exact ends, by
    rw [same]; exact Nat.le_trans left (Nat.add_le_add_right below _)⟩

/-- A message that covers a sent message is sent too. -/
theorem Sent.covers {kind : CallKind} {dest : Address} {calleeCode input : ByteArray}
    {msg more : Message fork} (sent : Sent message kind dest calleeCode input msg)
    (covers : MessageCovers msg more) : Sent message kind dest calleeCode input more := by
  rw [covers.2]
  exact ⟨sent.1, sent.2, sent.3, sent.4, sent.5, sent.6, sent.7, sent.8, sent.9, sent.10, sent.11⟩

/-- A static call that ends with an output keeps the state and the logs. -/
theorem served_static {dest : Address} {calleeCode input output : ByteArray} {msg : Message fork}
    {sub : Substate} {need : Nat} {meter : M} {held : GasMeter.gasHeld meter ≤ msg.gas} {ended}
    (hfork : .paris ≤ fork) (sent : Sent message .staticcall dest calleeCode input msg)
    (hcode : state.getCode (state.getAccount dest).codeHash = .ok calleeCode)
    (empty : sub.logs = #[])
    (run : processMessage fork msg (calledState state message dest) sub meter held = .ok ended)
    (ok : ended.val.error = none) (returned : ended.val.output = output)
    (left : msg.gas ≤ GasMeter.gasLeft ended.val.gas + need) :
    Served msg need output (fun after => TransactionState.ReadsAs after state) ended.val :=
  ⟨ok, returned, (readsAs_processMessage_static hfork (sent.staticMessage hcode) run).trans
    (((TransactionState.ReadsAs.refl _).recordAccountRead _).recordAccountRead _),
    (logs_processMessage_static hfork (sent.staticMessage hcode) run).trans empty, left⟩

/-- **The registry answers the read of a key**, with its word, for 3,000 gas. -/
theorem serves_read (hfork : .shapella ≤ fork) (runs : RegistryRuns M fork)
    (hcode : state.getCode (state.getAccount REGISTRY_ADDRESS).codeHash = .ok SystemRegistryFv.CODE)
    (free : NoPrecompileAt message REGISTRY_ADDRESS) {key : U256} {msg : Message fork}
    (sent : Sent message .staticcall REGISTRY_ADDRESS SystemRegistryFv.CODE (readInput key) msg)
    (enough : 3000 ≤ msg.gas) {sub : Substate} (empty : sub.logs = #[]) :
    Serves M msg (calledState state message REGISTRY_ADDRESS) sub 3000
      (wordBytes (storageOf state REGISTRY_ADDRESS (valueSlot key)))
      fun after => TransactionState.ReadsAs after state := by
  intro more covers fits
  replace sent := sent.covers covers
  have called : callOf more (calledState state message REGISTRY_ADDRESS) =
      some ⟨none, wordBytes (storageOf state REGISTRY_ADDRESS (valueSlot key))⟩ := by
    rw [callOf, sent.value, sent.calldata, sent.currentTarget, SystemRegistryFv.call,
      decode_readInput]
    rfl
  have noWrite : ¬SystemRegistryFv.Writes more (calledState state message REGISTRY_ADDRESS) := by
    rintro ⟨outcome, h, writes⟩
    rw [called] at h
    cases h
    cases writes
  obtain ⟨ended, run, ends, left⟩ := runs more _ sub 3000 _ sent.code
    (sent.precompileAddress_eq_none free) sent.value (by rw [sent.calldata, size_readInput]; decide)
    called (fun blocked => noWrite blocked.2) ⟨Nat.le_refl _, fun w => absurd w noWrite⟩
    (Nat.le_trans enough covers.1) fits
  exact ⟨ended, run, served_static (Nat.le_trans (by decide) hfork) sent hcode empty run ends.1
    ends.2.1 left⟩

/-- The gas that the registry needs for a write. -/
def writeGas (fork : Fork) : Nat := 25000 * storageGasScale fork + 3000

/-- **The registry answers the write of a word by an enabled writer**, and sets the word. -/
theorem serves_write (runs : RegistryRuns M fork)
    (hcode : state.getCode (state.getAccount REGISTRY_ADDRESS).codeHash = .ok SystemRegistryFv.CODE)
    (free : NoPrecompileAt message REGISTRY_ADDRESS) (notStatic : message.isStatic = false)
    (granted : storageOf state REGISTRY_ADDRESS (authoritySlot message.currentTarget) = 1)
    {key word : U256} {msg : Message fork}
    (sent : Sent message .call REGISTRY_ADDRESS SystemRegistryFv.CODE (writeInput key word) msg)
    (enough : writeGas fork ≤ msg.gas) {sub : Substate} (empty : sub.logs = #[]) :
    Serves M msg (calledState state message REGISTRY_ADDRESS) sub (writeGas fork) .empty
      fun after => WritesStorage REGISTRY_ADDRESS
        (setSlot (storageOf state REGISTRY_ADDRESS) (valueSlot key) word) state after := by
  intro more covers fits
  replace sent := sent.covers covers
  have called : callOf more (calledState state message REGISTRY_ADDRESS) =
      some ⟨some (valueSlot key, word), .empty⟩ := by
    have same : storageOf (calledState state message REGISTRY_ADDRESS) REGISTRY_ADDRESS =
      storageOf state REGISTRY_ADDRESS := rfl
    rw [callOf, sent.value, sent.calldata, sent.currentTarget, sent.caller, SystemRegistryFv.call,
      decode_writeInput, same]
    simp [Request.write, SystemRegistryFv.Request.output, granted]
  have unblocked : ¬Blocked more (calledState state message REGISTRY_ADDRESS) := by
    rintro ⟨static | missing, -⟩
    · rw [sent.isStatic, notStatic] at static
      cases static
    · rw [sent.currentTarget] at missing
      refine codeHash_ne_empty hcode
        (by rw [SystemRegistryFv.CODE, NatCode.size_ofNat]; decide) ?_
      have missing : state.getAccountOptional REGISTRY_ADDRESS = none := missing
      rw [TransactionState.getAccount, missing]
      rfl
  obtain ⟨ended, run, ends, left⟩ := runs more _ sub (writeGas fork) _ sent.code
    (sent.precompileAddress_eq_none free) sent.value
    (by rw [sent.calldata, size_writeInput]; decide) called unblocked
    ⟨Nat.le_add_left _ _, fun _ => Nat.le_refl _⟩ (Nat.le_trans enough covers.1) fits
  have writes := ends.2.2.1
  rw [sent.currentTarget] at writes
  exact ⟨ended, run, ends.1, ends.2.1, writes, ends.2.2.2.1.trans empty, left⟩

end DepositFv
