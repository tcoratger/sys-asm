module

public import DepositFv.AnyMeter
public import DepositFv.Outcome
public import DepositFv.StaticCode

/-!
# GAS and a call, under any gas meter

- Each of the three calls of the code is a GAS, then a call with no value from known memory.
- Unless the run fails quietly, the message is sent as the memory says, and the frame goes on.
- The frame after the call knows its memory, apart from the output range.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {code : ByteArray}
  {message : Message fork} {pc : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {size : Nat} {facts : List (Nat × ByteArray)}

/-! ## A message and the frame that ends it -/

/-- A frame ends a message that a caller sends: the interpreter runs the message to that frame. -/
def Ends (caller : Evm fork M) (msg : Message fork) (child : Evm fork M) : Prop :=
  msg.target.isSome = true → ∃ (meter : M) (held : GasMeter.gasHeld meter ≤ msg.gas) (ended : _),
    processMessage fork msg caller.state caller.substate.child meter held = .ok ended ∧
      ended.val = child

/-- The runner of messages gives frames that end the messages, each with less gas than its bound. -/
theorem meetsOk_ends (bound : Nat) :
    MeetsOk (fun caller msg child => msg.gas < bound ∧ Ends (M := M) caller msg child)
      (processRunner (Meter := M) fork bound) := by
  refine fun caller msg lt child ran => ⟨lt, fun target => ?_⟩
  obtain ⟨address, found⟩ := Option.isSome_iff_exists.mp target
  simp only [processRunner, found] at ran
  exact ⟨_, _, child, ran, rfl⟩

/-- A message sent to an address with no precompile runs its code. -/
theorem Sent.precompileAddress_eq_none {kind : CallKind} {dest : Address}
    {calleeCode input : ByteArray} {msg : Message fork}
    (sent : Sent message kind dest calleeCode input msg)
    (free : NoPrecompileAt message dest) : precompileAddress fork msg = none := by
  unfold precompileAddress
  rw [sent.codeAddress, sent.txEnv, Option.bind_some]
  cases moved : message.txEnv.precompiles dest with
  | none => rfl
  | some address => simp [free address moved]

/-- The state that a call sends its message from: the reads of two accounts are recorded. -/
abbrev calledState (state : TransactionState) (message : Message fork) (dest : Address) :
    TransactionState :=
  (state.recordAccountRead dest).recordAccountRead message.currentTarget

/-! ## GAS -/

/-- GAS under any meter, in a run that does not fail quietly: the gas left joins the stack. -/
theorem gas_run_meter {stack : List U256} {bound : Nat} {runChild : MessageRunner fork M bound}
    {m s : Evm fork M} (hlt : pc < code.size) (hbyte : code[pc] = 0x5a)
    (known : KnownAny code message pc stack size facts state substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : ¬QuietFail s) :
    ∃ m1 left, KnownAny code message (pc + 1) (left :: stack) size facts state substate returnData
        m1 ∧
      ∃ within' : GasMeter.gasHeld m1.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild m1 within' = .ok s := by
  obtain ⟨hc, hj, hm, hpc, hst, -, -, hrun, herr, hout, hS, hss, hrd⟩ := at_asCounter.mp (known 0).1
  subst hc hpc
  rcases step_gas_cases hlt hbyte with fails | ⟨meter, -, stack', hstack, hnext⟩
  · exact absurd (failed_of_stepFails hrun fails hs) hok
  · rw [runFrame_of_step_eq_next hrun hnext] at hs
    refine ⟨{ m with pc := m.pc + 1, gas := meter, stack := stack' },
      BitVec.ofNat 256 (GasMeter.gasLeft meter), fun g => ⟨at_asCounter.mpr
        ⟨rfl, hj, hm, rfl, ?_, rfl, rfl, hrun, herr, hout, hS, hss, hrd⟩, (known 0).2⟩, _, hs⟩
    rw [hstack, hst]

/-! ## Memory after a call -/

/-- The memory of a frame after a call with an output range: grown, then the start of an output. -/
abbrev callMemory (memory output : ByteArray) (i isz o osz : U256) : ByteArray :=
  memoryWrite (memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy)
    o.toNat (output.extract 0 (min osz.toNat output.size))

/-- The memory after a call keeps the facts outside the output range, and holds the output there. -/
theorem holds_callMemory {memory output : ByteArray} {i isz o osz : U256}
    (hsize : memory.size = size) (hmod : size % 32 = 0) (hall : HoldsAll memory facts) :
    (callMemory memory output i isz o osz).size =
        size + (extendMemory size [(i, isz), (o, osz)]).expandBy ∧
      (osz ≠ 0 → o.toNat + osz.toNat ≤ (callMemory memory output i isz o osz).size) ∧
      (∀ fact ∈ facts, Apart o.toNat osz.toNat fact = true →
        Holds (callMemory memory output i isz o osz) fact.1 fact.2) ∧
      (osz ≠ 0 → osz.toNat ≤ output.size →
        Holds (callMemory memory output i isz o osz) o.toNat (output.extract 0 osz.toNat)) := by
  subst hsize
  have written : (output.extract 0 (min osz.toNat output.size)).size =
      min osz.toNat output.size := by
    simp only [ByteArray.size_extract]
    omega
  have cover : osz ≠ 0 → o.toNat + osz.toNat ≤
      (memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy).size := by
    intro hz
    have h := le_ceil32_add_expandBy memory.size [(i, isz), (o, osz)] (o, osz) (by simp) hz
    rwa [ceil32_of_mod hmod, ← size_memoryExtend] at h
  have fit : (output.extract 0 (min osz.toNat output.size)).size ≠ 0 →
      o.toNat + (output.extract 0 (min osz.toNat output.size)).size ≤
        (memoryExtend memory (extendMemory memory.size [(i, isz), (o, osz)]).expandBy).size := by
    intro hne
    have := cover fun h => hne (by rw [written, h]; simp)
    omega
  have sized := (size_memoryWrite_of_fit fit).trans (size_memoryExtend _ _)
  refine ⟨sized, fun hz => ?_, fun fact hf apart => ?_, fun hz enough => ?_⟩
  · rw [size_memoryWrite_of_fit fit]
    exact cover hz
  · have grown := (hall fact hf).memoryExtend
      (extendMemory memory.size [(i, isz), (o, osz)]).expandBy
    by_cases empty : (output.extract 0 (min osz.toNat output.size)).size = 0
    · have same : callMemory memory output i isz o osz = memoryExtend memory
          (extendMemory memory.size [(i, isz), (o, osz)]).expandBy := by
        simp [callMemory, memoryWrite, empty]
      rwa [same]
    · refine grown.memoryWrite_of_disjoint (fit empty) ?_
      simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at apart
      omega
  · have h := holds_memoryWrite (memory := memoryExtend memory
      (extendMemory memory.size [(i, isz), (o, osz)]).expandBy) (start := o.toNat)
      (value := output.extract 0 (min osz.toNat output.size))
      (by have := cover hz; omega)
    unfold callMemory
    rw [Nat.min_eq_left enough] at h ⊢
    exact h

/-! ## The call -/

/-- What a call that succeeds did, from its frame: the message that it sent, and how it ended.

The state `after`, the logs and the return data are those of the frame after the call. -/
structure Answered (kind : CallKind) (message : Message fork) (state : TransactionState)
    (substate : Substate) (dest : Address) (calleeCode input : ByteArray) (caller : Evm fork M)
    (msg : Message fork) (child : Evm fork M) (after : TransactionState) (afterLogs : Substate)
    (returned : ByteArray) : Prop where
  /-- The message is the call of the code with the input. -/
  sent : Sent message kind dest calleeCode input msg
  /-- It starts from the state of the frame, up to the records of reads. -/
  callerState : caller.state = calledState state message dest
  /-- It ends with the frame `child`. -/
  ends : Ends caller msg child
  /-- That frame has no error. -/
  ok : child.error = none
  /-- The state after the call is that of the frame. -/
  state : after = child.state
  /-- The logs of the frame join those before. -/
  logs : afterLogs.logs = substate.logs ++ child.substate.logs
  /-- The return data is its output. -/
  returned : returned = child.output

/-- CALL and STATICCALL with no value, under any meter, from a frame that knows the input.

The run goes on from a frame with the flag of the call on its stack.

A flag that is not zero says that the message ended with no error, with less gas than the bound. -/
theorem call_known_meter {kind : CallKind} {op : Op} {asked dest i isz o osz : U256}
    {address : Address} {rest : List U256} {calleeCode input : ByteArray} {bound : Nat}
    {m s : Evm fork M} (hfork : .berlin ≤ fork)
    (hkind : callKindOf op = some kind) (hcall : kind = .call ∨ kind = .staticcall)
    (hlt : pc < code.size) (hop : Op.ofByte fork code[pc] = some op)
    (haddress : toAddressMasked dest = address)
    (hinput : (i.toNat, input) ∈ facts) (hisz : input.size = isz.toNat)
    -- The address holds a code that is no delegation.
    (hcode : state.getCode (state.getAccount address).codeHash = .ok calleeCode)
    (hplain : delegatedAddress calleeCode = none)
    (known : KnownAny code message pc (asked :: dest ::
      ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest)) size facts state
        substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m within =
      .ok s)
    (hok : ¬QuietFail s) :
    ∃ (m1 : Evm fork M) (output : ByteArray) (flag : U256) (after : TransactionState)
      (afterLogs : Substate) (returned : ByteArray),
      (∀ g, At code message (pc + 1) (flag :: rest) (callMemory m.memory output i isz o osz) g
        after afterLogs returned (asCounter m1 g)) ∧
      (flag = 0 ∨ ∃ (caller : Evm fork M) (msg : Message fork) (child : Evm fork M),
        Answered kind message state substate address calleeCode input caller msg child after
          afterLogs returned ∧ output = child.output ∧ msg.gas < bound) ∧
      ∃ within' : GasMeter.gasHeld m1.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m1 within' =
          .ok s := by
  subst haddress
  obtain ⟨hc, hj, hm, hpc, hst, -, -, hrun, herr, hout, hS, hss, hrd⟩ := at_asCounter.mp (known 0).1
  have hall : HoldsAll m.memory facts := (known 0).2.2.2
  subst hc hpc hS hss
  obtain ⟨after, hcase, w, hs'⟩ := call_run_meter (meetsOk_ends bound) hfork hrun hlt hop hkind hst
    hcode hplain within hs hok
  rcases hcase with ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ |
    ⟨caller, msg, child, hsend, ⟨lt, hends⟩, a1, a2, a3, a4, a5, a6, -, a7, a8, a9, a10, a11, a12⟩
  · -- The frame is too deep: the call pushes 0.
    refine ⟨after, .empty, 0, _, _, _, fun g => at_asCounter.mpr ⟨a1, a2.trans hj, a3.trans hm, a4,
      a5, ?_, rfl, a7.trans hrun, a8.trans herr, a9.trans hout, rfl, rfl, rfl⟩, .inl rfl, w, hs'⟩
    rw [a6]
    simp [callMemory, memoryWrite]
  · refine ⟨after, child.output, _, _, _, _, fun g => at_asCounter.mpr ⟨a1, a2.trans hj,
      a3.trans hm, a4, a5, a6, rfl, a7.trans hrun, a8.trans herr, a9.trans hout, rfl, rfl, rfl⟩, ?_,
      w, hs'⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, -, s9, s10, -, -, s13, s14, s15, s16, -⟩ := hsend
    cases failed : child.error with
    | some e => exact .inl (by simp)
    | none =>
      have grown := ((hall _ hinput).memoryExtend
        (extendMemory m.memory.size [(i, isz), (o, osz)]).expandBy).2
      dsimp only at grown
      rw [hisz] at grown
      have notDelegate : kind ≠ .delegatecall := by rcases hcall with rfl | rfl <;> decide
      refine .inr ⟨caller, msg, child, ⟨⟨?_, ?_, ?_, s6, s7, s9.trans grown, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, hends, failed, ?_, ?_, a12⟩, rfl, lt⟩
      · rw [s3, ite_eq_right notDelegate, hm]
      · rw [s4, ite_eq_left hcall]
      · rw [s5, ite_eq_left hcall]
      · rw [s10, ite_eq_right notDelegate]
      · rw [s13, hm]
      · rw [s14, hm]
      · rw [s15, hm]
      · rw [s16, hm]
      · rw [s1, hm]; rfl
      · rw [a10]; simp [incorporateChild, failed]
      · rw [a11]; simp [incorporateChild, failed, s2, routeSub]

omit [GasMeter M] [LawfulGasMeter M] in
/-- The frame after a call with an output of one word knows that word, and the facts outside it.

The word is the start of the output, when the output has 32 bytes or more. -/
theorem known_word_of_callMemory {i isz o : U256} {output : ByteArray} {stack : List U256}
    {before : ByteArray} {m : Evm fork M} (hsize : before.size = size) (hmod : size % 32 = 0)
    (hall : HoldsAll before facts)
    (hat : ∀ g, At code message pc stack (callMemory before output i isz o 32#256) g state substate
      returnData (asCounter m g)) :
    ∃ word, KnownAny code message pc stack
        (size + (extendMemory size [(i, isz), (o, 32#256)]).expandBy)
        ((o.toNat, wordBytes word) :: facts.filter (Apart o.toNat 32))
        state substate returnData m ∧
      (32 ≤ output.size → wordBytes word = output.extract 0 32) := by
  obtain ⟨sized, cover, kept, written⟩ := holds_callMemory (output := output) (i := i) (isz := isz)
    (o := o) (osz := 32#256) hsize hmod hall
  have cover := cover (by decide)
  simp only [BitVec.reduceToNat] at cover written
  have memory : m.memory = callMemory before output i isz o 32#256 :=
    (at_asCounter.mp (hat 0)).2.2.2.2.2.1
  have grownMod := size_memoryExtend_mod (memory := before) (by rw [hsize]; exact hmod)
    [(i, isz), (o, 32#256)]
  rw [size_memoryExtend, hsize] at grownMod
  have read := (holds_self (callMemory before output i isz o 32#256)).read
    (offset := o.toNat) (length := 32) (by omega)
  rw [Nat.zero_add, memoryReadBytes_eq_bufferBytes (by omega),
    ← wordBytes_loadWord_eq_bufferBytes] at read
  refine ⟨loadWord (callMemory before output i isz o 32#256) o.toNat 32, fun g =>
    ⟨by rw [show (asCounter m g).memory = m.memory from rfl, memory]; exact hat g,
      by rw [show (asCounter m g).memory = m.memory from rfl, memory]; exact sized, grownMod, ?_⟩,
    fun enough => ?_⟩
  · rw [show (asCounter m g).memory = m.memory from rfl, memory]
    intro fact hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact read
    · obtain ⟨hf, apart⟩ := List.mem_filter.mp hf
      exact kept fact hf apart
  · have h := (written (by decide) enough).2
    rw [ByteArray.size_extract, Nat.min_eq_left enough, Nat.sub_zero] at h
    rw [← h]
    have := read.2
    rw [size_wordBytes] at this
    exact this.symm

/-- An account with a code that is not empty does not have the hash of the empty code. -/
theorem codeHash_ne_empty {address : Address} {calleeCode : ByteArray}
    (hcode : state.getCode (state.getAccount address).codeHash = .ok calleeCode)
    (hsize : calleeCode.size ≠ 0) : (state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
  intro empty
  rw [empty, TransactionState.getCode, ite_eq_left rfl] at hcode
  exact hsize (congrArg ByteArray.size (Except.ok.inj hcode)).symm

/-- A static call to a code sends a static message. -/
theorem Sent.staticMessage {dest : Address} {calleeCode input : ByteArray} {msg : Message fork}
    (sent : Sent message .staticcall dest calleeCode input msg)
    (hcode : state.getCode (state.getAccount dest).codeHash = .ok calleeCode) :
    StaticMessage (calledState state message dest) msg := by
  refine ⟨by rw [sent.isStatic]; rfl, by rw [sent.target]; rfl, fun size empty => size ?_,
    fun _ value => absurd sent.value value⟩
  rw [sent.currentTarget] at empty
  simp only [calledState, TransactionState.getAccount_recordAccountRead] at empty
  rw [sent.code]
  exact Decidable.byContradiction fun h => codeHash_ne_empty hcode h empty

/-- A static call that succeeds changes nothing that a contract reads, and adds no log. -/
theorem Answered.static {dest : Address} {calleeCode input returned : ByteArray}
    {caller child : Evm fork M} {msg : Message fork} {after : TransactionState}
    {afterLogs : Substate} (hfork : .paris ≤ fork)
    (hcode : state.getCode (state.getAccount dest).codeHash = .ok calleeCode)
    (answered : Answered .staticcall message state substate dest calleeCode input caller msg child
      after afterLogs returned) :
    TransactionState.ReadsAs caller.state state ∧ TransactionState.ReadsAs after state ∧
      afterLogs.logs = substate.logs := by
  obtain ⟨sent, callerState, ends, -, rfl, logs, -⟩ := answered
  obtain ⟨meter, held, ended, run, rfl⟩ := ends (by rw [sent.target]; rfl)
  have reads : TransactionState.ReadsAs caller.state state := by
    rw [callerState]
    exact ((TransactionState.ReadsAs.refl _).recordAccountRead _).recordAccountRead _
  have static := callerState ▸ sent.staticMessage hcode
  refine ⟨reads, (readsAs_processMessage_static hfork static run).trans reads, ?_⟩
  rw [logs, logs_processMessage_static hfork static run]
  exact Array.append_empty

end DepositFv
