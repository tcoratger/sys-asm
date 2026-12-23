module

public import PqRegistrationsFv.Xmss

/-!
# Liveness of the registration contracts: the parts both contracts share

- The only message of a call is the one to the verifier, and the interpreter never fails on it.
- The check of the proof of possession sends only that message.
- A call whose frame stops as the EIP says ends as the EIP says, rolled back on a revert.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)

variable {fork : Fork}

/-! ## The ends of a call -/

/-- What the EIP's add function `add` asks of the frame `ended` that ends a call, with enough gas.

- When the EIP accepts: no error, no output, the writes of the queue and the log.
- Otherwise: a revert with no output, and the state reads as at the start. -/
def AddLive (add : Option ((U256 → U256) × ByteArray)) (message : Message fork)
    (state : TransactionState) (substate : Substate) {Meter : Type} [GasMeter Meter]
    (ended : Evm fork Meter) : Prop :=
  match add with
  | some (store, data) =>
    ended.error = none ∧ ended.output = .empty ∧
      WritesStorage message.currentTarget store state ended.state ∧
      ended.substate.logs = substate.logs.push
        { address := message.currentTarget, topics := [], data := data }
  | none => ended.error = some .revert ∧ ended.output = .empty ∧
      TransactionState.ReadsAs ended.state state

/-- The value moves when the message sends it: the caller checked the balance. -/
abbrev ValueMoves (message : Message fork) (state : TransactionState) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 →
    ∃ moved, (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value = .ok moved

/-! ## The message to the verifier -/

/-- A message of the verifier code that the assumption on the verifier covers.

It has a target, moves no value, runs no precompile, and is a call of the contracts. -/
def VerifierMessage (caller : Evm fork Nat) (message : Message fork) : Prop :=
  message.code = Verifier.CODE ∧ message.target.isSome = true ∧
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
    precompileAddress fork message = none ∧
    VerifierCall message caller.state caller.substate.child

/-- The interpreter never fails on a message to the verifier.

The message has the gas of the verifier, and the verifier stops with that gas. -/
theorem processRunner_ne_error (hfork : .shapella ≤ fork) (bound : Nat) {caller : Evm fork Nat}
    {message : Message fork} (lt : message.gas < bound) (e : EvmError)
    (h : VerifierMessage caller message) :
    processRunner (Meter := Nat) fork bound caller message lt ≠ .error e := by
  obtain ⟨hcode, htarget, noValue, noPrecompile, -, hgas, pk, signed, sig, hpk, hsigned, hsig,
    hdata⟩ := h
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht]
  have hsize : message.calldata.size < 2 ^ 64 := by
    rw [hdata, size_verifyCalldata hpk hsigned hsig]
    decide
  obtain ⟨stopped, hrun, -⟩ := (LeanXmssFv.answers (state := startState fork message caller.state)
    (substate := caller.substate.child) (returnData := .empty) hfork hsize
    (verifier_gas_eq ▸ hgas)).runFrame (bound := message.gas)
    (runChild := processRunner fork message.gas)
    (at_startFrame (hcode.trans verifier_code_eq) _ _) (Nat.le_refl _)
  have hmap := processMessage_map_val (state := caller.state) noValue noPrecompile hrun
  intro herr
  rw [herr] at hmap
  cases hmap

/-! ## The check of the proof of possession -/

variable {code : ByteArray} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {o : Nat} {domain : U256} {sigAt : Nat}

/-- The check calls the verifier, which answers its verdict, and sends no other message.

The runner may fail only on the message to the verifier. -/
theorem pop_callOn {verdict : ByteArray → Bool} {pk sig : ByteArray} {m : U256}
    (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    (hpk : pk.size = 40) (hsz : sig.size = 2264)
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hgas : 3004 + 20163 ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (Verifies verdict) VerifierMessage
      (Known code message (o + 140) (callStack gas) 2592 [(0, callBytes pk m sig)] gas state
        substate returnData)
      fun evm => ∃ g ss, gas ≤ g + CALL_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 141) [1] 2624 [(0, wordBytes (verdictWord verdict pk m sig))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (verdictWord verdict pk m sig)) evm := by
  refine HoareOn.of_exists
    (R := fun (x : CallMemory pk m sig) evm =>
      Known code message (o + 140) (callStack gas) 2592 [(0, callBytes pk m sig)] gas state
        substate returnData evm ∧ evm.memory = x.1)
    (fun evm hk => ⟨⟨evm.memory, hk.2.1, hk.2.2.2 _ List.mem_cons_self⟩, hk, rfl⟩)
    fun ⟨memory, hsize, hold⟩ => ?_
  have hext : extendMemory memory.size [(0, 2596), (0, 32)] = ⟨4, 32⟩ := by
    rw [hsize]
    decide
  have hbase := callBaseCost_le fork
    (AccessKind.of (EthLib.Base.toAddressMasked
      1408972281111343184203052841954552627050088006787#256) substate.accessedAddresses)
  have hroute := callKindRoute (kind := .staticcall) (route := none)
    (asked := BitVec.ofNat 256 gas) (byte := 0xfa) (op := .staticcall)
    («to» := 1408972281111343184203052841954552627050088006787#256) (inputStart := 0)
    (inputSize := 2596) (outputStart := 0) (outputSize := 32) (memory := memory) (gas := gas)
    (state := state) (substate := substate) (callee := Verifies verdict) (rest := [])
    (returnData := returnData) (code := code) (pc := o + 140) (message := message)
    (Nat.le_trans (by decide) hfork) (h.lt (by simp [POP_BLOCK, NatCode.size_ofNat]))
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork))
    (by rw [toAddressMasked_verifier]; exact hcode) (fun _ => by decide +kernel) hdepth
    (by rw [hext]; simp only [routeCost]; omega)
  -- The message that the call sends is one to the verifier.
  have hsends : ∀ caller msg, CallSends .staticcall message memory gas state substate
      (BitVec.ofNat 256 gas) 1408972281111343184203052841954552627050088006787#256 0 (2596 : U256) 0
      (32 : U256) Verifier.CODE none caller msg → VerifierMessage caller msg := by
    rintro caller msg ⟨-, -, m1, -, -, -, mt, mca, mc, -, md, m5, m6, -, -, -, mtx⟩
    simp only [hext, toAddressMasked_verifier, routeCost, routeAddr, Nat.add_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at m1 mca md m5 hbase
    generalize callBaseCost fork _ = extra at hbase m1
    obtain ⟨hsub, -, -⟩ := callGas_bounds hfork hbase hgas
    refine ⟨mc, by simp [mt], by simp [m5], ?_, by simp [m5], by rw [m1]; exact hsub, pk,
      wordBytes m ++ zeros 8, sig, hpk, by simp [size_wordBytes], hsz,
      by rw [md]; exact calldata_of_callBytes hpk hsz hsize hold⟩
    unfold precompileAddress
    rw [mca, mtx]
    simp only [Option.bind_some]
    cases hq : message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS with
    | none => rfl
    | some address => simp [hpre address hq]
  refine (hroute.mono hsends).consequence (fun evm hp => by
    have hm : evm.memory = memory := hp.2
    rw [← hm]; exact hp.1.1) ?_
  rintro after ⟨caller, msg, child, hsend, hcallee, -, hat⟩
  have hvm := hsends caller msg hsend
  obtain ⟨s1, s2, m1, -, -, -, -, -, -, -, md, -, -, -, -, -, -⟩ := hsend
  simp only [hext, toAddressMasked_verifier, routeCost, routeState, routeSub, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at s1 s2 m1 md hat hbase
  generalize callBaseCost fork _ = extra at hbase m1 hat
  obtain ⟨-, hcost, hcs⟩ := callGas_bounds hfork hbase hgas
  obtain ⟨stopped, ⟨herr, hout, hst, hss, hsg⟩, hchild⟩ :=
    hcallee hvm.1 hvm.2.1 hvm.2.2.1 hvm.2.2.2.1 hvm.2.2.2.2
  -- The verifier stops with no error, so the frame that ends the message is its stopped frame.
  have hc : child = stopped := by
    rw [hchild]
    simp [rollbackOnError, herr]
  subst hc
  have hcd : msg.calldata = verifyCalldata pk (wordBytes m ++ zeros 8) sig := by
    rw [md]
    exact calldata_of_callBytes hpk hsz hsize hold
  rw [hcd] at hout
  -- The output range takes the 32 bytes of the word.
  have hw : (wordBytes (verdictWord verdict pk m sig)).extract 0 32 =
      wordBytes (verdictWord verdict pk m sig) := by
    rw [← size_wordBytes (verdictWord verdict pk m sig)]
    exact ByteArray.extract_zero_size
  simp only [herr, hout, Option.isNone_none, ite_true, size_wordBytes, BitVec.reduceToNat,
    Nat.min_self] at hat
  rw [hw] at hat
  -- The caller goes on with the state and the logs of the verifier, which are its own.
  have hS : (incorporateChild fork caller child).state =
      (state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
        message.currentTarget := by
    simp [incorporateChild, herr, hst, s1]
  have hL : (incorporateChild fork caller child).substate.logs = substate.logs := by
    simp [incorporateChild, herr, hss, s2, Substate.child, Substate.empty]
  rw [hS] at hat
  refine ⟨gas - ((messageCallGas fork 0 gas gas 4 extra).cost + 4) + child.gas, _, ?_, hL, ?_⟩
  · unfold CALL_COST
    omega
  · have hk := known_of_write (facts := [(0, callBytes pk m sig)])
      (ranges := [(0, 2596), (0, 32)]) (start := 0) (length := 32) (size := memory.size)
      (by decide) (size_wordBytes _) (by simp) rfl (by rw [hsize])
      (fun f hf => by rw [List.mem_singleton.mp hf]; exact hold) (by rw [hext]; exact hat)
    rw [hext, hsize] at hk
    exact hk.mono fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self

/-- The check builds the calldata, calls the verifier and reaches its jump with its error word.

The runner may fail only on the message to the verifier. -/
theorem pop_checkOn {verdict : ByteArray → Bool} (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    -- The block pushes the domain and the offset of the signature in the input.
    (hdom : pushData code o 32 = domain)
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork)
    -- The verifier holds its code, and no precompile shadows it.
    (hcode : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE)
    (hpre : ∀ address, message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The call does not exceed the depth limit.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas of the check, and the word of its gas is its gas.
    (hgas : POP_GAS ≤ gas) (hlt : gas < 2 ^ 256) :
    HoareOn fork (Verifies verdict) VerifierMessage
      (Known code message o [] 0 [] gas state substate returnData)
      fun evm => ∃ g ss, gas ≤ g + POP_COST ∧ ss.logs = substate.logs ∧
        Known code message (o + 153)
          [bitwiseOr (bitwiseXor 1#256 (popWord verdict domain message sigAt)) 0#256] 2624
          [(0, wordBytes (popWord verdict domain message sigAt))] g
          ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget) ss (wordBytes (popWord verdict domain message sigAt)) evm := by
  unfold POP_GAS at hgas
  -- The calldata, written with no message.
  refine HoareOn.seq (HoareOn.of_hoare ((pop_hash h hdom hfork (by omega)).seq
    ((pop_head h hfork (by omega)).seq (pop_sig h hsig hsigLt hfork (by omega))))) ?_
  -- The call.
  refine HoareOn.seq (pop_callOn h hfork (by simp [bufferRead_length])
    (by simp [bufferRead_length]) hcode hpre hdepth (by omega) (by omega)) ?_
  -- The answer, from each gas and substate after the call.
  refine HoareOn.of_exists
    (R := fun (x : { p : Nat × Substate // gas - 134 - 92 - 462 ≤ p.1 + CALL_COST ∧
        p.2.logs = substate.logs }) evm =>
      Known code message (o + 141) [1] 2624 [(0, wordBytes (popWord verdict domain message sigAt))]
        x.1.1 ((state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
          message.currentTarget) x.1.2 (wordBytes (popWord verdict domain message sigAt)) evm)
    (fun _ ⟨g, ss, hg, hl, hk⟩ => ⟨⟨(g, ss), hg, hl⟩, hk⟩) fun x => ?_
  have hg := x.2.1
  unfold CALL_COST VERIFIER_GAS at hg
  refine (HoareOn.of_hoare (pop_answer h hfork (by omega))).consequence (fun _ hk => hk)
    fun evm hk => ⟨x.1.1 - 28, x.1.2, ?_, x.2.2, hk⟩
  unfold POP_COST CALL_COST VERIFIER_GAS
  omega

/-! ## From the frame to the message -/

section Message

variable {message : Message fork} {state : TransactionState} {substate : Substate}

/-- A message to code ends with a frame when the run of its frame stops.

The frame that ends it is the stopped frame, rolled back on a failure. -/
theorem processMessage_of_runFrame {S : TransactionState} {ss : Substate}
    {stopped : Evm fork Nat}
    (hmap : ∀ {result : Except EvmError (Evm fork Nat)},
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = result →
      (processMessage (Meter := Nat) fork message state substate).map Subtype.val =
        result.map (rollbackOnError state))
    (hrun : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork message.gas)
      (startFrame message S ss (GasMeter.start message.gas message.reservoir))
      (Nat.le_refl _) = .ok stopped) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      ended.val = rollbackOnError state stopped := by
  have h := hmap hrun
  cases hp : processMessage (Meter := Nat) fork message state substate with
  | error e => rw [hp] at h; cases h
  | ok ended => rw [hp] at h; exact ⟨ended, rfl, Except.ok.inj h⟩

/-- A message that ends with a frame rolled back from a revert with no output reverts.

Its state reads as the state it started from. -/
theorem addLive_none_of_revert
    {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    {stopped : Evm fork Nat}
    (hrun : processMessage (Meter := Nat) fork message state substate = .ok ended)
    (hend : ended.val = rollbackOnError state stopped) (herr : stopped.error = some .revert)
    (hout : stopped.output = .empty) :
    AddLive none message state substate ended.val := by
  have hb := blockState_processMessage hrun
  rw [hend] at hb ⊢
  simp only [rollbackOnError, herr, Option.isSome_some, ite_true] at hb ⊢
  exact ⟨rfl, hout, TransactionState.readsAs_restoreTxState hb⟩

/-- A message to the code of a contract ends as the EIP's add function `add` says.

- With a value, `add` accepts none, and the code reverts with no output from any start.
- With none, the frame of the message stops as `add` says. -/
theorem addLive_of_frame {add : Option ((U256 → U256) × ByteArray)}
    -- From Paris, a message starts from the state of its caller.
    (hfork : .paris ≤ fork)
    -- The code address of the message is no precompile.
    (hself : precompileAddress fork message = none)
    -- A message with value moves it.
    (hmove : ValueMoves message state)
    -- With no value, the frame of the message stops as `add` says.
    (hzero : message.value = 0 → ∃ stopped : Evm fork Nat,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      match add with
      | some (store, data) =>
        stopped.error = none ∧ stopped.output = .empty ∧
          WritesStorage message.currentTarget store state stopped.state ∧
          stopped.substate.logs = substate.logs.push
            { address := message.currentTarget, topics := [], data := data }
      | none => Answer state none stopped)
    -- With a value, the code reverts with no output, from any state and substate.
    (hvalue : message.value ≠ 0 → add = none ∧ ∀ S ss, ∃ stopped : Evm fork Nat,
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message S ss (GasMeter.start message.gas message.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      stopped.error = some .revert ∧ stopped.output = .empty) :
    ∃ ended, processMessage (Meter := Nat) fork message state substate = .ok ended ∧
      AddLive add message state substate ended.val := by
  have hstart := startState_of_paris hfork message state
  by_cases hv : message.value = 0
  · -- No value: the frame starts from the state and the substate of the message.
    have noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) :=
      fun h => h.2 hv
    obtain ⟨stopped, hrun, hpost⟩ := hzero hv
    rw [← hstart] at hrun
    obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
      (fun h => processMessage_map_val noValue hself h) hrun
    refine ⟨ended, hpm, ?_⟩
    rcases add with _ | ⟨store, data⟩
    · exact addLive_none_of_revert hpm hend hpost.2.1 hpost.2.2
    · obtain ⟨herr, hout, hw, hl⟩ := hpost
      rw [hend, rollbackOnError_of_error_eq_none herr]
      exact ⟨herr, hout, hw, hl⟩
  · -- A value: the add function accepts none, and the code reverts.
    obtain ⟨hadd, hrev⟩ := hvalue hv
    subst hadd
    by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
    · obtain ⟨moved, hmoved⟩ := hmove transfers.1 transfers.2
      obtain ⟨stopped, hrun, herr, hout⟩ := hrev moved
        { substate with
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
      obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
        (fun h => processMessage_map_val_value transfers hmoved hself h) hrun
      exact ⟨ended, hpm, addLive_none_of_revert hpm hend herr hout⟩
    · obtain ⟨stopped, hrun, herr, hout⟩ := hrev (startState fork message state) substate
      obtain ⟨ended, hpm, hend⟩ := processMessage_of_runFrame
        (fun h => processMessage_map_val transfers hself h) hrun
      exact ⟨ended, hpm, addLive_none_of_revert hpm hend herr hout⟩

end Message

end PqRegistrationsFv
