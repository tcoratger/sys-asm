module

public import PqRegistrationsFv.ProofOfPossessionAnyGas
public import PqRegistrationsFv.AnyMeter

/-!
# GAS and the call to the verifier, under any gas meter

- GAS pushes the gas left of the meter, and the call runs on the frame itself.
- The frame after the call knows the word at 0, as a counter of any gas.
- When the error word is zero, the verdict accepts the calldata and the call wrote nothing.
- With one counter of gas, the same holds, as a special case.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts (OPCODE_GAS)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {code : ByteArray}
  {message : Message fork} {gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {o : Nat}

/-! ## GAS and the call to any code -/

/-- GAS, under any meter, in a run with no error: the run goes on from the call.

The meter pays for GAS, and the stack gains the gas left after it. -/
theorem pop_gas_meter (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    {facts : List (Nat × ByteArray)} {bound : Nat} {runChild : MessageRunner fork M bound}
    {m s : Evm fork M}
    (hk : KnownAny code message (o + 139) preCallStack 2592 facts state substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : s.error = none) :
    ∃ m1, GasMeter.charge m.gas OPCODE_GAS = .ok m1.gas ∧
      (∀ g, At code message (o + 140)
        (BitVec.ofNat 256 (GasMeter.gasLeft m1.gas) :: preCallStack) m.memory g state substate
        returnData (asCounter m1 g)) ∧
      ∃ within' : GasMeter.gasHeld m1.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild m1 within' = .ok s := by
  obtain ⟨hc, hj, hm, hpc, hst, -, -, hrun, herr, hout, hS, hss, hrd⟩ := at_asCounter.mp (hk 0).1
  have hlt : m.pc < m.code.size := by
    rw [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  have hbyte : m.code[m.pc] = 0x5a := by
    simp only [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  rcases step_gas_cases hlt hbyte with fails | ⟨meter, hch, stack, hstack, hnext⟩
  · -- GAS fails.
    exact absurd hok (error_ne_none_of_stepFails hrun fails hs)
  · rw [runFrame_of_step_eq_next hrun hnext] at hs
    refine ⟨{ m with pc := m.pc + 1, gas := meter, stack }, hch, fun g => at_asCounter.mpr
      ⟨hc, hj, hm, by rw [hpc], ?_, rfl, rfl, hrun, herr, hout, hS, hss, hrd⟩, _, hs⟩
    rw [hstack, hst]

/-- GAS, then the call to the verifier address, whatever its code, under any meter.

In a run with no error, the run goes on from a frame after the call that knows the word at 0. -/
theorem pop_call_any_meter (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    (hfork : .shapella ≤ fork) {facts : List (Nat × ByteArray)} {bound : Nat}
    {runChild : MessageRunner fork M bound} {m s : Evm fork M}
    (hk : KnownAny code message (o + 139) preCallStack 2592 facts state substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : s.error = none) :
    ∃ m2, (∃ f w S' ss' rd',
        KnownAny code message (o + 141) [f] 2624 [(0, wordBytes w)] S' ss' rd' m2) ∧
      ∃ within' : GasMeter.gasHeld m2.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild m2 within' = .ok s := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hsize : m.memory.size = 2592 := (hk 0).2.1
  obtain ⟨m1, -, hat1, w1, hs1⟩ := pop_gas_meter h hk within hs hok
  obtain ⟨hc, hj, hm, hpc, hst, hmem, -, hrun, herr, hout, -, -, -⟩ := at_asCounter.mp (hat1 0)
  have hlt : m1.pc < m1.code.size := by
    rw [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  have hbyte : m1.code[m1.pc] = 0xfa := by
    simp only [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  obtain ⟨after, ⟨a1, a2, a3, a4, a5, a6, a7, ⟨f, a8⟩, a9⟩, w2, hs2⟩ :=
    staticcall_run_any_meter hberlin hrun hlt hbyte hst w1 hs1 hok
  have hext : extendMemory m1.memory.size [((0 : U256), 2596#256), (0, 32#256)] = ⟨4, 32⟩ := by
    rw [hmem]
    exact extendMemory_call hsize
  have hsize' : after.memory.size = 2624 := by
    rw [hext, hmem] at a9
    rcases a9 with ha | ⟨out, ha⟩
    · rw [ha, size_memoryExtend, hsize]
      rfl
    · rw [ha]
      exact size_callMemory hsize out
  obtain ⟨w, hw⟩ := known_word (at_asCounter.mpr ⟨a1.trans hc, a2.trans hj, a3.trans hm,
    by rw [a4, hpc], a8, rfl, (rfl : 0 = 0), a5.trans hrun, a6.trans herr, a7.trans hout, rfl, rfl,
    rfl⟩) hsize'
  exact ⟨after, ⟨f, w, _, _, _, KnownAny.of_counter hw⟩, w2, hs2⟩

/-! ## The call to the verifier -/

/-- The assumption on the frames that end the messages to the verifier address, under any meter.

The verifier code answers when its verdict is sound, and no code ends with no error and no output.
-/
def VerifierCallee (fork : Fork) {Meter : Type} [GasMeter Meter] (caller : Evm fork Meter)
    (msg : Message fork) (child : Evm fork Meter) : Prop :=
  (∀ verdict, VerifierSound fork verdict → VerifiesAny verdict caller msg child) ∧
    NoCodeSucceeds caller msg child

/-- The runner of messages meets that assumption, under any lawful meter. -/
theorem meetsOk_verifierCallee (hfork : .shapella ≤ fork) (bound : Nat) :
    MeetsOk (VerifierCallee fork) (processRunner (Meter := M) fork bound) :=
  fun caller msg lt child hr =>
    ⟨fun _ hV => (meets_verifiesAny hfork hV bound).meetsOk caller msg lt child hr,
      (meets_process_noCode fork bound).meetsOk caller msg lt child hr⟩

/-- GAS, then the call to the verifier, which holds the verifier code or no code, under any meter.

In a run with no error, the run goes on from a frame after the call that knows the word at 0.
When its error word is zero, the verdict accepts the calldata, and the call wrote nothing. -/
theorem pop_call_verifier_meter {verdict effective : ByteArray → Bool} {pk sig : ByteArray}
    {mw : U256} (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    (hpk : pk.size = 40) (hsz : sig.size = 2264)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    {bound : Nat} {m s : Evm fork M}
    (hk : KnownAny code message (o + 139) preCallStack 2592 [(0, callBytes pk mw sig)] state
      substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m within =
      .ok s)
    (hok : s.error = none) :
    ∃ m2 f w S' ss' rd',
      KnownAny code message (o + 141) [f] 2624 [(0, wordBytes w)] S' ss' rd' m2 ∧
      (errWord f rd' w = 0 →
        effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) = true ∧
          S' = (state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget ∧ ss'.logs = substate.logs) ∧
      ∃ within' : GasMeter.gasHeld m2.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m2 within' =
          .ok s := by
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  have hsize : m.memory.size = 2592 := (hk 0).2.1
  have hfacts := (hk 0).2.2.2
  obtain ⟨m1, -, hat1, w1, hs1⟩ := pop_gas_meter h hk within hs hok
  obtain ⟨hc, hj, hm, hpc, hst, hmem, -, hrun, herr, hout, hS, hss, -⟩ :=
    at_asCounter.mp (hat1 0)
  have hlt : m1.pc < m1.code.size := by
    rw [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  have hbyte : m1.code[m1.pc] = 0xfa := by
    simp only [hc, hpc]
    evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  -- The verifier address holds the verifier code or no code, and delegates to none.
  obtain ⟨c, hcd, hroute, hcase⟩ : ∃ c, m1.state.getCode (m1.state.getAccount (toAddressMasked
        1408972281111343184203052841954552627050088006787#256)).codeHash = .ok c ∧
      Routes fork m1.state c none ∧
      ((c = Verifier.CODE ∧ effective = verdict ∧ VerifierSound fork verdict) ∨
        (c = .empty ∧ effective = fun _ => false)) := by
    rw [hS, toAddressMasked_verifier]
    rcases hver with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, h1, fun _ => by decide +kernel, .inl ⟨rfl, h2, hV h1⟩⟩
    · exact ⟨_, h1, fun _ => by decide +kernel, .inr ⟨rfl, h2⟩⟩
  obtain ⟨after, hcase2, w2, hs2⟩ := staticcall_run_meter (meetsOk_verifierCallee hfork bound)
    hberlin hrun hlt hbyte hst hcd hroute w1 hs1 hok
  have hext : extendMemory m1.memory.size [((0 : U256), 2596#256), (0, 32#256)] = ⟨4, 32⟩ := by
    rw [hmem]
    exact extendMemory_call hsize
  rcases hcase2 with ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ |
    ⟨caller, msg, child, hsend, ⟨hva, hnc⟩, a1, a2, a3, a4, a5, a6, -, a7, a8, a9, a10, a11, a12⟩
  · -- Too deep: the call pushes 0.
    rw [hext, hmem] at a6
    obtain ⟨w, hw⟩ := known_word (at_asCounter.mpr ⟨a1.trans hc, a2.trans hj, a3.trans hm,
      by rw [a4, hpc], a5, rfl, (rfl : 0 = 0), a7.trans hrun, a8.trans herr, a9.trans hout, rfl,
      rfl, rfl⟩) (by rw [a6, size_memoryExtend, hsize]; rfl)
    exact ⟨after, 0, w, _, _, _, KnownAny.of_counter hw, fun he => absurd he errWord_zero_ne,
      w2, hs2⟩
  -- The message runs the code at the verifier address, which is no precompile.
  obtain ⟨s1, s2, -, -, mt, mca, mc, -, md, mv, -, -, -, -, -, mtx, -⟩ := hsend
  simp only [routeState, routeSub, routeCode, routeAddr, toAddressMasked_verifier, hS, hss,
    hm] at s1 s2 mca mc mtx
  rw [hext, hmem] at md a6
  have hcd' : msg.calldata = verifyCalldata pk (wordBytes mw ++ zeros 8) sig := by
    rw [md]
    exact calldata_of_callBytes hpk hsz hsize (hfacts _ List.mem_cons_self)
  have hp : precompileAddress fork msg = none := by
    unfold precompileAddress
    rw [mca, mtx]
    simp only [Option.bind_some]
    cases hq : message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS with
    | none => rfl
    | some address => simp [hpre address hq]
  have htarget : msg.target.isSome = true := by rw [mt]; rfl
  have hv : msg.value = 0 := by rw [mv]; rfl
  -- The frame after the call, with the word that memory holds at 0.
  have hat : At code message (o + 141) [if child.error.isNone then 1 else 0] after.memory 0
      after.state after.substate after.returnData (asCounter after 0) :=
    at_asCounter.mpr ⟨a1.trans hc, a2.trans hj, a3.trans hm, by rw [a4, hpc], a5, rfl, rfl,
      a7.trans hrun, a8.trans herr, a9.trans hout, rfl, rfl, rfl⟩
  cases herr' : child.error with
  | some e =>
    -- The message fails: the call pushes 0.
    simp only [herr', Option.isNone_some, Bool.false_eq_true, ite_false] at hat
    obtain ⟨w, hw⟩ := known_word hat (by rw [a6]; exact size_callMemory hsize _)
    exact ⟨after, 0, w, _, _, _, KnownAny.of_counter hw, fun he => absurd he errWord_zero_ne,
      w2, hs2⟩
  | none =>
  simp only [herr', Option.isNone_none, ite_true] at hat
  rcases hcase with ⟨rfl, rfl, hVs⟩ | ⟨rfl, rfl⟩
  · -- The verifier code answers its verdict, and keeps the state and the logs.
    obtain ⟨hout', hst', hss'⟩ := hva _ hVs mc htarget (by simp [hv]) hp
      ⟨hv, pk, wordBytes mw ++ zeros 8, sig, hpk, by simp [size_wordBytes], hsz, hcd'⟩ herr'
    rw [hcd'] at hout'
    simp only [hout', size_wordBytes, BitVec.reduceToNat, Nat.min_self] at a6 a12
    generalize hans : answerWord effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) = ans
      at a6 a12
    have hw : (wordBytes ans).extract 0 32 = wordBytes ans := by
      rw [← size_wordBytes ans]
      exact ByteArray.extract_zero_size
    rw [hw] at a6
    have hfit : 0 + (wordBytes ans).size ≤ (memoryExtend m.memory 32).size := by
      rw [size_wordBytes, size_memoryExtend, hsize]
      decide
    refine ⟨after, 1, ans, _, _, _, KnownAny.of_counter (g := 0) ⟨hat, by
        show after.memory.size = 2624
        rw [a6, size_memoryWrite hfit, size_memoryExtend, hsize], by decide, fun fact hf => by
        rw [List.mem_singleton.mp hf]
        show Holds after.memory _ _
        rw [a6]
        exact holds_memoryWrite hfit⟩, fun he => ⟨?_, ?_, ?_⟩, w2, hs2⟩
    · rw [a12, ← hans] at he
      revert he
      unfold answerWord
      cases effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) <;> decide
    · rw [a10]
      simp [incorporateChild, herr', hst', s1]
    · rw [a11]
      simp [incorporateChild, herr', hss', s2, Substate.child, Substate.empty]
  · -- No code returns no data.
    obtain ⟨-, hout'⟩ := hnc mc htarget hp
    obtain ⟨w, hw⟩ := known_word hat (by rw [a6]; exact size_callMemory hsize _)
    refine ⟨after, _, w, _, _, _, KnownAny.of_counter hw, fun he => absurd he ?_, w2, hs2⟩
    rw [a12, hout']
    exact errWord_empty_ne

/-! ## With one counter of gas -/

/-- GAS, then the call to the verifier address, whatever its code, in a run with no error.

The run goes on from a frame after the call that knows the word at 0. -/
theorem pop_call_any (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    {facts : List (Nat × ByteArray)} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {m s : Evm fork Nat}
    (hk : Known code message (o + 139) preCallStack 2592 facts gas state substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : s.error = none) :
    ∃ m2, (∃ f w g' S' ss' rd',
        Known code message (o + 141) [f] 2624 [(0, wordBytes w)] g' S' ss' rd' m2) ∧
      ∃ within' : GasMeter.gasHeld m2.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild m2 within' = .ok s := by
  obtain ⟨m2, ⟨f, w, S', ss', rd', hk2⟩, w2, hs2⟩ :=
    pop_call_any_meter h hfork (Known.any hk) within hs hok
  exact ⟨m2, ⟨f, w, _, S', ss', rd', hk2.nat⟩, w2, hs2⟩

/-- GAS, then the call to the verifier, which holds the verifier code or no code.

In a run with no error, the run goes on from a frame after the call that knows the word at 0.
When its error word is zero, the verdict accepts the calldata, and the call wrote nothing. -/
theorem pop_call_verifier {verdict effective : ByteArray → Bool} {pk sig : ByteArray} {mw : U256}
    (h : Relocated code o POP_BLOCK POP_FIXED 0 0) (hfork : .shapella ≤ fork)
    (hpk : pk.size = 40) (hsz : sig.size = 2264)
    (hver : VerifierAt state verdict effective)
    (hV : state.getCode (state.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash =
      .ok Verifier.CODE → VerifierSound fork verdict)
    (hpre : NoPrecompileAtVerifier message)
    {bound : Nat} {m s : Evm fork Nat}
    (hk : Known code message (o + 139) preCallStack 2592 [(0, callBytes pk mw sig)] gas state
      substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m within =
      .ok s)
    (hok : s.error = none) :
    ∃ m2 f w g' S' ss' rd',
      Known code message (o + 141) [f] 2624 [(0, wordBytes w)] g' S' ss' rd' m2 ∧
      (errWord f rd' w = 0 →
        effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) = true ∧
          S' = (state.recordAccountRead LEANXMSS_VERIFIER_ADDRESS).recordAccountRead
            message.currentTarget ∧ ss'.logs = substate.logs) ∧
      ∃ within' : GasMeter.gasHeld m2.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) m2 within' =
          .ok s := by
  obtain ⟨m2, f, w, S', ss', rd', hk2, hgood, w2, hs2⟩ :=
    pop_call_verifier_meter h hfork hpk hsz hver hV hpre (Known.any hk) within hs hok
  exact ⟨m2, f, w, _, S', ss', rd', hk2.nat, hgood, w2, hs2⟩

end PqRegistrationsFv
