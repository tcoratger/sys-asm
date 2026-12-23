module

public import PqRegistrationsFv.KnownG
public import PqRegistrationsFv.VerifierAnyGas
public import PqRegistrationsFv.AnyGas

/-!
# The check of the proof of possession, with any gas

- Up to GAS, the block of the check steps monotone in gas, so a run with less gas follows it.
- GAS and the call to the verifier are run on the frame itself, whatever its gas.
- After the call, the block steps monotone in gas again, to its error word.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address byteAtOrZero toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}
  {o : Nat} {domain : U256} {sigAt : Nat}

/-! ## Up to GAS -/

/-- The check hashes its message and stores the hash, for 134 gas. -/
theorem pop_hashG (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    (hdom : pushData code o 32 = domain) (hfork : .shapella ≤ fork) (hgas : 134 ≤ gas) :
    HoareG fork (Known code message o [] 0 [] gas state substate returnData)
      (Known code message (o + 52) [] 288
        [(228, wordBytes (popHash domain message)), (160, zeros 68), (260, zeros 28)]
        (gas - 134) state substate returnData) := by
  iterate 14 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED, hdom]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk.mono (by simp)

/-- The check writes the selector, the offsets, the key and the lengths, for 92 gas. -/
theorem pop_headG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hfork : .shapella ≤ fork) (hgas : 92 ≤ gas) :
    HoareG fork (Known code message (o + 52) [] 288
        [(228, wordBytes m), (160, zeros 68), (260, zeros 28)] gas state substate returnData)
      (Known code message (o + 102) [] 352 (headFacts message m) (gas - 92) state substate
        returnData) := by
  iterate 26 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-- The stack of the call to the verifier before GAS: the address, then the ranges. -/
abbrev preCallStack : List U256 :=
  [1408972281111343184203052841954552627050088006787#256, 0, 2596#256, 0, 32#256]

/-- The check copies the signature and pushes the operands of the call up to GAS, for 460 gas. -/
theorem pop_sigG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {m : U256}
    (hsig : pushData code (o + 105) 1 = BitVec.ofNat 256 sigAt) (hsigLt : sigAt < 256)
    (hfork : .shapella ≤ fork) (hgas : 460 ≤ gas) :
    HoareG fork (Known code message (o + 102) [] 352 (headFacts message m) gas state substate
        returnData)
      (Known code message (o + 139) preCallStack 2592
        [(0, callBytes (popKey message) m (popSig message sigAt))] (gas - 460) state substate
        returnData) := by
  iterate 3 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED, hsig]
  pop_growG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  iterate 5 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Triple.of_imp fun evm hk => ?_
  exact (hk.readFacts (start := 0) (length := 2592) (by pop_read)).mono fun f hf => by
    rw [List.mem_singleton.mp hf]
    exact List.mem_cons_self

/-! ## After the call -/

/-- The error word of the check, from the flag of the call, the return data and the word read. -/
abbrev errWord (f : U256) (returned : ByteArray) (w : U256) : U256 :=
  bitwiseOr (bitwiseXor 1#256 w)
    (bitwiseOr (bitwiseXor 32#256 (BitVec.ofNat 256 returned.size)) (isZero f))

/-- The check turns the flag, the return data and the word at 0 into its error word, for 28 gas. -/
theorem pop_answerG (h : Relocated code o POP_BLOCK POP_FIXED 0 0) {f w : U256}
    (hfork : .shapella ≤ fork) (hgas : 28 ≤ gas) :
    HoareG fork (Known code message (o + 141) [f] 2624 [(0, wordBytes w)] gas state substate
        returnData)
      (Known code message (o + 153) [errWord f returnData w] 2624
        [(0, wordBytes w)] (gas - 28) state substate returnData) := by
  pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  refine Triple.seq (Known.of_atG fun _ => returndatasizeG (Nat.le_trans (by decide) hfork)
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) (by omega)
    (by simp [STACK_LIMIT])) ?_
  simp only [Nat.add_assoc, Nat.reduceAdd]
  iterate 8 pop_stepG h [POP_BLOCK, POP_NUMBER, POP_FIXED]
  exact Triple.of_imp fun _ hk => hk

/-! ## GAS and the call, on the frame itself -/

/-- A run with no error of a frame whose triple ends with an error is impossible. -/
theorem error_of_spec {P : Evm fork Nat → Prop} {bound : Nat}
    {runChild : MessageRunner fork Nat bound}
    (hspec : Spec fork P fun z => z.error ≠ none) {evm s : Evm fork Nat} (hp : P evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    s.error ≠ none := by
  obtain ⟨after, ⟨hstop, herr⟩, _, hrun⟩ := Hoare.runFrame_of_ok hspec hp within hs
  rw [runFrame_of_running_eq_false hstop] at hrun
  cases hrun
  exact herr

/-- A frame of 2,624 bytes of memory knows the word at 0. -/
theorem known_word {evm : Evm fork Nat} {pc : Nat} {stack : List U256} {M : ByteArray}
    {g : Nat} {S : TransactionState} {ss : Substate} {rd : ByteArray}
    (hat : At code message pc stack M g S ss rd evm) (hsize : M.size = 2624) :
    ∃ w, Known code message pc stack 2624 [(0, wordBytes w)] g S ss rd evm := by
  have hm : evm.memory = M := hat.2.2.2.2.2.1
  refine ⟨loadWord M 0 32, by rw [hm]; exact hat, by rw [hm, hsize], by decide, ?_⟩
  intro fact hf
  rw [List.mem_singleton.mp hf, hm]
  exact ⟨by rw [size_wordBytes, hsize]; simp, by
    rw [size_wordBytes, wordBytes_loadWord (by rw [hsize]; decide)]⟩

/-- The memory of the call grows from 2,592 bytes by one word. -/
theorem extendMemory_call {memory : ByteArray} (hsize : memory.size = 2592) :
    extendMemory memory.size [((0 : U256), 2596#256), (0, 32#256)] = ⟨4, 32⟩ := by
  rw [hsize]
  decide

/-- The memory after the call: grown by a word, then the start of an output written at 0. -/
theorem size_callMemory {memory : ByteArray} (hsize : memory.size = 2592) (out : ByteArray) :
    (memoryWrite (memoryExtend memory 32) 0 (out.extract 0 (min 32 out.size))).size = 2624 := by
  rw [size_memoryWrite] <;> rw [size_memoryExtend, hsize]
  simp only [ByteArray.size_extract]
  omega

/-- GAS, in a run with no error: the run goes on from the call with the gas left on the stack. -/
theorem pop_gas (h : Relocated code o POP_BLOCK POP_FIXED 0 0)
    {facts : List (Nat × ByteArray)} {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {m s : Evm fork Nat}
    (hk : Known code message (o + 139) preCallStack 2592 facts gas state substate returnData m)
    (within : GasMeter.gasHeld m.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild m within = .ok s)
    (hok : s.error = none) :
    ∃ m1, At code message (o + 140) (BitVec.ofNat 256 (gas - 2) :: preCallStack) m.memory
        (gas - 2) state substate returnData m1 ∧
      ∃ within' : GasMeter.gasHeld m1.gas ≤ bound,
        runFrame (step fork) (step_decreases fork) bound runChild m1 within' = .ok s := by
  by_cases hg : gas < 2
  · -- GAS fails.
    exact absurd hok (error_of_spec (Spec.consequence (gas_short (op := .gas)
      (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
      (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) rfl (.controlFlow rfl) hg)
        (fun _ h => h) fun _ ⟨_, _, hf⟩ => by rw [hf.2.1]; simp) hk.1 within hs)
  obtain ⟨m1, hm1, within1, hs1⟩ := Hoare.runFrame_of_ok (gas_rule
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) (by omega) (by simp [STACK_LIMIT]))
    hk.1 within hs
  exact ⟨m1, hm1, within1, hs1⟩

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
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨m1, hm1, within1, hs1⟩ := pop_gas h hk within hs hok
  obtain ⟨after, f, M, g', S', ss', rd', hafter, hM, within', hrun⟩ :=
    staticcall_run_any (pc := o + 140) hberlin
      (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
      (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) hm1 within1 hs1 hok
  have hext := extendMemory_call (memory := m.memory) hk.2.1
  have hsize : M.size = 2624 := by
    rcases hM with rfl | ⟨out, rfl⟩
    · rw [hext, size_memoryExtend, hk.2.1]
      rfl
    · rw [hext]
      exact size_callMemory hk.2.1 out
  obtain ⟨w, hw⟩ := known_word hafter hsize
  exact ⟨after, ⟨f, w, g', S', ss', rd', hw⟩, within', hrun⟩

/-- The error word is zero exactly when its three parts are. -/
theorem errWord_eq_zero {f w : U256} {returned : ByteArray} :
    errWord f returned w = 0 ↔ bitwiseXor 1#256 w = 0 ∧
      bitwiseXor 32#256 (BitVec.ofNat 256 returned.size) = 0 ∧ isZero f = 0 := by
  show _ ||| (_ ||| _) = 0#256 ↔ _ = 0#256 ∧ _ = 0#256 ∧ _ = 0#256
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]

/-- A failed call pushes 0, and the error word is not zero. -/
theorem errWord_zero_ne {w : U256} {returned : ByteArray} : errWord 0 returned w ≠ 0 :=
  fun h => absurd (errWord_eq_zero.mp h).2.2 (by decide)

/-- A call that returns no data gives an error word that is not zero. -/
theorem errWord_empty_ne {f w : U256} : errWord f .empty w ≠ 0 :=
  fun h => absurd (errWord_eq_zero.mp h).2.1 (by decide)

/-- The assumption on the frames that end the messages to the verifier address.

The verifier code answers when its verdict is sound, and no code ends with no error and no output.
-/
def VerifierCallee (fork : Fork) (caller : Evm fork Nat) (msg : Message fork)
    (child : Evm fork Nat) : Prop :=
  (∀ verdict, VerifierSound fork verdict → VerifiesAny verdict caller msg child) ∧
    NoCodeSucceeds caller msg child

/-- The runner of messages meets that assumption. -/
theorem meetsOk_verifierCallee (hfork : .shapella ≤ fork) (bound : Nat) :
    MeetsOk (VerifierCallee fork) (processRunner (Meter := Nat) fork bound) :=
  fun caller msg lt child hr =>
    ⟨fun _ hV => (meets_verifiesAny hfork hV bound).meetsOk caller msg lt child hr,
      (meets_process_noCode fork bound).meetsOk caller msg lt child hr⟩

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
  have hberlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨m1, hm1, within1, hs1⟩ := pop_gas h hk within hs hok
  -- The verifier address holds the verifier code or no code, and delegates to none.
  obtain ⟨c, hc, hroute, hcase⟩ : ∃ c, state.getCode (state.getAccount (toAddressMasked
        1408972281111343184203052841954552627050088006787#256)).codeHash = .ok c ∧
      Routes fork state c none ∧
      ((c = Verifier.CODE ∧ effective = verdict ∧ VerifierSound fork verdict) ∨
        (c = .empty ∧ effective = fun _ => false)) := by
    rw [toAddressMasked_verifier]
    rcases hver with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, h1, fun _ => by decide +kernel, .inl ⟨rfl, h2, hV h1⟩⟩
    · exact ⟨_, h1, fun _ => by decide +kernel, .inr ⟨rfl, h2⟩⟩
  obtain ⟨after, hcase2, within', hrun⟩ := staticcall_run (meetsOk_verifierCallee hfork bound)
    (pc := o + 140) hberlin (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED])
    (by evm_codeR h [POP_BLOCK, POP_NUMBER, POP_FIXED]) hc hroute hm1 within1 hs1 hok
  have hext := extendMemory_call (memory := m.memory) hk.2.1
  rcases hcase2 with ⟨-, g', hafter⟩ | ⟨caller, msg, child, hsend, ⟨hva, hnc⟩, g', hafter⟩
  · -- Too deep: the call pushes 0.
    rw [hext] at hafter
    obtain ⟨w, hw⟩ := known_word hafter (by rw [size_memoryExtend, hk.2.1]; rfl)
    exact ⟨after, 0, w, _, _, _, _, hw, fun he => absurd he errWord_zero_ne, within', hrun⟩
  -- The message runs the code at the verifier address, which is no precompile.
  obtain ⟨s1, s2, -, -, -, -, mt, mca, mc, -, md, mv, -, -, -, -, mtx⟩ := hsend
  simp only [routeState, routeSub, routeCode, routeAddr, toAddressMasked_verifier] at s1 s2 mca mc
  rw [hext] at md hafter
  have hcd : msg.calldata = verifyCalldata pk (wordBytes mw ++ zeros 8) sig := by
    rw [md]
    exact calldata_of_callBytes hpk hsz hk.2.1 (hk.2.2.2 _ List.mem_cons_self)
  have hp : precompileAddress fork msg = none := by
    unfold precompileAddress
    rw [mca, mtx]
    simp only [Option.bind_some]
    cases hq : message.txEnv.precompiles LEANXMSS_VERIFIER_ADDRESS with
    | none => rfl
    | some address => simp [hpre address hq]
  have htarget : msg.target.isSome = true := by rw [mt]; rfl
  have hv : msg.value = 0 := by rw [mv]; rfl
  cases herr : child.error with
  | some e =>
    -- The message fails: the call pushes 0.
    simp only [herr, Option.isNone_some, Bool.false_eq_true, ite_false] at hafter
    obtain ⟨w, hw⟩ := known_word hafter (size_callMemory hk.2.1 _)
    exact ⟨after, 0, w, _, _, _, _, hw, fun he => absurd he errWord_zero_ne, within', hrun⟩
  | none =>
  rcases hcase with ⟨rfl, rfl, hVs⟩ | ⟨rfl, rfl⟩
  · -- The verifier code answers its verdict, and keeps the state and the logs.
    obtain ⟨hout, hst, hss⟩ := hva _ hVs mc htarget (by simp [hv]) hp
      ⟨hv, pk, wordBytes mw ++ zeros 8, sig, hpk, by simp [size_wordBytes], hsz, hcd⟩ herr
    rw [hcd] at hout
    simp only [herr, hout, Option.isNone_none, ite_true, size_wordBytes, BitVec.reduceToNat,
      Nat.min_self] at hafter
    generalize hans : answerWord effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) = ans
      at hafter
    have hw : (wordBytes ans).extract 0 32 = wordBytes ans := by
      rw [← size_wordBytes ans]
      exact ByteArray.extract_zero_size
    rw [hw] at hafter
    have hfit : 0 + (wordBytes ans).size ≤ (memoryExtend m.memory 32).size := by
      rw [size_wordBytes, size_memoryExtend, hk.2.1]
      decide
    have hm : after.memory = memoryWrite (memoryExtend m.memory 32) 0 (wordBytes ans) :=
      hafter.2.2.2.2.2.1
    refine ⟨after, 1, ans, g', _, _, _, ⟨by rw [hm]; exact hafter, by
        rw [hm, size_memoryWrite hfit, size_memoryExtend, hk.2.1], by decide, fun fact hf => by
        rw [List.mem_singleton.mp hf, hm]
        exact holds_memoryWrite hfit⟩, fun he => ⟨?_, by simp [incorporateChild, herr, hst, s1],
          by simp [incorporateChild, herr, hss, s2, Substate.child, Substate.empty]⟩, within', hrun⟩
    rw [← hans] at he
    revert he
    unfold answerWord
    cases effective (verifyCalldata pk (wordBytes mw ++ zeros 8) sig) <;> decide
  · -- No code returns no data.
    obtain ⟨-, hout⟩ := hnc mc htarget hp
    obtain ⟨w, hw⟩ := known_word hafter (size_callMemory hk.2.1 _)
    refine ⟨after, _, w, _, _, _, _, hw, fun he => absurd he ?_, within', hrun⟩
    rw [hout]
    exact errWord_empty_ne

end PqRegistrationsFv
