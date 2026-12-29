module

public import DepositFv.Entry
public import DepositFv.HandlerSafety
public import SystemRegistryFv.SystemCall

/-!
# A block calls the deposit contract as the system caller

- The client resets the counts, and opens or stops admission, with system calls.
- Each one succeeds, and writes the one or two slots of its request.
- It has the 30,000,000 gas of a system call (EIP-4788), whatever the block spends.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-! ## The frame -/

/-- A frame that ended with no error and no output, and wrote one storage. -/
private def Wrote {M : Type} [GasMeter M] (target : Address) (store : U256 → U256)
    (state : TransactionState) (z : Evm fork M) : Prop :=
  z.error = none ∧ z.output = .empty ∧ WritesStorage target store state z.state

/-- A check whose condition holds goes on. -/
private theorem passes {passed : Prop} {P Q : Evm fork Nat → Prop} (ok : passed)
    (h : HoareG fork P (Checked passed Q)) : HoareG fork P Q :=
  Triple.consequence h (fun _ h => h) fun _ hz => hz.elim And.right fun bad => absurd ok bad.1

/-- STOP after the writes of a request ends the frame with these writes. -/
private theorem stop_wrote {pc : Nat} {store : U256 → U256} {after : TransactionState}
    {afterLogs : Substate} (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x00)
    (writes : WritesStorage message.currentTarget store state after) :
    SpecG fork (Known CODE message pc [] 0 [] gas after afterLogs returnData)
      (Wrote message.currentTarget store state) :=
  Triple.consequence (stop_run hlt hbyte) (fun _ h => h)
    fun _ ⟨stopped, error, output, same, _⟩ => ⟨stopped, error, output, by rw [same]; exact writes⟩

/-- The empty input from the system caller sets both counts to 0. -/
private theorem resetCounts_frame (hfork : .shapella ≤ fork) (hempty : message.calldata.size = 0)
    (system : systemError message = 0) (notStatic : message.isStatic = false)
    (account : (state.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 1000000 ≤ gas) :
    SpecG fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Wrote message.currentTarget
        (setSlot (setSlot (storageOf state message.currentTarget) Role.validator.countSlot 0)
          Role.builder.countSlot 0) state) := by
  have berlin : .berlin ≤ fork := Nat.le_trans (by decide) hfork
  have scale := storageGasScale_le fork
  refine Triple.seq (dispatch_empty_run hempty (by omega)) (Triple.exists_pre fun g =>
    Triple.pure_pre fun left => ?_)
  refine Triple.seq (passes system (reset_run hfork (by omega))) (Triple.exists_pre fun g1 =>
    Triple.pure_pre fun left1 => ?_)
  refine Triple.seq (sstore_run berlin (by code_fact)
    (by code_fact) notStatic account (by omega)) ?_
  refine Triple.exists_pre fun g2 => Triple.exists_pre fun state2 => Triple.exists_pre fun logs2 =>
    Triple.pure_pre fun left2 => Triple.pure_pre fun writes2 => Triple.pure_pre fun _ => ?_
  refine Triple.seq (reset_second_run hfork (by omega)) (Triple.exists_pre fun g3 =>
    Triple.pure_pre fun left3 => ?_)
  refine Triple.seq (sstore_run berlin (by code_fact) (by code_fact) notStatic
    (by rw [writes2.2.2.1]; exact account) (by omega)) ?_
  refine Triple.exists_pre fun g4 => Triple.exists_pre fun state4 => Triple.exists_pre fun logs4 =>
    Triple.pure_pre fun left4 => Triple.pure_pre fun writes4 => Triple.pure_pre fun _ => ?_
  rw [show storageOf state2 message.currentTarget = _ from funext writes2.1] at writes4
  exact stop_wrote (by code_fact) (by code_fact) (writes2.trans writes4)

/-- The tag and the flag of the inhibitor, from the system caller, write the flag. -/
private theorem setInhibited_frame (hfork : .shapella ≤ fork) {inhibited : Bool}
    (tag : byteAtOrZero message.calldata 0 = 0x80) (hsize : message.calldata.size = 2)
    (flag : byteAtOrZero message.calldata 1 = if inhibited then 1 else 0)
    (system : systemError message = 0) (notStatic : message.isStatic = false)
    (account : (state.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 1000000 ≤ gas) :
    SpecG fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Wrote message.currentTarget (setSlot (storageOf state message.currentTarget) INHIBITED_SLOT
        (if inhibited then 1 else 0)) state) := by
  have scale := storageGasScale_le fork
  have word : BitVec.ofNat 256 (byteAtOrZero message.calldata 1).toNat =
      if inhibited then 1 else 0 := by
    rw [flag]; cases inhibited <;> rfl
  refine Triple.seq (tag_run hfork (by omega) (by omega) (by omega)) (Triple.exists_pre fun g =>
    Triple.pure_pre fun left => ?_)
  rw [tag]
  refine Triple.seq (tagged_run (label := setInhibited) List.mem_cons_self (by omega))
    (Triple.exists_pre fun g1 => Triple.pure_pre fun left1 => ?_)
  refine Triple.seq (passes (by rw [hsize]; decide) (size_run (length := 2)
    (after := setInhibited + 10) hfork (by simp [sizeChecks]) (by omega)))
    (Triple.exists_pre fun g2 => Triple.pure_pre fun left2 => ?_)
  refine Triple.seq (passes ⟨system, by rw [flag]; cases inhibited <;> decide⟩
    (setInhibited_run hfork (by omega))) (Triple.exists_pre fun g3 =>
      Triple.pure_pre fun left3 => ?_)
  rw [word]
  refine Triple.seq (sstore_run (Nat.le_trans (by decide) hfork)
    (by code_fact) (by code_fact) notStatic account (by omega)) ?_
  refine Triple.exists_pre fun g4 => Triple.exists_pre fun state4 => Triple.exists_pre fun logs4 =>
    Triple.pure_pre fun left4 => Triple.pure_pre fun writes4 => Triple.pure_pre fun _ => ?_
  exact stop_wrote (by code_fact) (by code_fact) writes4

/-- With 1,000,000 gas, the frame of a system request ends with the writes of the request. -/
private theorem system_frame {request : Request} (hfork : .shapella ≤ fork)
    (decoded : decode message.calldata = some request)
    (system : request = .resetCounts ∨ ∃ inhibited, request = .setInhibited inhibited)
    (caller : message.caller = SYSTEM_ADDRESS) (value : message.value = 0)
    (notStatic : message.isStatic = false)
    (account : (state.getAccountOptional message.currentTarget).isSome = true)
    (hgas : 1000000 ≤ gas) :
    SpecG fork (At CODE message 0 [] .empty gas state substate .empty)
      (Wrote message.currentTarget (request.after 0 (storagesOf state message.currentTarget)).own
        state) := by
  have called := systemError_eq_zero.mpr ⟨value, caller⟩
  refine SpecG.consequence ?_ (fun _ h => known_of_at_empty h) fun _ h => h
  rcases system with rfl | ⟨inhibited, rfl⟩
  · exact resetCounts_frame hfork (size_of_decode_resetCounts decoded) called notStatic account hgas
  · obtain ⟨tag, size, flag⟩ := of_decode_setInhibited decoded
    exact setInhibited_frame hfork tag size flag called notStatic account hgas

/-! ## The system call -/

/-- **A system call that resets the counts, or moves the inhibitor, succeeds.**

It makes the writes of its request, and no other. -/
theorem systemCall_deposit
    {env : BlockEnvironment fork} {block : State.BlockState} {target : Address} {data : ByteArray}
    {request : Request}
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The account at the target holds the runtime code, at no address of a precompile.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok CODE)
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- The data encodes one of the two system requests.
    (decoded : decode data = some request)
    (system : request = .resetCounts ∨ ∃ inhibited, request = .setInhibited inhibited) :
    ∃ out, systemCall env block target data = .ok out ∧
      -- The call ends with no error and returns nothing.
      out.error = none ∧ out.returnData = .empty ∧
      -- The contract holds the storage after the request; other storage, accounts and codes stay.
      WritesStorage target (request.after 0 (storagesOf (.ofBlock block) target)).own
        (.ofBlock block) out.postState := by
  have account : (((TransactionState.ofBlock block).recordAccountRead target).getAccountOptional
      target).isSome = true :=
    isSome_of_getCode (code := CODE) (by rw [CODE, NatCode.size_ofNat]; decide) hcode
  -- The frame of the message, under one counter.
  have frame : ∀ {message : Message fork} {substate : Substate} {gas : Nat},
      message.caller = SYSTEM_ADDRESS → message.currentTarget = target → message.value = 0 →
      message.isStatic = false → message.calldata = data → 1000000 ≤ gas →
      SpecG fork (At CODE message 0 [] .empty gas
          ((TransactionState.ofBlock block).recordAccountRead target) substate .empty)
        (Wrote message.currentTarget (request.after 0 (storagesOf (.ofBlock block) target)).own
          ((TransactionState.ofBlock block).recordAccountRead target)) := by
    rintro message substate gas caller rfl value notStatic rfl enough
    exact system_frame hfork decoded system caller value notStatic account enough
  let Q : TransactionState → TransactionState → ByteArray → Prop := fun _ post output =>
    output = .empty ∧ WritesStorage target
      (request.after 0 (storagesOf (.ofBlock block) target)).own (.ofBlock block) post
  suffices h : ∃ out, systemCall env block target data = .ok out ∧ out.error = none ∧
      Q ((TransactionState.ofBlock block).recordAccountRead target) out.postState
        out.returnData from h
  by_cases hglam : fork < .glamsterdam
  · rw [systemCall_of_lt_glamsterdam hglam,
      ← systemSubstate_of_lt_glamsterdam (env := env) (target := target) hglam]
    refine SystemRegistryFv.processSystemMessage_of_message Nat hcode delegatedAddress_CODE hpre
      fun message substate meter held caller same value notStatic input code hself start gas => ?_
    have enough : 1000000 ≤ meter := by
      rw [start]
      change 1000000 ≤ SYSTEM_TRANSACTION_GAS
      decide
    obtain ⟨stopped, run, wrote⟩ := (frame (substate := substate) caller same value notStatic input
      enough).runFrame (SystemRegistryFv.at_startFrame_any code _ substate meter meter) held
    obtain ⟨ended, ran, rfl⟩ := processMessage_of_entered hself
      (entered_of_noValue (Nat.le_trans (by decide) hfork) value) run wrote.1
    exact ⟨ended, ran, wrote.1, wrote.2.1, same ▸ wrote.2.2⟩
  · rw [systemCall_of_glamsterdam (Nat.le_of_not_gt hglam)]
    refine SystemRegistryFv.processSystemMessage_of_message StateGasMeter hcode
      delegatedAddress_CODE hpre
      fun message substate meter held caller same value notStatic input code hself start gas => ?_
    have enough : 1000000 ≤ meter.gasLeft := by
      rw [start]
      change 1000000 ≤ SYSTEM_TRANSACTION_GAS
      decide
    have fits : GasMeter.gasHeld meter < 2 ^ 256 := by
      rw [start]
      change SYSTEM_TRANSACTION_GAS < 2 ^ 256
      decide
    obtain ⟨stopped, run, low, wrote, follows⟩ := SystemRegistryFv.runFrame_covered_noMessage
      (SpecOn.of_spec (frame (substate := substate) caller same value notStatic input
        enough).toSpec) (fun _ hat => hat.ready supportedCode_CODE (zero_boundary _))
      (fun _ h => .inl h.1) (SystemRegistryFv.covered_startFrame_from code _ substate fits) held
    obtain ⟨_, -, rfl⟩ := follows
    obtain ⟨ended, ran, ends⟩ := processMessage_of_entered hself
      (entered_of_noValue (Nat.le_trans (by decide) hfork) value) run wrote.1
    exact ⟨ended, ran, by rw [ends]; exact ⟨wrote.1, wrote.2.1, same ▸ wrote.2.2⟩⟩

end DepositFv
