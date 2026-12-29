module

public import DepositFv.Dispatch
public import DepositFv.Input
public import DepositFv.Record
public import DepositFv.Storage

/-!
# The lines of the handlers around the blocks

- Each handler with a tag first checks the size of the input.
- A few lines then compare a digest, check the caller, or push the word of a write.
- The capacity ends in RETURN, and the system calls in STOP.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf)

variable {fork : Fork} {message : Message fork} {gas size : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {facts : List (Nat × ByteArray)} {role : Role}

/-! ## The size of the input -/

/-- The label of the capacity of a role. -/
def capacityAt : Role → Nat
  | .validator => validatorCapacity
  | .builder => builderCapacity

/-- The label of each handler with a tag, the size of its input, and the offset after the check. -/
def sizeChecks : List (Nat × Nat × Nat) :=
  [(validatorDeposit, 2381, validatorDeposit + 11), (builderDeposit, 2333, builderDeposit + 11),
    (validatorTopUp, 49, validatorTopUp + 10), (builderTopUp, 49, builderTopUp + 10),
    (preregister, 2373, preregister + 11), (finalize, 117, finalize + 10),
    (setInhibited, 2, setInhibited + 10), (validatorCapacity, 1, validatorCapacity + 10),
    (builderCapacity, 1, builderCapacity + 10)]

/-- Ends lines of the code with a jump to the revert, a check of its word. -/
local macro "to_reject " fork:ident : tactic => `(tactic| (
  refine Triple.consequence (jump_or_reject rejects_code $fork ?_ ?_ (by simp) (by omega))
    (fun _ h => h) fun _ hz => hz.imp (And.imp_right fun known => ⟨_, by omega, known⟩) id
  · code_fact
  · code_fact))

/-- A handler drops the tag, and checks the size of the input. -/
theorem size_run (hfork : .shapella ≤ fork) {label length after : Nat} {tag : U256}
    (known : (label, length, after) ∈ sizeChecks) (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message label [tag] 0 [] gas state substate returnData)
      (Checked (bitwiseXor (BitVec.ofNat 256 length) (BitVec.ofNat 256 message.calldata.size) = 0)
        (fun z => ∃ g, gas ≤ g + 100 ∧
          Known CODE message after [] 0 [] g state substate returnData z)) := by
  simp only [sizeChecks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
  rcases known with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [validatorDeposit, builderDeposit, validatorTopUp, builderTopUp, preregister,
      finalize, setInhibited, validatorCapacity, builderCapacity, Nat.reduceAdd]
    iterate 6 code_stepG
    to_reject hfork

/-! ## The lines around a digest -/

/-- A reservation checks that it has no value, and that admission is open. -/
theorem preregister_open_run (hfork : .shapella ≤ fork) (hgas : 2300 ≤ gas) :
    HoareG fork (Known CODE message (preregister + 11) [] size facts gas state substate returnData)
      (Checked (bitwiseOr (storageOf state message.currentTarget INHIBITED_SLOT) message.value = 0)
        (fun z => ∃ g after afterLogs, gas ≤ g + 2300 ∧
          TransactionState.ReadsAs after state ∧ afterLogs.logs = substate.logs ∧
          Known CODE message (preregister + 19) [] size facts g after afterLogs returnData z)) := by
  simp only [preregister, Nat.reduceAdd]
  iterate 2 code_stepG
  refine Triple.seq (sload_run (Nat.le_trans (by decide) hfork)
    (by code_fact) (by code_fact) (by omega)) ?_
  refine Triple.exists_pre fun g1 => Triple.exists_pre fun state1 => Triple.exists_pre fun logs1 =>
    Triple.pure_pre fun left1 => Triple.pure_pre fun reads1 => Triple.pure_pre fun sameLogs1 => ?_
  iterate 2 code_stepG
  refine Triple.consequence (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega))
    (fun _ h => h) fun _ hz => hz.imp (And.imp_right fun known =>
      ⟨_, _, _, by omega, reads1, sameLogs1, known⟩) id
  · code_fact
  · code_fact

/-- A reservation checks that its digest is above 1. -/
theorem preregister_digest_run (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas)
    {digest : U256} :
    HoareG fork (Known CODE message (preregister + 196) [] size
        ((2656, wordBytes digest) :: facts) gas state substate returnData)
      (Checked (isZero (greaterThan digest 1#256) = 0) (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message (preregister + 209) [] size ((2656, wordBytes digest) :: facts) g state
          substate returnData z)) := by
  simp only [preregister, Nat.reduceAdd]
  iterate 7 code_stepG
  to_reject hfork

/-- A reservation pushes its digest, the word that it writes. -/
theorem preregister_word_run (hgas : 100 ≤ gas) {digest : U256} :
    HoareG fork (Known CODE message (preregister + 360) [] size
        ((2656, wordBytes digest) :: facts) gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧ Known CODE message (preregister + 364) [digest] size
        ((2656, wordBytes digest) :: facts) g state substate returnData z) := by
  simp only [preregister, Nat.reduceAdd]
  iterate 2 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A deposit pushes the word 1, which it writes. -/
theorem deposit_word_run (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message (depositAt role + 446) [] size facts gas state substate
        returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧ Known CODE message (depositAt role + 448) [OCCUPIED] size
        facts g state substate returnData z) := by
  cases role <;> simp only [depositAt, validatorDeposit, builderDeposit, Nat.reduceAdd] <;>
    code_stepG <;>
    exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A finalization checks that the word of the key is its digest, above 1, then pushes 1. -/
theorem finalize_digest_run (hfork : .shapella ≤ fork) (hgas : 200 ≤ gas)
    {digest word : U256} :
    HoareG fork (Known CODE message (finalize + 286) [] size
        ((2656, wordBytes digest) :: (2784, wordBytes word) :: facts) gas state substate returnData)
      (Checked (isZero (greaterThan word 1#256) = 0 ∧ bitwiseXor digest word = 0)
        (fun z => ∃ g, gas ≤ g + 200 ∧ Known CODE message (finalize + 310) [OCCUPIED] size
          ((2656, wordBytes digest) :: (2784, wordBytes word) :: facts) g state substate returnData
          z)) := by
  simp only [finalize, Nat.reduceAdd]
  iterate 7 code_stepG
  refine Checked.seq (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · code_fact
  · code_fact
  iterate 4 code_stepG
  refine Checked.next (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · code_fact
  · code_fact
  code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- A finalization logs the bytes of a deposit: its tag, then the input after its own tag. -/
theorem finalize_record_run (hfork : .shapella ≤ fork) (hsize : 2816 ≤ size) (hgas : 1500 ≤ gas) :
    HoareG fork (Known CODE message (finalize + 382) [] size [] gas state substate returnData)
      (fun z => Logged message (⟨#[0x07]⟩ ++ readBytes message.calldata 1 116) state substate z ∨
        (message.isStatic = true ∧ Stuck z)) := by
  have tag : memoryReadBytes (wordBytes
      0x0700000000000000000000000000000000000000000000000000000000000000#256) 0 1 = ⟨#[0x07]⟩ := by
    decide +kernel
  rw [← tag]
  simp only [finalize, Nat.reduceAdd]
  iterate 9 code_stepG
  refine Triple.consequence (log_stop_run (by code_fact) (by code_fact) (by code_fact)
      (length := 117#256) ?_ ?_ (by omega) (by omega))
    (fun z hz => hz.readFacts (start := 0) (length := 117) (by evm_read)) fun _ h => h
  all_goals
    rw [tag, ByteArray.size_append, size_bufferRead]
    decide

/-! ## The system calls -/

/-- A frame that stopped with no error, no output and no log. -/
def Stopped (state : TransactionState) (substate : Substate) (z : Evm fork Nat) : Prop :=
  z.error = none ∧ z.output = .empty ∧ z.state = state ∧ z.substate.logs = substate.logs

/-- STOP ends the frame with no output. -/
theorem stop_run {pc : Nat} {stack : List U256} (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x00) :
    HoareG fork (Known CODE message pc stack size facts gas state substate returnData)
      (fun z => z.running = false ∧ Stopped state substate z) := by
  rintro evm ⟨hat, -⟩
  obtain ⟨z, reached, -, running, error, output, -, hstate, hsubstate⟩ := stopG hlt hbyte evm hat
  exact ⟨z, reached, running, error, output, hstate, by rw [hsubstate]⟩

/-- The word that is zero exactly for a call of the system address with no value. -/
abbrev systemError (message : Message fork) : U256 :=
  bitwiseOr (bitwiseXor 0xfffffffffffffffffffffffffffffffffffffffe#256 message.caller.toU256)
    message.value

/-- The reset of the counts checks the caller and the value, up to its first write. -/
theorem reset_run (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message resetCounts [] size facts gas state substate returnData)
      (Checked (systemError message = 0) (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message (resetCounts + 33) [Role.validator.countSlot, 0] size facts g state
          substate returnData z)) := by
  simp only [resetCounts, Nat.reduceAdd]
  iterate 7 code_stepG
  refine Checked.next (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · code_fact
  · code_fact
  iterate 2 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The reset of the counts pushes the operands of its second write. -/
theorem reset_second_run (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) :
    HoareG fork (Known CODE message (resetCounts + 34) [] size facts gas state substate returnData)
      (fun z => ∃ g, gas ≤ g + 100 ∧
        Known CODE message (resetCounts + 37) [Role.builder.countSlot, 0] size facts g state
          substate returnData z) := by
  simp only [resetCounts, Nat.reduceAdd]
  iterate 2 code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-- The inhibitor checks the caller, the value and the flag, up to its write. -/
theorem setInhibited_run (hfork : .shapella ≤ fork) (hgas : 200 ≤ gas) :
    HoareG fork (Known CODE message (setInhibited + 10) [] size facts gas state substate returnData)
      (Checked (systemError message = 0 ∧
          lessThan 1#256 (BitVec.ofNat 256 (byteAtOrZero message.calldata 1).toNat) = 0)
        (fun z => ∃ g, gas ≤ g + 200 ∧ Known CODE message (setInhibited + 54)
          [INHIBITED_SLOT, BitVec.ofNat 256 (byteAtOrZero message.calldata 1).toNat] size facts g
          state substate returnData z)) := by
  simp only [setInhibited, Nat.reduceAdd]
  iterate 6 code_stepG
  refine Checked.seq (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · code_fact
  · code_fact
  iterate 4 code_stepG
  rw [topByte_eq]
  iterate 4 code_stepG
  refine Checked.next (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega)) fun _ => ?_
  · code_fact
  · code_fact
  code_stepG
  exact Triple.of_imp fun z hz => ⟨_, by omega, hz⟩

/-! ## The capacity -/

/-- The word that a capacity returns, from the word of the inhibitor and the count. -/
abbrev capacityWord (inhibited count : U256) : U256 :=
  if inhibited = 0 then BitVec.ofNat 256 CAPACITY - count else 0

/-- A capacity checks that it has no value, then reads the inhibitor and the count. -/
theorem capacity_run (hfork : .shapella ≤ fork) (hgas : 5000 ≤ gas) :
    HoareG fork (Known CODE message (capacityAt role + 10) [] size facts gas state substate
        returnData)
      (Checked (message.value = 0) (fun z => ∃ g after afterLogs, gas ≤ g + 5000 ∧
        TransactionState.ReadsAs after state ∧ afterLogs.logs = substate.logs ∧
        Known CODE message returnWord
          [capacityWord (storageOf state message.currentTarget INHIBITED_SLOT)
            (storageOf state message.currentTarget role.countSlot)] size facts g after afterLogs
          returnData z)) := by
  cases role <;>
    simp only [capacityAt, validatorCapacity, builderCapacity, Role.countSlot, Nat.reduceAdd]
  all_goals
    iterate 2 code_stepG
    refine Checked.next (jump_or_reject rejects_code hfork ?_ ?_ (by simp) (by omega))
      fun _ => ?_
    · code_fact
    · code_fact
    code_stepG
    refine Triple.seq (sload_run (Nat.le_trans (by decide) hfork)
      (by code_fact) (by code_fact) (by omega)) ?_
    refine Triple.exists_pre fun g1 => Triple.exists_pre fun state1 =>
      Triple.exists_pre fun logs1 => Triple.pure_pre fun left1 => Triple.pure_pre fun reads1 =>
        Triple.pure_pre fun sameLogs1 => ?_
    by_cases inhibited : storageOf state message.currentTarget 0 = 0
    · rw [capacityWord, ite_eq_left (show storageOf state _ INHIBITED_SLOT = 0 from inhibited)]
      iterate 4 code_stepG
      refine Triple.seq (sload_run (Nat.le_trans (by decide) hfork)
        (by code_fact) (by code_fact) (by omega)) ?_
      refine Triple.exists_pre fun g2 => Triple.exists_pre fun state2 =>
        Triple.exists_pre fun logs2 => Triple.pure_pre fun left2 =>
          Triple.pure_pre fun reads2 => Triple.pure_pre fun sameLogs2 => ?_
      rw [storageOf_of_readsAs reads1]
      iterate 4 code_stepG
      exact Triple.of_imp fun z hz => ⟨_, _, _, by omega, reads2.trans reads1,
        sameLogs2.trans sameLogs1, hz⟩
    · rw [capacityWord, ite_eq_right (show storageOf state _ INHIBITED_SLOT ≠ 0 from inhibited)]
      iterate 4 code_stepG
      exact Triple.of_imp fun z hz => ⟨_, _, _, by omega, reads1, sameLogs1, hz⟩

/-- The code returns the word on its stack. -/
theorem returnWord_run (hfork : .shapella ≤ fork) (hgas : 100 ≤ gas) {word : U256} :
    HoareG fork (Known CODE message returnWord [word] 0 [] gas state substate returnData)
      (fun z => z.running = false ∧ z.error = none ∧ z.output = wordBytes word ∧
        z.state = state ∧ z.substate.logs = substate.logs) := by
  simp only [returnWord]
  iterate 5 code_stepG
  rintro evm ⟨hat, hsize, -, hall⟩
  have hold := hall _ List.mem_cons_self
  have noGrowth : extendMemory evm.memory.size [((0 : U256), 32#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hsize]; decide)
  obtain ⟨z, reached, -, running, error, output, -, hstate, hsubstate⟩ := returnG
    (by code_fact) (by code_fact) (by rw [noGrowth]; exact Nat.zero_le _) evm hat
  refine ⟨z, reached, running, by simpa using error, ?_, hstate, by rw [hsubstate]⟩
  rw [output, noGrowth, memoryExtend_zero]
  have read := hold.2
  rw [size_wordBytes] at read
  exact read

end DepositFv
