module

public import DepositFv.Checks

/-!
# The end of a run that logs: one log with no topic, then STOP

- The record is the start of the input, copied to memory.
- In a static frame, the code is stuck at the log.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc start gas size : Nat}
  {state : TransactionState} {substate : Substate} {returnData bytes : ByteArray} {length : U256}
  {facts : List (Nat × ByteArray)}

/-- A frame that stopped with no error and no output, and one more log of some bytes. -/
def Logged (message : Message fork) (bytes : ByteArray) (state : TransactionState)
    (substate : Substate) (z : Evm fork Nat) : Prop :=
  z.running = false ∧ message.isStatic = false ∧ z.error = none ∧ z.output = .empty ∧
    z.state = state ∧ z.substate.logs = substate.logs.push
      { address := message.currentTarget, topics := [], data := bytes }

/-- LOG0 of known bytes then STOP: a frame that may write stops with one more log. -/
private theorem log_stop_spec (hlt : pc + 1 < code.size) (hlog : code[pc] = 0xa0)
    (hstop : code[pc + 1] = 0x00) (hbytes : bytes.size = length.toNat)
    (hsmall : bytes.size ≤ 117) (hsize : 117 ≤ size) (hgas : 1400 ≤ gas)
    (notStatic : message.isStatic = false) :
    HoareG fork (Known code message pc [0, length] size ((0, bytes) :: facts) gas state substate
        returnData) (Logged message bytes state substate) := by
  rintro evm ⟨hat, hmem, -, hall⟩
  have noGrowth : extendMemory evm.memory.size [((0 : U256), length)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by
      rw [hmem, ← hbytes]
      simp only [show BitVec.toNat (0 : U256) = 0 from rfl]
      omega)
  obtain ⟨after, reached, logged⟩ := logG (n := 0) (words := []) (rest := []) rfl
    (Nat.lt_of_succ_lt hlt) hlog
    (by decide) notStatic (by
      rw [noGrowth]
      simp only [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
        GasCosts.OPCODE_LOG_TOPIC, Fin.val_zero]
      omega) evm hat
  have data := (hall _ List.mem_cons_self).2
  dsimp only at data
  rw [hbytes] at data
  simp only [noGrowth, memoryExtend_zero, show BitVec.toNat (0 : U256) = 0 from rfl, data,
    List.map_nil] at logged
  obtain ⟨stopped, reached', -, running, error, output, -, hstate, hsubstate⟩ :=
    stopG hlt hstop after logged
  exact ⟨stopped, reached.trans reached', running, notStatic, error, output, hstate,
    by rw [hsubstate]⟩

/-- LOG0 in a static frame is stuck. -/
private theorem log_stuck (hlt : pc < code.size) (hlog : code[pc] = 0xa0)
    (static : message.isStatic = true) :
    HoareG fork (Known code message pc [0, length] size facts gas state substate returnData)
      Stuck := by
  rintro evm ⟨hat, -⟩
  refine At.stuck (gas := gas) hlt (byte := 0xa0) hlog
    (ofByte_of_decode (op := .log 0) rfl (Fork.frontier_le _)) (instruction_log 0)
    (fun low hm hst _ _ => ?_) evm hat
  have fails := logStep_cons (evm := low) (words := []) (rest := []) hst
  refine .inl ?_
  show ∃ e, logStep 0 low = .error e
  rw [show (0 : Nat) = ([] : List U256).length from rfl, fails]
  simp only [hm, static, ite_true, bind, Except.bind]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- LOG0 of known bytes then STOP: the frame stops with one more log, or is stuck when static. -/
theorem log_stop_run (hlt : pc + 1 < code.size) (hlog : code[pc] = 0xa0)
    (hstop : code[pc + 1] = 0x00) (hbytes : bytes.size = length.toNat)
    (hsmall : bytes.size ≤ 117) (hsize : 117 ≤ size) (hgas : 1400 ≤ gas) :
    HoareG fork (Known code message pc [0, length] size ((0, bytes) :: facts) gas state substate
        returnData) (fun z => Logged message bytes state substate z ∨
          (message.isStatic = true ∧ Stuck z)) := by
  cases static : message.isStatic
  · exact Triple.consequence
      (log_stop_spec hlt hlog hstop hbytes hsmall hsize hgas static) (fun _ h => h) fun _ => .inl
  · exact Triple.consequence (log_stuck (Nat.lt_of_succ_lt hlt) hlog static) (fun _ h => h)
      fun _ h => .inr ⟨rfl, h⟩

/-- The code logs the start of the input and stops, or is stuck at the log of a static frame. -/
theorem record_run {length : Nat} (records : RecordAt code start length)
    (hfork : .shapella ≤ fork) (hsize : 117 ≤ size) (hgas : 1500 ≤ gas) :
    HoareG fork (Known code message start [] size [] gas state substate returnData)
      (fun z => Logged message (readBytes message.calldata 0 length) state substate z ∨
        (message.isStatic = true ∧ Stuck z)) := by
  have h := records.block
  have h1 := records.copySize
  have h2 := records.logSize
  have inside : start + 9 < code.size := by
    block_code h RECORD
  have stop : code[start + 9] = 0x00 := by
    block_code h RECORD
  have sizes := records.sizes
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sizes
  rcases sizes with rfl | rfl | rfl | rfl <;>
    iterate 6 block_stepG h RECORD [h1, h2]
  all_goals
    refine log_stop_run (pc := start + 8) inside ?_ stop (size_bufferRead _ _ _)
      (Nat.le_trans (Nat.le_of_eq (size_bufferRead _ _ _)) (by decide)) hsize (by omega)
    block_code h RECORD

end DepositFv
