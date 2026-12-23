module

public import PqRegistrationsFv.SplitSteps
public import PqRegistrationsFv.Builder.Add

/-!
# The enqueue of the builder contract under the state gas meter

- From Glamsterdam, the enqueue runs straight to STOP with no error.
- It needs 70,000 execution gas, and the state gas of five new slots, from the reservoir first.
-/

@[expose] public section

namespace PqRegistrationsFv.Builder

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf WritesStorage Answer)
open PqRegistrationsFv.Input (xor_size)

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

local macro "vc" : tactic => `(tactic| ((try simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod,
  Nat.reduceAdd]) <;> evm_code [CODE, CODE_NUMBER, CODE_SIZE]))
local macro "rm" : term => `((by simp [STACK_LIMIT]))
local macro "vd" : tactic => `(tactic| ((try simp only [CODE, CODE_NUMBER, CODE_SIZE,
  NatCode.pushData_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT,
  Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.reduceShiftRight]) <;> decide))
local macro "fee" : term => `((Nat.sub_add_cancel (by vd)).le)
local macro "tbl" : term => `((by simp [instruction, stackOnlyStep, HOrElse.hOrElse,
  OrElse.orElse, Option.orElse]))

/-- The enqueue runs to STOP with no error, on 70,000 execution gas and five slots of state gas. -/
theorem tailS (hfork : .glamsterdam ≤ fork) (hstatic : message.isStatic = false) :
    Hoare fork (AtS CODE message 238 [] 2624 5 70000)
      fun evm => evm.running = false ∧ evm.error = none := by
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (sloadS (by vc) (by vc) fee) ?_
  refine Triple.exists_pre fun w => ?_
  refine Triple.seq (dupS (byte := 0x80) (n := 0) (by vc) (by vc) rfl rfl rm fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x02) (f := mul) (cost := OPCODE_MUL) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (callerS (by vc) (by vc) rm fee) ?_
  refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
  refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
  refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
  refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
  refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
  refine Triple.seq (dupS (byte := 0x81) (n := 1) (by vc) (by vc) rfl rfl rm fee) ?_
  refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (calldataloadS (by vc) (by vc) fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x1c) (f := bitwiseShr) (cost := OPCODE_SHR) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x1b) (f := bitwiseShl) (cost := OPCODE_SHL) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) tbl fee) ?_
  refine Triple.seq (swapS (byte := 0x90) (n := 0) (by vc) (by vc) rfl rfl fee) ?_
  refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
  refine Triple.seq (callerS (by vc) (by vc) rm fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x1b) (f := bitwiseShl) (cost := OPCODE_SHL) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
  refine Triple.seq (mstoreS (by vc) (by vc) (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
  refine AtS.reset (size' := 2624) (E' := 15000) (by vd) (by vd) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (calldatacopyS (by vc) (by vc) (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
  refine AtS.reset (size' := 2624) (E' := 14000) (by vd) (by vd) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (pushS (byte := 0x5f) (n := 0) (by vc) (by vc)
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) rm fee) ?_
  refine Triple.seq (log0S (by vc) (by vc) hstatic (by vd) (Nat.sub_add_cancel (by vd)).le) ?_
  refine AtS.reset (size' := 2624) (E' := 12200) (by vd) (by vd) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (binaryS (byte := 0x01) (f := add) (cost := OPCODE_ADD) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) tbl fee) ?_
  refine Triple.seq (pushS (byte := 0x60) (n := 1) (by vc) (by vc)
    (ofByte_of_decode rfl (Fork.frontier_le _)) rm fee) ?_
  refine Triple.seq (sstoreS hfork (by vc) (by vc) hstatic fee) ?_
  exact stopS (by vc) (by vc)

end PqRegistrationsFv.Builder
