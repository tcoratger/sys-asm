module

public import PqRegistrationsFv.Constructor
public import EthLib.Execution.Proofs.Evm.Logic.MeterExact
public import EthLib.Execution.Proofs.Evm.Logic.Copy

/-!
# The constructors charge only execution gas

- Both constructors have the same 7 opcodes, and only the pushed size differs.
- From an empty stack, a run of either initcode stays on them, whatever the gas and the value.
- So a run of the initcode under one counter charges only execution gas.
- That run carries exactly to the state gas meter of EIP-8037.
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-! ## The bytes of a constructor -/

/-- The opcodes of a constructor, at their positions. -/
def CTOR_OPS : List (Nat × UInt8) :=
  [(0, 0x61), (3, 0x80), (4, 0x60), (6, 0x5f), (7, 0x39), (8, 0x5f), (9, 0xf3)]

/-- A code that starts with the constructor that returns `size` bytes from byte 10.

It copies those bytes to memory and returns them, and never reads the value. -/
structure Ctor (code : ByteArray) (size : U256) : Prop where
  /-- The code holds the 10 bytes of the constructor. -/
  fits : 10 ≤ code.size
  /-- It has the opcodes of the constructor. -/
  ops : CTOR_OPS.all (fun q => byteAtOrZero code q.1 == q.2) = true
  /-- The first push gives the size. -/
  push1 : pushData code 0 2 = size
  /-- The second push gives the offset 10. -/
  push2 : pushData code 4 1 = 10

/-- A constructor has its opcode at each position of the table. -/
theorem Ctor.byte {code : ByteArray} {size : U256} (h : Ctor code size) {p : Nat} {b : UInt8}
    (mem : (p, b) ∈ CTOR_OPS) (hlt : p < code.size) : code[p] = b := by
  have hb := List.all_eq_true.mp h.ops _ mem
  simp only [beq_iff_eq, byteAtOrZero, dite_eq_left hlt] at hb
  exact hb

/-- PUSH0 pushes 0, wherever it is. -/
theorem pushData_zero (code : ByteArray) (pc : Nat) : pushData code pc 0 = 0 := by
  simp [pushData, bufferRead_eq]

/-! ## The frames of a run -/

/-- The program counters and stacks of the frames of a run of a constructor. -/
def ctorFrames (size : U256) : List (Nat × List U256) :=
  [(0, []), (3, [size]), (4, [size, size]), (6, [10, size, size]), (7, [0, 10, size, size]),
    (8, [size]), (9, [0, size])]

/-- A frame of a run of a constructor: its code, and a row of the table.

While it runs, its program counter and stack are one row of the table. -/
def CtorAt (code : ByteArray) (size : U256) (evm : Evm fork Nat) : Prop :=
  evm.code = code ∧ (evm.running = true → (evm.pc, evm.stack.val) ∈ ctorFrames size)

/-- The part of a frame of a run that a step must give. -/
private abbrev Next (size : U256) (evm : Evm fork Nat) : Prop :=
  evm.running = true → (evm.pc, evm.stack.val) ∈ ctorFrames size

/-- One step of an instruction that pays, then gives a frame: every step from it is one of those. -/
private theorem step_pays {evm after : Evm fork Nat} {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {cost : Nat} {next : Nat → Evm fork Nat}
    {R : Evm fork Nat → Prop} (running : evm.running = true) (hlt : evm.pc < evm.code.size)
    (hbyte : evm.code[evm.pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    (paid : run evm = (GasMeter.charge evm.gas cost).map next)
    (halted : ∀ e, R (exceptionalHalt evm e)) (hnext : ∀ gas, R (next gas))
    (hs : Step fork evm after) : R after := by
  rcases Step.of_charge running rfl rfl hlt hbyte decoded hrun paid with h | ⟨gas, -, h⟩
  · rw [Step.deterministic hs h]; exact halted _
  · rw [Step.deterministic hs h]; exact hnext gas

/-- A frame that halts exceptionally runs no more. -/
private theorem next_halt (size : U256) (evm : Evm fork Nat) (e : EvmError) :
    Next size (exceptionalHalt evm e) := fun h => by simp [exceptionalHalt] at h

variable {code : ByteArray} {size : U256}

/-- **A step from a frame of a run of a constructor gives a frame of the run.** -/
theorem ctorAt_step (hfork : .shapella ≤ fork) (hC : Ctor code size) {evm after : Evm fork Nat}
    (hs : Step fork evm after) (h : CtorAt code size evm) : CtorAt code size after := by
  obtain ⟨hc, ht⟩ := h
  refine ⟨hs.keepsCode.1.trans hc, ?_⟩
  have running := hs.running
  have hfront : Fork.frontier ≤ fork := Nat.zero_le _
  have mem := ht running
  simp only [ctorFrames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  have fits := hC.fits
  -- Each case: the program counter, the stack, and the opcode there.
  rcases mem with ⟨hpc, hst⟩ | ⟨hpc, hst⟩ | ⟨hpc, hst⟩ | ⟨hpc, hst⟩ | ⟨hpc, hst⟩ | ⟨hpc, hst⟩ |
    ⟨hpc, hst⟩
  · -- PUSH2 of the size.
    refine step_pays (R := Next size) (byte := 0x61) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .push 2) rfl hfront) (instruction_push 2)
      (pushN_of_length_lt (by simp [hst, STACK_LIMIT])) (next_halt size evm) (fun gas _ => ?_) hs
    simp [ctorFrames, hpc, hst, hc, hC.push1]
  · -- DUP1.
    refine step_pays (R := Next size) (byte := 0x80) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .dup 0) rfl hfront) (instruction_dup 0)
      (dupN_of_getElem? (x := size) (by rw [hst]; rfl) (by simp [hst, STACK_LIMIT]))
      (next_halt size evm)
      (fun gas _ => ?_) hs
    simp [ctorFrames, hpc, hst]
  · -- PUSH1 10.
    refine step_pays (R := Next size) (byte := 0x60) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .push 1) rfl hfront) (instruction_push 1)
      (pushN_of_length_lt (by simp [hst, STACK_LIMIT])) (next_halt size evm) (fun gas _ => ?_) hs
    simp [ctorFrames, hpc, hst, hc, hC.push2]
  · -- PUSH0.
    refine step_pays (R := Next size) (byte := 0x5f) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .push 0) rfl hfork) (instruction_push 0)
      (pushN_of_length_lt (by simp [hst, STACK_LIMIT])) (next_halt size evm) (fun gas _ => ?_) hs
    simp [ctorFrames, hpc, hst, pushData_zero]
  · -- CODECOPY.
    refine step_pays (R := Next size) (byte := 0x39) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .codecopy) rfl hfront) instruction_codecopy
      (copyToMemory_cons hst) (next_halt size evm) (fun gas _ => ?_) hs
    simp [ctorFrames, hpc]
  · -- PUSH0.
    refine step_pays (R := Next size) (byte := 0x5f) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .push 0) rfl hfork) (instruction_push 0)
      (pushN_of_length_lt (by simp [hst, STACK_LIMIT])) (next_halt size evm) (fun gas _ => ?_) hs
    simp [ctorFrames, hpc, hst, pushData_zero]
  · -- RETURN stops the frame.
    refine step_pays (R := Next size) (byte := 0xf3) running (by rw [hc, hpc]; omega)
      (by simp only [hc, hpc]; exact hC.byte (by simp [CTOR_OPS]) (by omega))
      (ofByte_of_decode (op := .«return») rfl hfront) instruction_return
      (returnStep_cons hst) (next_halt size evm) (fun gas h => ?_) hs
    simp at h

/-- A frame whose opcode is `b`, when it is in the code, charges only execution gas if `b` does. -/
private theorem meterExactAt_of_byte {evm : Evm fork Nat} {b : UInt8}
    (hb : ∀ inside : evm.pc < evm.code.size, evm.code[evm.pc] = b)
    (ok : (Op.decode b).all meterExactOp = true) : MeterExactAt evm := by
  intro inside op decoded
  rw [hb inside] at decoded
  have hd := (Option.filter_eq_some_iff.mp decoded).1
  rw [hd, Option.all_some] at ok
  exact ok

/-- Each opcode of a constructor charges only execution gas. -/
private theorem ctorOps_meterExact :
    CTOR_OPS.all (fun q => (Op.decode q.2).all meterExactOp) = true := by
  decide

/-- **A running frame of a run of a constructor charges only execution gas.** -/
theorem meterExactAt_of_ctorAt (hC : Ctor code size) {evm : Evm fork Nat}
    (h : CtorAt code size evm) (running : evm.running = true) : MeterExactAt evm := by
  obtain ⟨hc, ht⟩ := h
  -- The program counter is one of the positions of the opcodes of the constructor.
  have hpc : evm.pc ∈ (ctorFrames size).map Prod.fst :=
    List.mem_map.mpr ⟨_, ht running, rfl⟩
  rw [show (ctorFrames size).map Prod.fst = CTOR_OPS.map Prod.fst from rfl] at hpc
  obtain ⟨⟨p, b⟩, mem, hp⟩ := List.mem_map.mp hpc
  cases hp
  exact meterExactAt_of_byte (b := b) (fun inside => by
    simp only [hc]; exact hC.byte mem (by rw [← hc]; exact inside))
    (List.all_eq_true.mp ctorOps_meterExact _ mem)

/-- **A specification of a constructor runs over steps that charge only execution gas.**

The run stays on the opcodes of the constructor, which charge only execution gas.
So the specification holds over those steps. -/
theorem exact_of_spec_ctor (hfork : .shapella ≤ fork) (hC : Ctor code size)
    {P Q : Evm fork Nat → Prop} (h : Spec fork P Q) (start : ∀ evm, P evm → CtorAt code size evm) :
    Triple (ExactStep fork) P fun z => z.running = false ∧ Q z :=
  Hoare.toExact h start (fun _ _ hs held => ctorAt_step hfork hC hs held)
    fun _ held running => meterExactAt_of_ctorAt hC held running

/-- The start of a run of a constructor is a frame of the run. -/
theorem ctorAt_of_at {message : Message fork} {gas : Nat}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {evm : Evm fork Nat}
    (h : At code message 0 [] .empty gas state substate returnData evm) : CtorAt code size evm := by
  obtain ⟨hc, -, -, hpc, hst, -⟩ := h
  exact ⟨hc, fun _ => by simp [ctorFrames, hpc, hst]⟩

end PqRegistrationsFv
