module

public import DepositFv.Blocks
public import DepositFv.Code
public import DepositFv.Constants
public import DepositFv.Layout
public import DepositFv.Memory
public import SystemRegistryFv.CodeScan

/-!
# Where the code holds the blocks

- The code repeats a few blocks, with other data in some of their pushes.
- One structure per block names those data, so one proof of a block covers all its copies.
- The kernel checks each copy against the bytes of the code.
-/

@[expose] public section

namespace DepositFv

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open SystemRegistryFv (CodeScan.opcodePositions_ofNat)

/-! ## Tactics that take the name of a block -/

open Lean Lean.Parser.Tactic in
/-- The rules that read a block: its name, its number, its size and its mask, then the others. -/
meta def blockRules (block : Ident) (others : Option (Syntax.TSepArray ``simpLemma ",")) :
    MacroM (Array (TSyntax ``simpLemma)) := do
  let own ← #["", "_NUMBER", "_SIZE", "_SHARED"].mapM fun suffix =>
    `(simpLemma| $(mkIdentFrom block (block.getId.appendAfter suffix)):ident)
  return own ++ (others.map (·.getElems)).getD #[]

/-- Proves a fact about the code inside a copy of a block. -/
macro "block_code " copy:term:max block:ident : tactic => do
  `(tactic| evm_codeR $copy [$(← blockRules block none),*])

open Lean.Parser.Tactic in
/-- One step of a copy of a block, with facts on the data of its pushes. -/
syntax "block_stepG " term:max ident (" [" simpLemma,* "]")? : tactic

open Lean.Parser.Tactic in
/-- One such step that writes only within a range, from facts outside the range. -/
syntax "block_stepS " term:max term:max ident (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| block_stepG $copy $block $[[$others,*]]?) => do
    `(tactic| deposit_stepG $copy [$(← blockRules block others),*])
  | `(tactic| block_stepS $copy $spares $block $[[$others,*]]?) => do
    `(tactic| deposit_stepS $copy $spares [$(← blockRules block others),*])

/-- Proves a fact about the runtime code at an offset, maybe from the label of a system call. -/
macro "code_fact" : tactic =>
  `(tactic| evm_code [CODE, CODE_NUMBER, CODE_SIZE, resetCounts, setInhibited])

/-- One step of the runtime code. -/
macro "code_stepG" : tactic => `(tactic| deposit_codeG [CODE, CODE_NUMBER, CODE_SIZE])

/-! ## A copy of each block

The offsets where a proof picks up a run are opcodes of the code, no data of a push. -/

/-- The code reverts with no output from the label of the revert. -/
structure RejectsAt (code : ByteArray) : Prop where
  /-- The code holds the block that reverts. -/
  block : Relocated code reject REJECT REJECT_SHARED 0 1

/-- The code checks a payment from an offset. -/
structure PayAt (code : ByteArray) (start amountAt : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start PAY PAY_SHARED 0 0
  /-- The offset of the amount in the input. -/
  offset : pushData code start 1 = BitVec.ofNat 256 amountAt
  /-- A word holds that offset. -/
  small : amountAt < 2 ^ 256
  /-- Where a proof resumes. -/
  resume : start ∈ opcodePositions code

/-- The code counts a payment of a role from an offset. -/
structure CountAt (code : ByteArray) (start : Nat) (role : Role) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start COUNT COUNT_SHARED 0 0
  /-- The slot that it reads. -/
  readSlot : pushData code (start + 6) 1 = role.countSlot
  /-- The slot that it writes. -/
  writeSlot : pushData code (start + 21) 1 = role.countSlot
  /-- Where a proof resumes: the start, and the write. -/
  resume : ∀ offset ∈ [0, 23], start + offset ∈ opcodePositions code

/-- The code hashes a configuration of a role from an offset. -/
structure DigestAt (code : ByteArray) (start : Nat) (role : Role) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start DIGEST DIGEST_SHARED 0 0
  /-- The domain of the signed message. -/
  domain : pushData code start 32 = role.proofDomain
  /-- The size of the configuration. -/
  configSize : pushData code (start + 39) 1 = BitVec.ofNat 256 role.configSize
  /-- The size of what it hashes. -/
  preimageSize : pushData code (start + 46) 1 = BitVec.ofNat 256 (64 + role.configSize)
  /-- Where a proof resumes. -/
  resume : start ∈ opcodePositions code

/-- The code calls the verifier from an offset. -/
structure VerifyAt (code : ByteArray) (start proofAt : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start VERIFY VERIFY_SHARED 0 0
  /-- The offset of the proof in the input. -/
  offset : pushData code (start + 99) 1 = BitVec.ofNat 256 proofAt
  /-- A word holds that offset. -/
  small : proofAt < 2 ^ 256
  /-- Where a proof resumes: the start, and after the call. -/
  resume : ∀ offset ∈ [0, 135], start + offset ∈ opcodePositions code

/-- The code reads the word of the key of a role in the registry, from an offset. -/
structure LookupAt (code : ByteArray) (start : Nat) (role : Role) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start LOOKUP LOOKUP_SHARED 0 0
  /-- The domain of the registry key. -/
  domain : pushData code start 32 = role.occupancyDomain
  /-- Where a proof resumes: the start, and after the call. -/
  resume : ∀ offset ∈ [0, 105], start + offset ∈ opcodePositions code

/-- The code checks from an offset that the word of the key is 0. -/
structure UnusedAt (code : ByteArray) (start : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start UNUSED UNUSED_SHARED 0 0
  /-- Where a proof resumes. -/
  resume : start ∈ opcodePositions code

/-- The code checks from an offset that the word of the key is 1. -/
structure UsedAt (code : ByteArray) (start : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start USED USED_SHARED 0 0
  /-- Where a proof resumes. -/
  resume : start ∈ opcodePositions code

/-- The code writes the word on its stack to the key in the registry, from an offset. -/
structure WriteAt (code : ByteArray) (start : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start WRITE WRITE_SHARED 0 0
  /-- Where a proof resumes: the start, and after the call. -/
  resume : ∀ offset ∈ [0, 65], start + offset ∈ opcodePositions code

/-- The code logs the start of its input from an offset, and stops. -/
structure RecordAt (code : ByteArray) (start length : Nat) : Prop where
  /-- The code holds the block. -/
  block : Relocated code start RECORD RECORD_SHARED 0 0
  /-- The size of the bytes copied. -/
  copySize : pushData code start 1 = BitVec.ofNat 256 length
  /-- The size of the bytes logged. -/
  logSize : pushData code (start + 5) 1 = BitVec.ofNat 256 length
  /-- It is one of the four sizes of a record. -/
  sizes : length ∈ [49, 69, 109, 117]
  /-- Where a proof resumes. -/
  resume : start ∈ opcodePositions code

/-! ## The copies in the code -/

/-- Checks a copy of a block against the number of the code. -/
local macro "copy_block " number:ident size:ident : tactic => `(tactic|
  exact relocated_ofNat (n := CODE_NUMBER) (size := CODE_SIZE) (b := $number) (bsize := $size)
    (by decide +kernel))

/-- Checks the data of a push on the number of the code. -/
local macro "copy_data" : tactic => `(tactic| (
  rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel)]
  decide +kernel))

/-- Checks a domain, a hash that the kernel has computed, on the number of the code. -/
local macro "copy_domain " hash:ident : tactic => `(tactic| (
  rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by decide +kernel), $hash:ident]
  decide +kernel))

/-- Checks that offsets of the code are opcodes. -/
local macro "copy_resume" : tactic => `(tactic| (
  rw [CODE, CodeScan.opcodePositions_ofNat]
  decide +kernel))

/-- The label of the deposits of a role. -/
def depositAt : Role → Nat
  | .validator => validatorDeposit
  | .builder => builderDeposit

/-- The label of the top-ups of a role. -/
def topUpAt : Role → Nat
  | .validator => validatorTopUp
  | .builder => builderTopUp

/-- The code reverts from its label. -/
theorem rejects_code : RejectsAt CODE := ⟨by copy_block REJECT_NUMBER REJECT_SIZE⟩

/-- A deposit checks its payment. -/
theorem deposit_pay (role : Role) : PayAt CODE (depositAt role + 11) (1 + role.configSize) := by
  cases role <;>
    exact ⟨by copy_block PAY_NUMBER PAY_SIZE, by copy_data, by decide, by copy_resume⟩

/-- A deposit counts its payment. -/
theorem deposit_count (role : Role) : CountAt CODE (depositAt role + 94) role := by
  cases role <;>
    exact ⟨by copy_block COUNT_NUMBER COUNT_SIZE, by copy_data, by copy_data, by copy_resume⟩

/-- A deposit hashes its configuration. -/
theorem deposit_digest (role : Role) : DigestAt CODE (depositAt role + 118) role := by
  cases role
  · exact ⟨by copy_block DIGEST_NUMBER DIGEST_SIZE, by copy_domain proofDomain_validator,
      by copy_data, by copy_data, by copy_resume⟩
  · exact ⟨by copy_block DIGEST_NUMBER DIGEST_SIZE, by copy_domain proofDomain_builder,
      by copy_data, by copy_data, by copy_resume⟩

/-- A deposit calls the verifier. -/
theorem deposit_verify (role : Role) :
    VerifyAt CODE (depositAt role + 172) (1 + role.configSize + 8) := by
  cases role <;>
    exact ⟨by copy_block VERIFY_NUMBER VERIFY_SIZE, by copy_data, by decide, by copy_resume⟩

/-- A deposit reads the word of its key. -/
theorem deposit_lookup (role : Role) : LookupAt CODE (depositAt role + 323) role := by
  cases role
  · exact ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_validator,
      by copy_resume⟩
  · exact ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_builder,
      by copy_resume⟩

/-- A deposit checks that its key is free. -/
theorem deposit_unused (role : Role) : UnusedAt CODE (depositAt role + 438) := by
  cases role <;> exact ⟨by copy_block UNUSED_NUMBER UNUSED_SIZE, by copy_resume⟩

/-- A deposit marks its key. -/
theorem deposit_write (role : Role) : WriteAt CODE (depositAt role + 448) := by
  cases role <;> exact ⟨by copy_block WRITE_NUMBER WRITE_SIZE, by copy_resume⟩

/-- A deposit logs its record. -/
theorem deposit_record (role : Role) :
    RecordAt CODE (depositAt role + 520) (1 + role.configSize + 8) := by
  cases role <;>
    exact ⟨by copy_block RECORD_NUMBER RECORD_SIZE, by copy_data, by copy_data, by decide,
      by copy_resume⟩

/-- A top-up checks its payment. -/
theorem topUp_pay (role : Role) : PayAt CODE (topUpAt role + 10) 41 := by
  cases role <;>
    exact ⟨by copy_block PAY_NUMBER PAY_SIZE, by copy_data, by decide, by copy_resume⟩

/-- A top-up counts its payment. -/
theorem topUp_count (role : Role) : CountAt CODE (topUpAt role + 93) role := by
  cases role <;>
    exact ⟨by copy_block COUNT_NUMBER COUNT_SIZE, by copy_data, by copy_data, by copy_resume⟩

/-- A top-up reads the word of its key. -/
theorem topUp_lookup (role : Role) : LookupAt CODE (topUpAt role + 117) role := by
  cases role
  · exact ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_validator,
      by copy_resume⟩
  · exact ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_builder,
      by copy_resume⟩

/-- A top-up checks that its key is used. -/
theorem topUp_used (role : Role) : UsedAt CODE (topUpAt role + 232) := by
  cases role <;> exact ⟨by copy_block USED_NUMBER USED_SIZE, by copy_resume⟩

/-- A top-up logs its record. -/
theorem topUp_record (role : Role) : RecordAt CODE (topUpAt role + 243) 49 := by
  cases role <;>
    exact ⟨by copy_block RECORD_NUMBER RECORD_SIZE, by copy_data, by copy_data, by decide,
      by copy_resume⟩

/-- A reservation reads the word of its key. -/
theorem preregister_lookup : LookupAt CODE (preregister + 19) .validator :=
  ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_validator,
    by copy_resume⟩

/-- A reservation checks that its key is free. -/
theorem preregister_unused : UnusedAt CODE (preregister + 134) :=
  ⟨by copy_block UNUSED_NUMBER UNUSED_SIZE, by copy_resume⟩

/-- A reservation hashes its configuration. -/
theorem preregister_digest : DigestAt CODE (preregister + 142) .validator :=
  ⟨by copy_block DIGEST_NUMBER DIGEST_SIZE, by copy_domain proofDomain_validator, by copy_data,
    by copy_data, by copy_resume⟩

/-- A reservation calls the verifier. -/
theorem preregister_verify : VerifyAt CODE (preregister + 209) 109 :=
  ⟨by copy_block VERIFY_NUMBER VERIFY_SIZE, by copy_data, by decide, by copy_resume⟩

/-- A reservation writes the word of its key. -/
theorem preregister_write : WriteAt CODE (preregister + 364) :=
  ⟨by copy_block WRITE_NUMBER WRITE_SIZE, by copy_resume⟩

/-- A reservation logs its configuration. -/
theorem preregister_record : RecordAt CODE (preregister + 436) 109 :=
  ⟨by copy_block RECORD_NUMBER RECORD_SIZE, by copy_data, by copy_data, by decide, by copy_resume⟩

/-- A finalization checks its payment. -/
theorem finalize_pay : PayAt CODE (finalize + 10) 109 :=
  ⟨by copy_block PAY_NUMBER PAY_SIZE, by copy_data, by decide, by copy_resume⟩

/-- A finalization counts its payment. -/
theorem finalize_count : CountAt CODE (finalize + 93) .validator :=
  ⟨by copy_block COUNT_NUMBER COUNT_SIZE, by copy_data, by copy_data, by copy_resume⟩

/-- A finalization reads the word of its key. -/
theorem finalize_lookup : LookupAt CODE (finalize + 117) .validator :=
  ⟨by copy_block LOOKUP_NUMBER LOOKUP_SIZE, by copy_domain occupancyDomain_validator,
    by copy_resume⟩

/-- A finalization hashes its configuration. -/
theorem finalize_digest : DigestAt CODE (finalize + 232) .validator :=
  ⟨by copy_block DIGEST_NUMBER DIGEST_SIZE, by copy_domain proofDomain_validator, by copy_data,
    by copy_data, by copy_resume⟩

/-- A finalization marks its key. -/
theorem finalize_write : WriteAt CODE (finalize + 310) :=
  ⟨by copy_block WRITE_NUMBER WRITE_SIZE, by copy_resume⟩

/-! ## The offsets of the handlers -/

/-- The offsets of the handlers where a proof resumes outside the blocks. -/
theorem mem_opcodePositions : ∀ offset ∈ [0, validatorDeposit, builderDeposit, validatorTopUp,
      builderTopUp, resetCounts, setInhibited, validatorCapacity, builderCapacity, preregister,
      finalize,
      -- The writes of the system calls.
      resetCounts + 33, resetCounts + 34, resetCounts + 37, resetCounts + 38,
      setInhibited + 10, setInhibited + 54, setInhibited + 55,
      -- The reads of the capacity.
      validatorCapacity + 10, builderCapacity + 10, returnWord,
      -- The checks of a digest, and the last lines of a finalization.
      preregister + 11, preregister + 196, preregister + 360, finalize + 286, finalize + 382,
      -- The push of the word 1 before a write.
      depositAt .validator + 446, depositAt .builder + 446],
    offset ∈ opcodePositions CODE := by
  copy_resume

end DepositFv
