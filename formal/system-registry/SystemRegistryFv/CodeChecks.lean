module

public import SystemRegistryFv.Code
public import SystemRegistryFv.CodeScan
public import EthLib.Execution.Proofs.Evm.Logic.CallMeter
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger

/-!
# Kernel checks on the opcodes of the runtime code

- Its opcodes are monotone in gas: a run with less gas fails, or does the same.
- Its opcodes are ones that a run carries from one gas counter to the state gas meter.
- They include no call, no creation and no SELFDESTRUCT, so the ledger of state gas follows them.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-- Each opcode of the runtime code is monotone in gas. -/
theorem gasMonoCode_CODE : GasMonoCode CODE = true := by
  simp only [GasMonoCode, CODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- A run of the runtime code carries from one gas counter to the state gas meter. -/
theorem supportedCode_CODE : SupportedCode CODE = true :=
  supportedCode_of_gasMonoCode gasMonoCode_CODE

/-- The ledger of state gas follows each opcode of the runtime code. -/
theorem ledgerCode_CODE : LedgerCode CODE = true := by
  simp only [LedgerCode, CODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The runtime code is not a delegation indicator. -/
theorem delegatedAddress_CODE : delegatedAddress CODE = none := by
  simp [delegatedAddress, isValidDelegation, CODE, CODE_SIZE, NatCode.size_ofNat, DELEGATION_SIZE]

end SystemRegistryFv
