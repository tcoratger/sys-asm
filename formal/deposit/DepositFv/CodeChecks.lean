module

public import DepositFv.Copies
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach

/-!
# Kernel checks on the opcodes of the code

- A run of the code carries from one gas counter to the meter of any fork.
- The code is not a delegation indicator.
-/

@[expose] public section

namespace DepositFv

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open SystemRegistryFv (CodeScan.opcodePositions_ofNat)

/-- A run of the code carries from one gas counter to any meter. -/
theorem supportedCode_CODE : SupportedCode CODE = true := by
  simp only [SupportedCode, CODE, CodeScan.opcodePositions_ofNat, NatCode.byteAtOrZero_ofNat]
  decide +kernel

/-- The code is not a delegation indicator. -/
theorem delegatedAddress_CODE : delegatedAddress CODE = none := by
  simp [delegatedAddress, isValidDelegation, CODE, CODE_SIZE, NatCode.size_ofNat, DELEGATION_SIZE]

end DepositFv
