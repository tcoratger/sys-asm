import Lake
open Lake DSL

package «deposit-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "0f9c7b10b35f90bcc0d9442d449f491deff24a94"

-- The proof of the System Registry, which the contract calls.
require «system-registry-formal» from git "https://github.com/tcoratger/sys-asm" @ "b727ba7bd47580055af4d5f3cbf5d2d98528662a" / "formal" / "system-registry"

@[default_target]
lean_lib DepositFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true
  -- No variable is bound implicitly.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The checks of the statements and of their axioms. -/
lean_lib Checks where
  roots := #[`DepositChecks]
  requiresModuleSystem := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
