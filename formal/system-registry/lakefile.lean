import Lake
open Lake DSL

package «system-registry-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "0f9c7b10b35f90bcc0d9442d449f491deff24a94"

@[default_target]
lean_lib SystemRegistryFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true
  -- Every name is bound.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The checks of the statements and of their axioms. -/
lean_lib Checks where
  roots := #[`SystemRegistryChecks]
  requiresModuleSystem := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
