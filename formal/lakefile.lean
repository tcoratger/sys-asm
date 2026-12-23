import Lake
open Lake DSL

package «sys-asm-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "56321120cede086a67e56edbe922eef3b9dbc2b0"
-- EthLib's VCVio and its PolyFun, which the scheme of the verifier also builds against.
require PolyFun from git "https://github.com/Verified-zkEVM/PolyFun" @
  "7f64d8b21a0e52d5f84b1a9477e9e65e44edf429"
require VCVio from git "https://github.com/Verified-zkEVM/VCVio.git" @
  "de1c84d6a948a3f7f6b379d94dd4358904188b34"
-- The proof of the leanXMSS verifier, and through it the scheme it accepts by.
require «leanxmss-evm-formal» from git "https://github.com/ethereum/lean-xmss" @
  "8bedcdabbcb9a7084dbc0fc69b55c857289c2e6e" / "evm" / "formal"

@[default_target]
lean_lib PqRegistrationsFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true
  -- Every name is bound.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The checks of the statements and of their axioms.

Their modules are under `PqRegistrationsChecks`, since the proof of the verifier has `Checks` too. -/
lean_lib Checks where
  roots := #[`PqRegistrationsChecks]
  requiresModuleSystem := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
