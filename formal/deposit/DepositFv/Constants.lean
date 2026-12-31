module

public import DepositFv.Spec

/-!
# The words that the code pushes for the labels

- The specification names each domain by the Keccak-256 hash of a label.
- The code pushes the hash itself, so the kernel computes each hash once here.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (U256)

/-- The proof domain of a validator, as the code pushes it. -/
theorem proofDomain_validator : Role.validator.proofDomain =
    0xb0f0d2ab54a16122bdbe047d9f993ba768f46682d9dfc36ff8d89c05d7f6894f#256 := by
  decide +kernel

/-- The proof domain of a builder, as the code pushes it. -/
theorem proofDomain_builder : Role.builder.proofDomain =
    0xe4b335fdd51eb933d93ea99191de8178000ef9fd50e7eef8671c443bbe1d553d#256 := by
  decide +kernel

/-- The occupancy domain of a validator, as the code pushes it. -/
theorem occupancyDomain_validator : Role.validator.occupancyDomain =
    0x0cb03c2d6174f18f6461a7fcfd0536121e74e124510dc15e4173515544925f6e#256 := by
  decide +kernel

/-- The occupancy domain of a builder, as the code pushes it. -/
theorem occupancyDomain_builder : Role.builder.occupancyDomain =
    0x4342c313adf273a4dd352e79920bfb7421e426081b12b8309fb1ad7b2bec8872#256 := by
  decide +kernel

/-- The selector of the verifier, `0xde8f50a1`. -/
theorem verifySelector_eq : VERIFY_SELECTOR = ⟨#[0xde, 0x8f, 0x50, 0xa1]⟩ := by
  decide +kernel

end DepositFv
