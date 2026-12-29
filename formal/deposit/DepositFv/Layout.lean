module

/-!
# The offsets of the labels of the runtime code

- `tools/generate-code.py` writes this file from `src/` and `bytecode/`.
- The proofs name each jump destination here, so a change of the code moves no literal.
-/

@[expose] public section

namespace DepositFv

/-- The offset of the label `validator_deposit` in the runtime code. -/
def validatorDeposit : Nat := 0x57

/-- The offset of the label `builder_deposit` in the runtime code. -/
def builderDeposit : Nat := 0x269

/-- The offset of the label `validator_top_up` in the runtime code. -/
def validatorTopUp : Nat := 0x47b

/-- The offset of the label `builder_top_up` in the runtime code. -/
def builderTopUp : Nat := 0x578

/-- The offset of the label `reset_counts` in the runtime code. -/
def resetCounts : Nat := 0x675

/-- The offset of the label `set_inhibited` in the runtime code. -/
def setInhibited : Nat := 0x69c

/-- The offset of the label `validator_capacity` in the runtime code. -/
def validatorCapacity : Nat := 0x6d4

/-- The offset of the label `builder_capacity` in the runtime code. -/
def builderCapacity : Nat := 0x6f4

/-- The offset of the label `zero_capacity` in the runtime code. -/
def zeroCapacity : Nat := 0x714

/-- The offset of the label `return_word` in the runtime code. -/
def returnWord : Nat := 0x716

/-- The offset of the label `Reject` in the runtime code. -/
def reject : Nat := 0x71d

/-- The offset of the label `Preregister` in the runtime code. -/
def preregister : Nat := 0x721

/-- The offset of the label `Finalize` in the runtime code. -/
def finalize : Nat := 0x8df

end DepositFv
