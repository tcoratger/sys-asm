module

/-!
# The offsets of the labels of the two runtime codes

- `formal/tools/generate-code.py` writes this file from `src/` and `bytecode/`.
- The proofs name each jump destination here, so a change of the code moves no literal.
-/

@[expose] public section

namespace PqRegistrationsFv

/-- The offset of the label `handle_registration` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.handleRegistration : Nat := 0x64

/-- The offset of the label `enqueue` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.enqueue : Nat := 0x113

/-- The offset of the label `read_requests` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.readRequests : Nat := 0x15a

/-- The offset of the label `begin_loop` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.beginLoop : Nat := 0x176

/-- The offset of the label `accum_loop` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.accumLoop : Nat := 0x178

/-- The offset of the label `update_head` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.updateHead : Nat := 0x1d4

/-- The offset of the label `reset_queue` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.resetQueue : Nat := 0x1e6

/-- The offset of the label `clear_inhibitor` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.clearInhibitor : Nat := 0x1f1

/-- The offset of the label `set_inhibitor` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.setInhibitor : Nat := 0x1fa

/-- The offset of the label `revert` of `src/pq_validator_registrations/main.eas`. -/
def Validator.Layout.revert : Nat := 0x21f

/-- The offset of the label `read_requests` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.readRequests : Nat := 0x12f

/-- The offset of the label `begin_loop` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.beginLoop : Nat := 0x14b

/-- The offset of the label `accum_loop` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.accumLoop : Nat := 0x14d

/-- The offset of the label `update_head` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.updateHead : Nat := 0x18e

/-- The offset of the label `reset_queue` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.resetQueue : Nat := 0x1a0

/-- The offset of the label `clear_inhibitor` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.clearInhibitor : Nat := 0x1ab

/-- The offset of the label `set_inhibitor` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.setInhibitor : Nat := 0x1b4

/-- The offset of the label `revert` of `src/pq_builder_registrations/main.eas`. -/
def Builder.Layout.revert : Nat := 0x1d9

end PqRegistrationsFv
