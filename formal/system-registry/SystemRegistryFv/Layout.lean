module

/-!
# The offsets of the labels of the runtime code

- `tools/generate-code.py` writes this file from `src/` and `bytecode/`.
- The proofs name each jump destination here, so a change of the code moves no literal.
-/

@[expose] public section

namespace SystemRegistryFv

/-- The offset of the label `get` of `src/pq_registry/main.eas`. -/
def Layout.get : Nat := 0x29

/-- The offset of the label `set` of `src/pq_registry/main.eas`. -/
def Layout.set : Nat := 0x46

/-- The offset of the label `authority` of `src/pq_registry/main.eas`. -/
def Layout.authority : Nat := 0x74

/-- The offset of the label `reject` of `src/pq_registry/main.eas`. -/
def Layout.reject : Nat := 0xbb

end SystemRegistryFv
