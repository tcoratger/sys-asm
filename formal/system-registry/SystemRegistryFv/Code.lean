module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# The bytecodes of the System Registry

- `tools/generate-code.py` writes this file from `bytecode/`, and CI checks it.
- One big-endian number holds each code, so a fact on a byte costs the same everywhere.
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Execution.Evm.Logic

/-- The size of the runtime code: 191 bytes. -/
def CODE_SIZE : Nat := 191

/-- The runtime code as one number, the first byte highest. -/
def CODE_NUMBER : Nat :=
  -- Its SHA-256 is `6ef0d8bff59875a6983eed5a9c416af6eff94a96ab1ce0e721581bfdb505a9b5`.
  0x3460bb575f3560e01c80636984394014602957806315459db91460465763b5f0d35c1460745760bb565b503660241860bb576004355f525f60205260405f20545f5260205ff35b503660441860bb57335f52600160205260405f205460011860bb576024356004355f525f60205260405f2055005b3660441860bb573373fffffffffffffffffffffffffffffffffffffffe1860bb5760043560a01c60bb5760243560011c60bb576024356004355f52600160205260405f2055005b5f5ffd

/-- The runtime code of the System Registry.

It is `bytecode/pq_registry/main.hex`. -/
def CODE : ByteArray :=
  NatCode.ofNat CODE_NUMBER CODE_SIZE

/-- The size of the initcode: 243 bytes. -/
def INITCODE_SIZE : Nat := 243

/-- The initcode as one number, the first byte highest. -/
def INITCODE_NUMBER : Nat :=
  -- Its SHA-256 is `f44890ab36f0c4b84743d98989d6eb563e3e2c78c0c7a7125b30c339b5992931`.
  0x3460305773fffffffffffffffffffffffffffffffffffffffe5f526001602052600160405f205560bf8060345f395ff35b5f5ffd3460bb575f3560e01c80636984394014602957806315459db91460465763b5f0d35c1460745760bb565b503660241860bb576004355f525f60205260405f20545f5260205ff35b503660441860bb57335f52600160205260405f205460011860bb576024356004355f525f60205260405f2055005b3660441860bb573373fffffffffffffffffffffffffffffffffffffffe1860bb5760043560a01c60bb5760243560011c60bb576024356004355f52600160205260405f2055005b5f5ffd

/-- The initcode of the System Registry: a constructor, then the runtime code.

It is `bytecode/pq_registry/ctor.hex`. -/
def INITCODE : ByteArray :=
  NatCode.ofNat INITCODE_NUMBER INITCODE_SIZE

end SystemRegistryFv
