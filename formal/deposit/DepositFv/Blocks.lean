module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# The blocks that the runtime code repeats

- `tools/generate-code.py` writes this file from `bytecode/`.
- A block has zeros for the bytes that differ between its copies, and a mask of the others.
- The proofs check each copy against the code, so nothing here is trusted.
-/

@[expose] public section

namespace DepositFv

open EthLib.Execution.Evm.Logic

/-- The size of the block `PAY`. -/
def PAY_SIZE : Nat := 83

/-- The block `PAY` as one number, the first byte highest. -/
def PAY_NUMBER : Nat :=
  0x60003560c01c66ff00ff00ff00ff8160081c8116911660081b1765ffff0000ffff8160101c8116911660101b1763ffffffff8160201c8116911660201b1780633b9aca001190633b9aca000234181761071d57

/-- The check of the amount against 1 ETH and the value. -/
def PAY : ByteArray := NatCode.ofNat PAY_NUMBER PAY_SIZE

/-- The bytes that every copy of the block `PAY` shares, as one bit per byte. -/
def PAY_SHARED : Nat :=
  0x7fffffffffffffffffffd

/-- The size of the block `COUNT`. -/
def COUNT_SIZE : Nat := 24

/-- The block `COUNT` as one number, the first byte highest. -/
def COUNT_NUMBER : Nat :=
  0x5f5461071d57600054806040111561071d57600101600055

/-- The check of the inhibitor and of the count, then one more payment. -/
def COUNT : ByteArray := NatCode.ofNat COUNT_NUMBER COUNT_SIZE

/-- The bytes that every copy of the block `COUNT` shares, as one bit per byte. -/
def COUNT_SHARED : Nat :=
  0xbfff7f

/-- The size of the block `DIGEST`. -/
def DIGEST_SIZE : Nat := 54

/-- The block `DIGEST` as one number, the first byte highest. -/
def DIGEST_NUMBER : Nat :=
  0x7f00000000000000000000000000000000000000000000000000000000000000005f52466020526000600160403760005f20610a6052

/-- The hash of a configuration, written to memory. -/
def DIGEST : ByteArray := NatCode.ofNat DIGEST_NUMBER DIGEST_SIZE

/-- The bytes that every copy of the block `DIGEST` shares, as one bit per byte. -/
def DIGEST_SHARED : Nat :=
  0x3f7efe00000001

/-- The size of the block `VERIFY`. -/
def VERIFY_SIZE : Nat := 151

/-- The block `VERIFY` as one number, the first byte highest. -/
def VERIFY_NUMBER : Nat :=
  0x7fde8f50a1000000000000000000000000000000000000000000000000000000005f52606060045260c060245261012060445260286064525f60a45260286001608437602860c452610a605160e4525f610104526108d8610124525f610a04526108d860006101443760205f610a245f730435cdb9d078c10dd7bf49838f916c1a260c84835afa153d602018175f516001181761071d57

/-- The call of the verifier, and the check of its answer. -/
def VERIFY : ByteArray := NatCode.ofNat VERIFY_NUMBER VERIFY_SIZE

/-- The bytes that every copy of the block `VERIFY` shares, as one bit per byte. -/
def VERIFY_SHARED : Nat :=
  0x7fffffffffffefffffffffffffffffffffffff

/-- The size of the block `LOOKUP`. -/
def LOOKUP_SIZE : Nat := 115

/-- The block `LOOKUP` as one number, the first byte highest. -/
def LOOKUP_NUMBER : Nat :=
  0x7f00000000000000000000000000000000000000000000000000000000000000005f526028600160203760485f20610a40527f69843940000000000000000000000000000000000000000000000000000000005f52610a40516004526020610ae060245f6183955afa153d6020181761071d57

/-- The hash of a key, and the read of its word in the registry. -/
def LOOKUP : ByteArray := NatCode.ofNat LOOKUP_NUMBER LOOKUP_SIZE

/-- The bytes that every copy of the block `LOOKUP` shares, as one bit per byte. -/
def LOOKUP_SHARED : Nat :=
  0x7fffffffffffffffffffe00000001

/-- The size of the block `UNUSED`. -/
def UNUSED_SIZE : Nat := 8

/-- The block `UNUSED` as one number, the first byte highest. -/
def UNUSED_NUMBER : Nat :=
  0x610ae05161071d57

/-- The check that the word of a key is 0. -/
def UNUSED : ByteArray := NatCode.ofNat UNUSED_NUMBER UNUSED_SIZE

/-- The bytes that every copy of the block `UNUSED` shares, as one bit per byte. -/
def UNUSED_SHARED : Nat :=
  0xff

/-- The size of the block `USED`. -/
def USED_SIZE : Nat := 11

/-- The block `USED` as one number, the first byte highest. -/
def USED_NUMBER : Nat :=
  0x610ae05160011861071d57

/-- The check that the word of a key is 1. -/
def USED : ByteArray := NatCode.ofNat USED_NUMBER USED_SIZE

/-- The bytes that every copy of the block `USED` shares, as one bit per byte. -/
def USED_SHARED : Nat :=
  0x7ff

/-- The size of the block `WRITE`. -/
def WRITE_SIZE : Nat := 72

/-- The block `WRITE` as one number, the first byte highest. -/
def WRITE_NUMBER : Nat :=
  0x6024527f15459db9000000000000000000000000000000000000000000000000000000005f52610a40516004526183953b1561071d575f5f60445f5f6183955af1153d1761071d57

/-- The write of a word to a key in the registry. -/
def WRITE : ByteArray := NatCode.ofNat WRITE_NUMBER WRITE_SIZE

/-- The bytes that every copy of the block `WRITE` shares, as one bit per byte. -/
def WRITE_SHARED : Nat :=
  0xffffffffffffffffff

/-- The size of the block `RECORD`. -/
def RECORD_SIZE : Nat := 10

/-- The block `RECORD` as one number, the first byte highest. -/
def RECORD_NUMBER : Nat :=
  0x60005f5f3760005fa000

/-- The log of the start of the input, and the end of the call. -/
def RECORD : ByteArray := NatCode.ofNat RECORD_NUMBER RECORD_SIZE

/-- The bytes that every copy of the block `RECORD` shares, as one bit per byte. -/
def RECORD_SHARED : Nat :=
  0x3bd

/-- The size of the block `REJECT`. -/
def REJECT_SIZE : Nat := 4

/-- The block `REJECT` as one number, the first byte highest. -/
def REJECT_NUMBER : Nat :=
  0x5b5f5ffd

/-- The revert with no output. -/
def REJECT : ByteArray := NatCode.ofNat REJECT_NUMBER REJECT_SIZE

/-- The bytes that every copy of the block `REJECT` shares, as one bit per byte. -/
def REJECT_SHARED : Nat :=
  0xf

end DepositFv
