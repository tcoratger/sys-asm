module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode
public import EthLib.Cryptography.Hash.Keccak

/-!
# Kernel checks on a code held as one number

- The kernel reads a byte of such a code with one shift of the number.
- A scan or a hash of the byte array instead builds the array, then walks it for each byte.
- So the opcode positions and Keccak-256 of a code are restated here on the number.
-/

@[expose] public section

namespace PqRegistrationsFv.CodeScan

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak (Lanes4 keccakF)

/-- The opcode positions from `pc` of the code that the number holds, in at most `fuel` steps. -/
def positionsFrom (n size : Nat) : (fuel pc : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, pc =>
    if pc < size then pc :: positionsFrom n size fuel (NatCode.nextPc n size pc) else []

/-- The opcode positions from `pc` of the code are those read on its number. -/
theorem opcodePositionsFrom_ofNat (n size : Nat) : ∀ fuel pc,
    opcodePositionsFrom (NatCode.ofNat n size) fuel pc = positionsFrom n size fuel pc
  | 0, _ => rfl
  | fuel + 1, pc => by
    simp only [opcodePositionsFrom, positionsFrom, NatCode.size_ofNat, NatCode.nextOpcode_ofNat,
      opcodePositionsFrom_ofNat n size fuel]

/-- The opcode positions of the code are those read on its number. -/
theorem opcodePositions_ofNat (n size : Nat) :
    opcodePositions (NatCode.ofNat n size) = positionsFrom n size size 0 := by
  rw [opcodePositions, NatCode.size_ofNat, opcodePositionsFrom_ofNat]

/-- The lane of the 8 bytes of the code from `i`, least significant first, read on its number. -/
def natLane (n size i : Nat) : UInt64 :=
  (NatCode.natByte n size i).toUInt64 |||
  (NatCode.natByte n size (i + 1)).toUInt64 <<< 8 |||
  (NatCode.natByte n size (i + 2)).toUInt64 <<< 16 |||
  (NatCode.natByte n size (i + 3)).toUInt64 <<< 24 |||
  (NatCode.natByte n size (i + 4)).toUInt64 <<< 32 |||
  (NatCode.natByte n size (i + 5)).toUInt64 <<< 40 |||
  (NatCode.natByte n size (i + 6)).toUInt64 <<< 48 |||
  (NatCode.natByte n size (i + 7)).toUInt64 <<< 56

/-- Keccak-256 of the code, with its lanes read on its number. -/
def natKeccak256 (n size : Nat) : Vector UInt8 32 :=
  Lanes4.bytes (Id.run (EthLib.Cryptography.Hash.Keccak.Internal.keccak256Read
    (fun S => pure (keccakF S)) size (natLane n size)))

/-- Keccak-256 of the code is the hash with its lanes read on its number. -/
theorem keccak256_ofNat (n size : Nat) :
    EthLib.Cryptography.Hash.Keccak.keccak256 (NatCode.ofNat n size) = natKeccak256 n size := by
  -- Each lane of the code is the lane of its number, bytes past the end included.
  have hlane : EthLib.Cryptography.Hash.Keccak.Internal.laneAt (NatCode.ofNat n size) =
      natLane n size := by
    funext i
    simp only [EthLib.Cryptography.Hash.Keccak.Internal.laneAt, NatCode.byteAtOrZero_ofNat,
      natLane]
  unfold EthLib.Cryptography.Hash.Keccak.keccak256 EthLib.Cryptography.Hash.Keccak.keccak256With
    EthLib.Cryptography.Hash.Keccak.keccak256ToLanesWith
  rw [NatCode.size_ofNat, hlane]
  rfl

end PqRegistrationsFv.CodeScan
