module

public import SystemRegistryFv.Spec

/-!
# What the README asks of the deposit contract

A call depends on its input, value and caller, the address of the contract, and the chain ID.

It also depends on the answers of the verifier and on two storages.

The two storages are those of the deposit contract and of the System Registry.

The source is the [README][readme] of the draft, from sys-asm pull request 67.

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (U256 Address byteAtOrZero)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Execution.Evm (SYSTEM_ADDRESS wordBytes keccak)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (valueSlot authoritySlot)

/-! ## Constants -/

/-- The address of the verifier that the contract calls, from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def VERIFIER_ADDRESS : Address := EthLib.Base.Address.ofNat 0x0435cdb9d078c10dd7bf49838f916c1a260c8483

/-- The address of the System Registry, provisional in the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def REGISTRY_ADDRESS : Address := EthLib.Base.Address.ofNat 0x8395

/-- The least amount of a payment, 1 ETH in gwei, from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#draft-izar-deposit-contract -/
def MIN_AMOUNT_GWEI : Nat := 1000000000

/-- The wei in one gwei, from [`deposit.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/deposit.eas#L57 -/
def WEI_PER_GWEI : Nat := 1000000000

/-- The payments that a role admits in one block, 64, from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def CAPACITY : Nat := 64

/-- The slot of the inhibitor, whose word is 0 when admission is open, from [`deposit.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/deposit.eas#L17 -/
def INHIBITED_SLOT : U256 := 0

/-- The registry word of a used key, from [`main.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/main.eas#L13 -/
def OCCUPIED : U256 := 1

/-- The size of a leanXMSS proof, 2,264 bytes, from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#draft-izar-deposit-contract -/
def PROOF_SIZE : Nat := 2264

/-- The word of the Keccak-256 hash of a label in UTF-8. -/
def labelHash (label : String) : U256 := keccak label.toUTF8

/-- The selector of `verify(bytes,bytes,bytes)`, the call in [`deposit.eas`][source].

It is the first four bytes of the Keccak-256 hash of the signature, by the [ABI][abi].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/deposit.eas#L46
[abi]: https://docs.soliditylang.org/en/v0.8.30/abi-spec.html#function-selector -/
def VERIFY_SELECTOR : ByteArray :=
  (wordBytes (labelHash "verify(bytes,bytes,bytes)")).extract 0 4

/-! ## Roles -/

/-- The two kinds of key: one of a validator, the other of a builder. -/
inductive Role where
  /-- A validator of the consensus layer. -/
  | validator
  /-- A builder of the consensus layer. -/
  | builder
deriving DecidableEq

namespace Role

/-- The size of the configuration, the record of a deposit without its amount.

- Validator: a key of 40 bytes, a VRF root of 40, an address of 20, and a balance limit of 8.
- Builder: a key of 40 bytes and an address of 20.

The sizes are those of the table of the [README][readme], less the 8 bytes of the amount.

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#draft-izar-deposit-contract -/
def configSize : Role → Nat
  | validator => 108
  | builder => 60

/-- The domain of the message that the proof signs, from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def proofDomain : Role → U256
  | validator => labelHash "PQ validator deposit v1"
  | builder => labelHash "PQ builder deposit v1"

/-- The domain of the registry key of a deposit key.

Its label comes from [`deposit.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/deposit.eas#L41-L42 -/
def occupancyDomain : Role → U256
  | validator => labelHash "PQ validator key occupancy v1"
  | builder => labelHash "PQ builder key occupancy v1"

/-- The slot that counts the payments of the role in the block, from [`deposit.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/deposit.eas#L18-L19 -/
def countSlot : Role → U256
  | validator => 1
  | builder => 2

end Role

/-! ## Requests -/

/-- The seven kinds of call, with the fields that their inputs hold. -/
inductive Request where
  /-- `0x07` and `0x08`: a deposit with a proof. -/
  | deposit (role : Role) (config amount proof : ByteArray)
  /-- `0x09` and `0x0a`: a payment for a used key, with no proof. -/
  | topUp (role : Role) (key amount : ByteArray)
  /-- `0x0b`: the reservation of a validator configuration, with a proof and no payment. -/
  | preregister (config proof : ByteArray)
  /-- `0x0c`: the payment of a reserved configuration, with no proof. -/
  | finalize (config amount : ByteArray)
  /-- `0x80`: the system caller stops or opens admission. -/
  | setInhibited (inhibited : Bool)
  /-- `0x81` and `0x82`: read how many payments the role still admits in the block. -/
  | capacity (role : Role)
  /-- The empty input: the system caller resets both counts, before the transactions of a block. -/
  | resetCounts

/-- The request that an input encodes: a tag, then fields of their exact sizes.

The tags come from the [table][table], the [preregistration][prereg] and the [controls][controls].

[table]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#draft-izar-deposit-contract
[prereg]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#optional-validator-preregistration
[controls]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def decode (input : ByteArray) : Option Request :=
  let tag := byteAtOrZero input 0
  -- The tag has 1 byte, a key 40, and an amount 8.
  let deposit (role : Role) : Option Request :=
    let amountAt := 1 + role.configSize
    if input.size = amountAt + 8 + PROOF_SIZE then
      some (.deposit role (input.extract 1 amountAt) (input.extract amountAt (amountAt + 8))
        (input.extract (amountAt + 8) (amountAt + 8 + PROOF_SIZE)))
    else none
  let topUp (role : Role) : Option Request :=
    if input.size = 49 then some (.topUp role (input.extract 1 41) (input.extract 41 49)) else none
  -- A validator configuration has 108 bytes.
  if input.size = 0 then some .resetCounts
  else if tag = 0x07 then deposit .validator
  else if tag = 0x08 then deposit .builder
  else if tag = 0x09 then topUp .validator
  else if tag = 0x0a then topUp .builder
  else if tag = 0x0b ∧ input.size = 109 + PROOF_SIZE then
    some (.preregister (input.extract 1 109) (input.extract 109 (109 + PROOF_SIZE)))
  else if tag = 0x0c ∧ input.size = 117 then
    some (.finalize (input.extract 1 109) (input.extract 109 117))
  -- The flag is the byte 0 or 1.
  else if tag = 0x80 ∧ input.size = 2 ∧ byteAtOrZero input 1 = 0 then some (.setInhibited false)
  else if tag = 0x80 ∧ input.size = 2 ∧ byteAtOrZero input 1 = 1 then some (.setInhibited true)
  else if tag = 0x81 ∧ input.size = 1 then some (.capacity .validator)
  else if tag = 0x82 ∧ input.size = 1 then some (.capacity .builder)
  else none

/-! ## Payments and keys -/

/-- The key: the first 40 bytes of a configuration, by the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#draft-izar-deposit-contract -/
def keyOf (config : ByteArray) : ByteArray := config.extract 0 40

/-- The amount in gwei, a little-endian number of 8 bytes. -/
def gweiOf (amount : ByteArray) : Nat :=
  ofLE (Vector.ofFn fun i : Fin 8 => byteAtOrZero amount i)

/-- The payment is right: at least 1 ETH, and the value is exactly the amount. -/
def Paid (amount : ByteArray) (value : U256) : Prop :=
  MIN_AMOUNT_GWEI ≤ gweiOf amount ∧ value.toNat = gweiOf amount * WEI_PER_GWEI

/-- What the registry key of a deposit key hashes: the domain of its role, then the key. -/
def occupancyInput (role : Role) (key : ByteArray) : ByteArray :=
  wordBytes role.occupancyDomain ++ key

/-- The registry key that holds the state of a deposit key in a role.

It is the hash of the role domain, then the 40-byte key, by [`main.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/main.eas#L20-L27 -/
def occupancyKey (role : Role) (key : ByteArray) : U256 :=
  keccak (occupancyInput role key)

/-- The registry slot that holds the state of a deposit key in a role. -/
def keySlot (role : Role) (key : ByteArray) : U256 := valueSlot (occupancyKey role key)

/-! ## The call of the verifier -/

/-- What the digest of a configuration hashes. -/
def digestInput (role : Role) (chainId : U256) (config : ByteArray) : ByteArray :=
  wordBytes role.proofDomain ++ wordBytes chainId ++ config

/-- The digest of a configuration: the hash of the role domain, the chain ID and its bytes.

It comes from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def configDigest (role : Role) (chainId : U256) (config : ByteArray) : U256 :=
  keccak (digestInput role chainId config)

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- One `bytes` argument in the ABI: its length as a word, then its bytes, zero-padded to 32. -/
def abiBytes (bytes : ByteArray) : ByteArray :=
  wordBytes (BitVec.ofNat 256 bytes.size) ++ bytes ++ zeros ((32 - bytes.size % 32) % 32)

/-- The calldata of `verify(key, message, proof)` in the standard [ABI encoding][abi].

The selector, then one offset word per argument, counted from the end of the selector.

Then each argument, in order.

[abi]: https://docs.soliditylang.org/en/v0.8.30/abi-spec.html#use-of-dynamic-types -/
def verifyCalldata (key message proof : ByteArray) : ByteArray :=
  -- The head holds three words, so the first argument starts 96 bytes after the selector.
  let keyAt := 3 * 32
  let messageAt := keyAt + (abiBytes key).size
  let proofAt := messageAt + (abiBytes message).size
  VERIFY_SELECTOR ++ wordBytes (BitVec.ofNat 256 keyAt) ++ wordBytes (BitVec.ofNat 256 messageAt) ++
    wordBytes (BitVec.ofNat 256 proofAt) ++ abiBytes key ++ abiBytes message ++ abiBytes proof

/-- The calldata that asks the verifier about the proof of a configuration.

The message has 40 bytes: the digest, then eight zero bytes, by the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def verifierInput (role : Role) (chainId : U256) (config proof : ByteArray) : ByteArray :=
  verifyCalldata (keyOf config) (wordBytes (configDigest role chainId config) ++ zeros 8) proof

/-! ## What the contract accepts -/

/-- What a call says besides its input, and the answers of the verifier. -/
structure CallContext where
  /-- The calldata that the verifier accepts. -/
  verified : ByteArray → Prop
  /-- The chain ID. -/
  chainId : U256
  /-- The value of the call. -/
  value : U256
  /-- The caller. -/
  caller : Address
  /-- The address of the deposit contract, which writes to the registry. -/
  self : Address

/-- The storages of the deposit contract and of the System Registry. -/
structure Storages where
  /-- The storage of the deposit contract. -/
  own : U256 → U256
  /-- The storage of the System Registry. -/
  registry : U256 → U256

/-- Admission is open: the word of the inhibitor is 0. -/
def Storages.Open (storages : Storages) : Prop := storages.own INHIBITED_SLOT = 0

/-- The role admits one more payment in the block. -/
def Storages.Admits (storages : Storages) (role : Role) : Prop :=
  storages.Open ∧ (storages.own role.countSlot).toNat < CAPACITY

/-- The registry lets an address write. -/
def Storages.Grants (storages : Storages) (writer : Address) : Prop :=
  storages.registry (authoritySlot writer) = 1

/-- **What the contract asks of each request**, by the [README][readme].

A digest must be above 1, by [this check][digest].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md
[digest]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/preregistrations.eas#L32-L39 -/
def Request.Accepted (context : CallContext) (storages : Storages) : Request → Prop
  | .deposit role config amount proof =>
    Paid amount context.value ∧ storages.Admits role ∧
      context.verified (verifierInput role context.chainId config proof) ∧
      -- The key is free, and the contract may mark it.
      storages.registry (keySlot role (keyOf config)) = 0 ∧ storages.Grants context.self
  | .topUp role key amount =>
    Paid amount context.value ∧ storages.Admits role ∧
      storages.registry (keySlot role key) = OCCUPIED
  | .preregister config proof =>
    context.value = 0 ∧ storages.Open ∧
      storages.registry (keySlot .validator (keyOf config)) = 0 ∧
      -- The digest is no reserved word: neither the free word 0 nor the used word 1.
      OCCUPIED.toNat < (configDigest .validator context.chainId config).toNat ∧
      context.verified (verifierInput .validator context.chainId config proof) ∧
      storages.Grants context.self
  | .finalize config amount =>
    Paid amount context.value ∧ storages.Admits .validator ∧
      OCCUPIED.toNat < (configDigest .validator context.chainId config).toNat ∧
      -- The key is reserved for this very configuration.
      storages.registry (keySlot .validator (keyOf config)) =
        configDigest .validator context.chainId config ∧
      storages.Grants context.self
  | .setInhibited _ | .resetCounts => context.value = 0 ∧ context.caller = SYSTEM_ADDRESS
  | .capacity _ => context.value = 0

/-! ## What an accepted request does -/

/-- Whether a request writes to storage: all do but the read of the capacity. -/
def Request.writes : Request → Bool
  | .capacity _ => false
  | _ => true

/-- One more payment of a role in the block. -/
def Storages.count (storages : Storages) (role : Role) : Storages :=
  { storages with
    own := setSlot storages.own role.countSlot (storages.own role.countSlot + 1) }

/-- A new word for a deposit key in a role. -/
def Storages.setKey (storages : Storages) (role : Role) (key : ByteArray) (word : U256) :
    Storages :=
  { storages with
    registry := setSlot storages.registry (keySlot role key) word }

/-- **The storages that an accepted request leaves**, by the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md -/
def Request.after (chainId : U256) (storages : Storages) : Request → Storages
  | .deposit role config _ _ => (storages.count role).setKey role (keyOf config) OCCUPIED
  | .topUp role _ _ => storages.count role
  | .preregister config _ =>
    storages.setKey .validator (keyOf config) (configDigest .validator chainId config)
  | .finalize config _ => (storages.count .validator).setKey .validator (keyOf config) OCCUPIED
  | .setInhibited inhibited =>
    { storages with
      own := setSlot storages.own INHIBITED_SLOT (if inhibited then 1 else 0) }
  | .capacity _ => storages
  | .resetCounts =>
    { storages with
      own := setSlot (setSlot storages.own Role.validator.countSlot 0) Role.builder.countSlot 0 }

/-- **The log of an accepted request**, or none: a tag, then the record.

A finalization logs the same bytes as a deposit, by the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#optional-validator-preregistration -/
def Request.log : Request → Option ByteArray
  | .deposit .validator config amount _ => some (⟨#[0x07]⟩ ++ config ++ amount)
  | .deposit .builder config amount _ => some (⟨#[0x08]⟩ ++ config ++ amount)
  | .topUp .validator key amount => some (⟨#[0x09]⟩ ++ key ++ amount)
  | .topUp .builder key amount => some (⟨#[0x0a]⟩ ++ key ++ amount)
  | .preregister config _ => some (⟨#[0x0b]⟩ ++ config)
  | .finalize config amount => some (⟨#[0x07]⟩ ++ config ++ amount)
  | .setInhibited _ | .capacity _ | .resetCounts => none

/-- **What an accepted request returns**: a word for the read of the capacity, or nothing.

The word is 0 when admission is stopped, and otherwise what is left of the 64 payments.

The subtraction is modulo `2^256`, for a count above 64 that no payment reaches.

It comes from the [README][readme].

[readme]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md#admission-controls -/
def Request.output (storages : Storages) : Request → ByteArray
  | .capacity role =>
    let left := BitVec.ofNat 256 CAPACITY - storages.own role.countSlot
    wordBytes (if storages.own INHIBITED_SLOT = 0 then left else 0)
  | _ => .empty

/-- The storage of the contract after its creation: admission is stopped, by [`ctor.eas`][source].

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/ctor.eas#L7-L9 -/
def initialStorage : U256 → U256 := setSlot (fun _ => 0) INHIBITED_SLOT 1

end DepositFv
