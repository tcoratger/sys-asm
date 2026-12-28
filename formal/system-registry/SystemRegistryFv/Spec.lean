module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# What the System Registry draft asks of the contract

A call of the registry is a function of the storage and of the call.

The source is the draft [System Registry][registry], from EIPs pull request 13053.

The state gas of a write comes from EIP-8037, as the draft sets no gas rule.

[registry]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm (SYSTEM_ADDRESS wordBytes keccak loadWord sstoreStateGas
  sstoreStateRefill)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

/-! ## Constants -/

/-- The domain word of the value slots, 0.

It is `VALUE_DOMAIN` of the [storage section][storage].

[storage]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#storage-and-access -/
def VALUE_DOMAIN : U256 := 0

/-- The domain word of the authority slots, 1.

It is `AUTHORITY_DOMAIN` of the [storage section][storage].

[storage]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#storage-and-access -/
def AUTHORITY_DOMAIN : U256 := 1

/-- The selector of `getValue(bytes32)`, `0x69843940`, from the [interface][interface].

[interface]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#interface -/
def GET_VALUE_SELECTOR : ByteArray := ⟨#[0x69, 0x84, 0x39, 0x40]⟩

/-- The selector of `setValue(bytes32,bytes32)`, `0x15459db9`, from the [interface][interface].

[interface]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#interface -/
def SET_VALUE_SELECTOR : ByteArray := ⟨#[0x15, 0x45, 0x9d, 0xb9]⟩

/-- The selector of `setAuthority(address,bool)`, `0xb5f0d35c`, from the [interface][interface].

[interface]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#interface -/
def SET_AUTHORITY_SELECTOR : ByteArray := ⟨#[0xb5, 0xf0, 0xd3, 0x5c]⟩

/-! ## Slots -/

/-- The slot of a key in a domain: Keccak-256 of the key word, then the domain word. -/
def slotOf (key domain : U256) : U256 := keccak (wordBytes key ++ wordBytes domain)

/-- The slot of the value of a key.

It is `valueSlot` of the [storage section][storage].

[storage]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#storage-and-access -/
def valueSlot (key : U256) : U256 := slotOf key VALUE_DOMAIN

/-- The slot of the grant of a writer, whose address is zero-extended to a word.

It is `authoritySlot` of the [storage section][storage].

[storage]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#storage-and-access -/
def authoritySlot (writer : Address) : U256 := slotOf writer.toU256 AUTHORITY_DOMAIN

/-! ## A call -/

/-- The three calls of the registry, with their arguments. -/
inductive Request where
  /-- `getValue(key)`: read a value. -/
  | getValue (key : U256)
  /-- `setValue(key, value)`: write a value, as an enabled writer. -/
  | setValue (key value : U256)
  /-- `setAuthority(writer, enabled)`: grant or revoke write access, as the system caller. -/
  | setAuthority (writer : Address) (enabled : Bool)

/-- The request that an input encodes, by the static Solidity ABI of the [interface][interface].

The selector and the length are exact.

The word of an address has 96 high bits of zero, and the word of a Boolean is 0 or 1.

[interface]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#interface -/
def decode (input : ByteArray) : Option Request :=
  let selector := input.extract 0 4
  -- The two argument words follow the selector.
  let first := loadWord input 4 32
  let second := loadWord input 36 32
  if selector = GET_VALUE_SELECTOR ∧ input.size = 36 then some (.getValue first)
  else if selector = SET_VALUE_SELECTOR ∧ input.size = 68 then some (.setValue first second)
  else if selector = SET_AUTHORITY_SELECTOR ∧ input.size = 68 ∧
      first.toNat < 2 ^ 160 ∧ second.toNat < 2 then
    some (.setAuthority (EthLib.Base.Address.ofNat first.toNat) (second.toNat = 1))
  else none

/-- The one write of a request, when the caller may make it: the slot and its new word.

A read has none, and any caller may make it. -/
def Request.write (caller : Address) (read : U256 → U256) :
    Request → Option (Option (U256 × U256))
  | .getValue _ => some none
  -- The grant word of the caller must be exactly 1.
  | .setValue key value =>
    if read (authoritySlot caller) = 1 then some (some (valueSlot key, value)) else none
  -- Only the system caller manages grants, and a grant is the word 1.
  | .setAuthority writer enabled =>
    if caller = SYSTEM_ADDRESS then
      some (some (authoritySlot writer, if enabled then 1 else 0)) else none

/-- What a request returns: one word for a read, nothing for a write. -/
def Request.output (read : U256 → U256) : Request → ByteArray
  | .getValue key => wordBytes (read (valueSlot key))
  | .setValue _ _ => .empty
  | .setAuthority _ _ => .empty

/-- What a call that succeeds does: its write, if it has one, and its output. -/
structure Outcome where
  /-- The slot written and its new word. -/
  write : Option (U256 × U256)
  /-- The data returned. -/
  output : ByteArray

/-- The outcome of a call of the registry, or none when the contract rejects it.

It rejects a call with value, an input that encodes no request, and a caller with no right.

It says which calls the [draft][spec] accepts, what they write and what they return.

The theorems on a frame add the rest: no log, empty revert data, and no write in a static frame.

[spec]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#specification -/
def call (caller : Address) (value : U256) (input : ByteArray) (read : U256 → U256) :
    Option Outcome :=
  if value ≠ 0 then none
  else (decode input).bind fun request =>
    (request.write caller read).map fun write => ⟨write, request.output read⟩

/-- The storage after an outcome: only the slot written changes. -/
def Outcome.store (outcome : Outcome) (read : U256 → U256) : U256 → U256 :=
  match outcome.write with
  | none => read
  | some (slot, word) => setSlot read slot word

/-- The state gas of an outcome, by [EIP-8037][eip-8037]: what its write pays, less its refill.

Both depend on the word of the slot before the transaction, its word now, and the new word.

[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level -/
def Outcome.stateGas (fork : Fork) (original read : U256 → U256) (outcome : Outcome) : Int :=
  match outcome.write with
  | none => 0
  | some (slot, word) =>
    (sstoreStateGas fork (original slot) (read slot) word : Int) -
      sstoreStateRefill fork (original slot) (read slot) word

/-- The storage that the constructor leaves on empty storage: the grant of the system caller.

It is the initial state of the [deployment section][deployment].

[deployment]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#deployment-and-migration -/
def initialStorage : U256 → U256 := setSlot (fun _ => 0) (authoritySlot SYSTEM_ADDRESS) 1

end SystemRegistryFv
