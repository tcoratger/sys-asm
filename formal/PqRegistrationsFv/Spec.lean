module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue

/-!
# What EIP-8483 asks of the two registration contracts

Each operation of the EIP is a function of the storage and of the call.

The source is the pseudocode of [EIP-8483][eip-8483] at the hegota-devnet-2 revision.

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md
-/

@[expose] public section

namespace PqRegistrationsFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm (wordBytes keccak loadWord sstoreStateGas sstoreStateRefill)
open EthLib.Execution.Blocks.RequestQueue (setSlot taken numDequeued)

/-! ## Constants -/

/-- The word of the inhibitor slot while the queue is disabled, `2^256 - 1`.

It is `INHIBITOR` of the [shared constants][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#shared -/
def INHIBITOR : U256 := BitVec.allOnes 256

/-- The address of the leanXMSS verifier, `0xF6CC809047689a1aDf3cee4F53D6F1aA980c8483`.

It is `LEANXMSS_VERIFIER_ADDRESS` of the [shared constants][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#shared -/
def LEANXMSS_VERIFIER_ADDRESS : Address :=
  EthLib.Base.Address.ofNat 0xF6CC809047689a1aDf3cee4F53D6F1aA980c8483

/-- The address of the validator contract, `0x49712d0f0EB49256e45299F9b50F1Df6080A8483`.

It is `VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS` of [EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#validators -/
def VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  EthLib.Base.Address.ofNat 0x49712d0f0EB49256e45299F9b50F1Df6080A8483

/-- The address of the builder contract, `0x6314E499445033fc9Cd5facdde35275e550B8483`.

It is `BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS` of [EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#builders -/
def BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  EthLib.Base.Address.ofNat 0x6314E499445033fc9Cd5facdde35275e550B8483

/-- The most requests that a block takes from either queue, 1,024.

It is `MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK`, and the builder maximum, of
[EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#validators -/
def MAX_REQUESTS_PER_BLOCK : Nat := 1024

/-- `keccak256("leanXMSS validator registration proof of possession v1")`.

It is `VALIDATOR_POP_DOMAIN` of the [pseudocode][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#add-pq-registration-request -/
def VALIDATOR_POP_DOMAIN : U256 :=
  0xb9052fef9c1d7bf181bb4b7cc035611927d16315c98efa9cb0ab1b20d9ce5333

/-- `keccak256("leanXMSS builder registration proof of possession v1")`.

It is `BUILDER_POP_DOMAIN` of the [builder contract][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#builder-pq-registration-request-contract -/
def BUILDER_POP_DOMAIN : U256 :=
  0x5654fdebb59ef4357514dda715e61c6b234b1eb45090e015c2c2b3d0d7bac873

/-- The selector of `verify(bytes,bytes,bytes)`, `0xde8f50a1`.

It is `VERIFY_SELECTOR` of the [pseudocode][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#add-pq-registration-request -/
def VERIFY_SELECTOR : ByteArray := ⟨#[0xde, 0x8f, 0x50, 0xa1]⟩

/-! ## Bytes -/

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The 20 bytes of an address. -/
def addressBytes (address : Address) : ByteArray :=
  (wordBytes address.toU256).extract 12 32

/-! ## The proof of possession -/

/-- One `bytes` argument in the ABI: its length as a word, then its bytes, zero-padded to 32. -/
def abiBytes (bytes : ByteArray) : ByteArray :=
  wordBytes (BitVec.ofNat 256 bytes.size) ++ bytes ++ zeros ((32 - bytes.size % 32) % 32)

/-- The calldata of `verify(pk, message, sig)` in the standard ABI encoding.

The selector, then one offset word per argument, counted from the end of the selector.

Then each argument, in order. -/
def verifyCalldata (pk message sig : ByteArray) : ByteArray :=
  -- The head holds three words, so the first argument starts 96 bytes after the selector.
  let pkAt := 3 * 32
  let messageAt := pkAt + (abiBytes pk).size
  let sigAt := messageAt + (abiBytes message).size
  VERIFY_SELECTOR ++ wordBytes (BitVec.ofNat 256 pkAt) ++ wordBytes (BitVec.ofNat 256 messageAt) ++
    wordBytes (BitVec.ofNat 256 sigAt) ++ abiBytes pk ++ abiBytes message ++ abiBytes sig

/-- The message that a proof of possession signs: 40 bytes.

It is `keccak256(pop_domain ++ chain_id ++ bls_pubkey ++ xmss_pubkey)`, then 8 zero bytes.

The chain ID is a 32-byte big-endian word.

It is `message` of `valid_proof_of_possession` in the [pseudocode][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#add-pq-registration-request -/
def popMessage (domain chainId : U256) (blsPubkey xmssPubkey : ByteArray) : ByteArray :=
  wordBytes (keccak (wordBytes domain ++ wordBytes chainId ++ blsPubkey ++ xmssPubkey)) ++ zeros 8

/-! ## The queue -/

/-- The storage after a request of the words `words` is inserted at the tail.

The request takes `words.length` slots from slot `4 + tail * words.length`.

The words go in order, then the tail grows by one, as in `insert_pq_registration_request`.

The arithmetic is that of words, as in the code.

It differs from the EIP only past about `2^254` requests, where the EIP's integers do not wrap. -/
def insert (words : List U256) (read : U256 → U256) : U256 → U256 :=
  let start := 4 + read 3 * BitVec.ofNat 256 words.length
  let stored := words.zipIdx.foldl (fun r (word, j) => setSlot r (start + BitVec.ofNat 256 j) word)
    read
  setSlot stored 3 (read 3 + 1)

/-- The writes of an insertion into the queue, in order: each is a slot and its new word.

The words go from slot `4 + tail * words.length`, then the tail grows by one in slot 3. -/
def insertWrites (words : List U256) (read : U256 → U256) : List (U256 × U256) :=
  let start := 4 + read 3 * BitVec.ofNat 256 words.length
  words.zipIdx.map (fun (word, j) => (start + BitVec.ofNat 256 j, word)) ++ [(3, read 3 + 1)]

/-- The state gas that writes to the storage `read` pay in turn, by [EIP-8037][eip-8037].

Each write pays the state gas of SSTORE, less the state gas that SSTORE refills.

Both depend on the word of the slot before the transaction, its word now, and the new word.

`original` gives the words before the transaction; the word now is that of the writes before.

[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level -/
def writesStateGas (fork : Fork) (original : U256 → U256) :
    List (U256 × U256) → (U256 → U256) → Int
  | [], _ => 0
  | (slot, word) :: rest, read =>
    ((sstoreStateGas fork (original slot) (read slot) word : Int) -
        sstoreStateRefill fork (original slot) (read slot) word) +
      writesStateGas fork original rest (setSlot read slot word)

/-- The state gas of the writes of an insertion into the queue, by [EIP-8037][eip-8037].

[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level -/
def insertStateGas (fork : Fork) (original : U256 → U256) (words : List U256)
    (read : U256 → U256) : Int :=
  writesStateGas fork original (insertWrites words read) read

/-- The storage after a block takes at most `max` requests from the head.

When the queue empties, the head and the tail go back to 0.

Otherwise the head moves past the requests taken.

It is the storage part of `dequeue_pq_registration_requests`, when the head is not past the tail. -/
def afterDequeue (max : Nat) (read : U256 → U256) : U256 → U256 :=
  let next := (read 2).toNat + numDequeued max read
  if next = (read 3).toNat then setSlot (setSlot read 2 0) 3 0
  else setSlot read 2 (BitVec.ofNat 256 next)

/-- The storage after the system call, with the input `input`.

An input sets the inhibitor and touches nothing else.

No input takes the requests, then clears the inhibitor.

It follows the EIP when the head is not past the tail, which every write of the contracts keeps.

It is `process_pq_registration_requests` of the [system call][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#system-call -/
def afterSystemCall (max : Nat) (input : ByteArray) (read : U256 → U256) : U256 → U256 :=
  if input.size = 0 then setSlot (afterDequeue max read) 0 0 else setSlot read 0 INHIBITOR

/-- What the system call returns, with the input `input`.

An input returns nothing.

No input returns the records of at most `max` requests from the head, in queue order.

It follows the EIP when the head is not past the tail, which every write of the contracts keeps. -/
def systemCallOutput (max : Nat) (record : (U256 → U256) → U256 → ByteArray) (input : ByteArray)
    (read : U256 → U256) : ByteArray :=
  if input.size = 0 then taken record read (numDequeued max read) else .empty

/-- The head of the queue is not past its tail, so the queue holds `tail - head` requests. -/
def QueueBounded (read : U256 → U256) : Prop :=
  (read 2).toNat ≤ (read 3).toNat

/-! ## The validator contract -/

/-- The five words of a validator request, as `insert_pq_registration_request` stores them.

The sweep threshold, ten zero bytes and the caller; then the key; then the PQ data. -/
def validatorWords (caller : Address) (pubkey pqData sweep : ByteArray) : List U256 :=
  [loadWord (sweep ++ zeros 10 ++ addressBytes caller) 0 32,
    loadWord pubkey 0 32,
    loadWord (pubkey.extract 32 48 ++ pqData.extract 0 16) 0 32,
    loadWord pqData 16 32,
    loadWord pqData 48 32]

/-- The 150 bytes of a validator request: the caller, the key, the PQ data, the sweep threshold.

The sweep threshold is big-endian, as in the input. -/
def validatorLog (caller : Address) (pubkey pqData sweep : ByteArray) : ByteArray :=
  addressBytes caller ++ pubkey ++ pqData ++ sweep

/-- What a call adds to the validator queue: the storage after it and the data of its log.

It is the call of an address other than the system address, whose calls run the system call.

`none` means that the call reverts.

`verdict` is what the verifier answers to its calldata: `true` for the word 1.

A registration has 2,394 bytes: the key, the PQ data, the sweep threshold, the signature.

A consolidation has 128 bytes: the key, 32 zero bytes, the key of the target.

It is `add_pq_registration_request` and `add_pq_consolidation_request` of the
[pseudocode][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#add-pq-registration-request -/
def addValidator (verdict : ByteArray → Bool) (chainId : U256) (caller : Address) (value : U256)
    (input : ByteArray) (read : U256 → U256) : Option ((U256 → U256) × ByteArray) :=
  let pubkey := input.extract 0 48
  let pqData := input.extract 48 128
  -- 32 zero bytes start the PQ data of a consolidation, and only of one.
  let consolidation := pqData.extract 0 32 == zeros 32
  -- No value, and the queue is enabled.
  if value ≠ 0 ∨ read 0 = INHIBITOR then none
  else if input.size = 2394 then
    let sweep := input.extract 128 130
    let xmssPubkey := pqData.extract 0 40
    let message := popMessage VALIDATOR_POP_DOMAIN chainId pubkey xmssPubkey
    if consolidation then none
    -- The verifier must accept the signature over the message.
    else if verdict (verifyCalldata xmssPubkey message (input.extract 130 2394)) then
      some (insert (validatorWords caller pubkey pqData sweep) read,
        validatorLog caller pubkey pqData sweep)
    else none
  else if input.size = 128 then
    -- A consolidation has a zero sweep threshold and no proof of possession.
    if consolidation then
      some (insert (validatorWords caller pubkey pqData (zeros 2)) read,
        validatorLog caller pubkey pqData (zeros 2))
    else none
  else none

/-- The five words that a call adds to the validator queue, for the input `input`.

A registration of 2,394 bytes stores its sweep threshold, and a consolidation a zero one. -/
def validatorRequestWords (caller : Address) (input : ByteArray) : List U256 :=
  validatorWords caller (input.extract 0 48) (input.extract 48 128)
    (if input.size = 2394 then input.extract 128 130 else zeros 2)

/-- The 150-byte record of the validator request at the index `index` of the queue.

The caller, the key, the PQ data, then the sweep threshold little-endian.

It is `ValidatorPQRegistrationRequest` as `dequeue_pq_registration_requests` serializes it. -/
def validatorRecord (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 5 * index
  let first := wordBytes (read slot)
  -- The caller is the last 20 bytes of the first word.
  first.extract 12 32 ++
    -- The key is the second word, then the first 16 bytes of the third.
    wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16 ++
    -- The PQ data is the end of the third word, then the fourth and the fifth.
    (wordBytes (read (slot + 2))).extract 16 32 ++ wordBytes (read (slot + 3)) ++
    wordBytes (read (slot + 4)) ++
    -- The sweep threshold is the first two bytes of the first word, in reverse order.
    ⟨(first.extract 0 2).data.reverse⟩

/-! ## The builder contract -/

/-- The four words of a builder request: the caller, the key, then the PQ data and 8 zero bytes. -/
def builderWords (caller : Address) (pubkey pqData : ByteArray) : List U256 :=
  [caller.toU256,
    loadWord pubkey 0 32,
    loadWord (pubkey.extract 32 48 ++ pqData.extract 0 16) 0 32,
    loadWord (pqData.extract 16 40 ++ zeros 8) 0 32]

/-- The 108 bytes of a builder request: the caller, the key and the PQ data. -/
def builderLog (caller : Address) (pubkey pqData : ByteArray) : ByteArray :=
  addressBytes caller ++ pubkey ++ pqData

/-- What a call adds to the builder queue: the storage after it and the data of its log.

It is the call of an address other than the system address, whose calls run the system call.

`none` means that the call reverts.

A request has 2,352 bytes: the key, the 40 bytes of PQ data, the signature.

It is the [builder contract][eip-8483] of the EIP.

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md#builder-pq-registration-request-contract -/
def addBuilder (verdict : ByteArray → Bool) (chainId : U256) (caller : Address) (value : U256)
    (input : ByteArray) (read : U256 → U256) : Option ((U256 → U256) × ByteArray) :=
  let pubkey := input.extract 0 48
  let pqData := input.extract 48 88
  let message := popMessage BUILDER_POP_DOMAIN chainId pubkey pqData
  -- No value, the queue is enabled, the size of a request, and a signature the verifier accepts.
  if value = 0 ∧ read 0 ≠ INHIBITOR ∧ input.size = 2352 ∧
      verdict (verifyCalldata pqData message (input.extract 88 2352)) then
    some (insert (builderWords caller pubkey pqData) read, builderLog caller pubkey pqData)
  else none

/-- The 108-byte record of the builder request at the index `index` of the queue.

It is `read_builder_pq_registration_request` of the builder contract. -/
def builderRecord (read : U256 → U256) (index : U256) : ByteArray :=
  let slot := 4 + 4 * index
  (wordBytes (read slot)).extract 12 32 ++ wordBytes (read (slot + 1)) ++
    (wordBytes (read (slot + 2))).extract 0 16 ++ (wordBytes (read (slot + 2))).extract 16 32 ++
    (wordBytes (read (slot + 3))).extract 0 24

end PqRegistrationsFv
