# Lean 4 proof of the deposit contract

This folder proves what the bytes in `bytecode/deposit/` do.
The proof reads the bytes, so the assembler is not trusted.
The runtime code has 2,700 bytes, and the initcode 2,722.
The specification is the [README of the contract][source] with its source, at commit `bfc4d0f`.

[source]: https://github.com/ethereum/sys-asm/blob/bfc4d0fad901027ef829bdcd86a3a2c6a1305571/src/deposit/README.md

## The contract in one example

A pool funds a validator with 32 ETH, and an operator holds its key.
The configuration of the validator is its key, VRF root, execution address and balance limit.
The System Registry keeps one word for the key.
This word is 0 for a free key, 1 for a used key, and a hash for a reserved key.
The hash covers a label of the role, the chain ID and the configuration.

| Call | What it needs | The word after | Log |
| --- | --- | --- | --- |
| `0x0b`, reserve | a proof of the key, and no ether | the hash of the configuration | `0x0b` and 108 bytes |
| `0x0c`, finalize, 32 ETH | the same configuration | 1 | `0x07` and 116 bytes |
| `0x09`, top up, 5 ETH | the word 1 | 1 | `0x09` and 48 bytes |
| `0x07`, deposit, 32 ETH | a proof, and the word 0 | 1, as the call reverts | none |

The last call fails, because the key is used.
On a free key, `0x07` marks the key and logs the deposit in one call.
A builder has its deposit `0x08` and its top-up `0x0a`, with words of its own.

A payment is 1 ETH or more, and its amount is exactly the ether sent.
Each role takes at most 64 payments per block.
Admission is a switch: while it is stopped, the contract takes no payment and no reservation.
Only the system caller, an address that the client uses, opens or stops it.
The client also uses it to reset both counts before the user transactions of each block.

## What is proved

Each result holds from Shapella to Glamsterdam.
EthLib runs one gas counter before Glamsterdam, and the state gas meter of EIP-8037 from it.

- **Safety, at any gas.** A call that ends with no error did exactly what the specification says.
  - Its input encodes one of the ten calls, which the specification groups in seven requests.
    The contract accepts that request.
  - Where a proof is needed, the verifier returned 1 in a static call from the contract.
    The input of that call is the ABI encoding of the key, the message and the proof.
  - It returns the output of the request, and its code adds the log of the request, or none.
    From Glamsterdam, a payment from another account first adds the transfer log of EIP-7708.
  - It leaves the two storages as the specification says.
    Beyond the payment, it changes no other storage, no account and no code.
  - A call that ends with an error returns nothing and changes no state.
    So the caller keeps the value.
- **Liveness.** An accepted request succeeds with enough gas.
  The verifier must accept its input within `limit` gas.
  - `limit + limit / 63 + 52000 * scale + 60000` gas suffices.
    The scale is 1 before Glamsterdam, and 5 from it.
    From Glamsterdam, this is the gas left, without the separate reservoir of state gas.
  - With that gas, a call succeeds exactly when the contract accepts its request.
    This needs a verifier that answers within `limit` gas on each input that it accepts.
- **Payment.** A call from another account adds exactly the amount in the log to the balance.
- **Admission.** While admission is stopped, no payment and no reservation passes.
  Only the system caller stops or opens it.
- **Capacity.** A payment adds one to the count of its role.
  The count starts at 0, and never passes 64.
  Only a reset lowers it, so a role takes at most 64 payments between two resets.
- **Keys.** The word of a key moves in three ways only: 0 to 1, 0 to a hash, and a hash to 1.
  - A used key takes only top-ups.
  - A reserved key takes only a finalization.
    It is for the reserved configuration, unless Keccak-256 collides.
  - Another role or another key has another word, unless Keccak-256 collides.
- **Log.** The tag gives the size of the log, and the last 8 bytes of a payment give its amount.
- **System calls.** The reset of the counts and the switch of admission succeed as system calls.
  Each writes only its own slots.
- **Creation.** A creation of the initcode with no error deploys the proved runtime code.
  Admission is then stopped.
  With no value and enough gas, the creation succeeds.

[`Statements.lean`](DepositChecks/Statements.lean) pins the statements
and the definitions of this folder that they use.
An edit to any of them fails the build.
The bytes are pinned by the generator check below.
[`Axioms.lean`](DepositChecks/Axioms.lean) checks the axioms of the theorems.
They are `propext`, `Classical.choice` and `Quot.sound` at most.

## What the proof trusts

- The Lean kernel, which checks every proof.
- The EVM semantics of EthLib, pinned in `lakefile.lean`.
  Its program logic is proved from them, so it is not trusted.
- [`Spec.lean`](DepositFv/Spec.lean), which writes the README of the contract in Lean.
- [`Outcome.lean`](DepositFv/Outcome.lean), which says what it means for a call to follow it.
- The specification of the System Registry, which the contract calls.
  Its bytecode is [proved in a pull request of its own][registry], which `lakefile.lean` pins.
- `tools/generate-code.py`, which copies the bytes into Lean.

[registry]: https://github.com/tcoratger/sys-asm/pull/2

## The draft of EIP-8394

The [draft][eip] describes the same calls, constants, registry words and logs.
It leaves open the addresses of the contract, of the registry and of the verifier.
The proof uses the two addresses of the source, and its README calls the registry's provisional.
The draft also describes the reader of the logs, which is not part of the bytecode.

[eip]: https://github.com/ethereum/EIPs/blob/11d2020f241763dc72cb8656f13ca9f06ae61d92/EIPS/eip-8394.md

## Limits

- **The verifier.** Its code is not proved here.
  Safety says that the verifier returned 1.
  Liveness assumes that it does so within `limit` gas, from any state and at any depth.
  What an answer of 1 says about the key is outside of this folder.
- **The consensus layer.** The theorems stop at the log.
  How the clients read the log is outside of this folder.
- **Registry words.** Any writer of the registry can change a word.
  The theorems about keys are about the calls of this contract only.
- **Addresses.** The theorems assume the proved code at the address of the registry.
  No precompile may answer at that address, or at the one of the verifier.
- **Hypotheses.** The input has fewer than `2^256` bytes, and the contract is at no precompile.
  The deposit contract is not at the registry address.
  The code at the verifier is no EIP-7702 delegation.
  Liveness also assumes that the account of the contract exists, and that the caller can pay.
  A call that writes is not static.
  One more frame fits the depth limit, and the gas is below `2^256`.
  A creation that must succeed is not static, and the nonce of its account is not `2^64 - 1`.
- **Forks.** Glamsterdam is the last fork of the pinned EthLib.
- **Calls that move no ether.** A contract can run this code with DELEGATECALL or CALLCODE.
  No ether moves then, and the storage and the log are those of that contract.
- **One message at a time.** The theorems are about a message, a system call or a creation.
  They are not about a whole transaction or a whole block.
- **Other effects.** The theorems do not fix the gas left, the refunds or the accessed addresses.
  They also leave open the deleted accounts, the transient storage and the logs of a simulation.

## Check

Run these commands in `formal/deposit/`.

```sh
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail DepositFv Checks
```

The first command checks the bytes against `bytecode/`, and the labels against those of `src/`.
It does not assemble the source: the workflow `test.yml` does that.
The second fetches the prebuilt files of Mathlib.
The CI workflow `formal-deposit.yml` runs the same checks.
