# Lean 4 proof of the System Registry

This folder proves that the System Registry contract does what its draft EIP says.
The proof reads the bytes in `bytecode/pq_registry/`, so the assembler is not trusted.
The runtime code has 191 bytes, and the initcode has 243.
The EIP is read at commit [`77b8568`][registry] of EIPs pull request 13053.

[registry]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md

## The contract in one example

The registry maps keys to 32-byte values.
Anyone reads it.
Only the system caller, `SYSTEM`, and the writers that it enabled write values.

1. `SYSTEM` calls `setAuthority(D, true)`: the contract stores 1 at `keccak256(D || 1)`.
2. `D` calls `setValue(7, 42)`: the grant of `D` is 1, so it stores 42 at `keccak256(7 || 0)`.
3. Anyone calls `getValue(7)`, and gets 42.
4. An address with no grant that calls `setValue(7, 0)` gets a revert, and the value stays 42.

In both hashes, `||` joins two 32-byte words.

## What is proved

Each result holds from Shapella to Glamsterdam, unless its bullet says otherwise.
EthLib runs one gas counter before Glamsterdam, and the state gas meter of EIP-8037 from it.

- **Safety, at any gas.** A call that ends with no error is one that the EIP accepts.
  - Its output and its one write are those of the EIP, and it adds no log.
  - It holds for any input, caller, value, depth, static flag and gas.
  - A call that ends with an error returns nothing and leaves the state as it was.
  - A call that would write never succeeds in a static frame.
- **Who writes.** A slot changes only in one of two ways.
  - A caller whose grant is 1 sets the value of a key.
  - The system caller sets the grant of a writer, to 1 or 0.
  - Either way the call has no value and is not static, and the storage of other accounts stays.
  - This speaks of slots.
    That a value write changes no grant needs the hypothesis of **Two maps**.
- **Who reads.** Any caller reads any key with 3,000 gas, from a static frame too.
- **Liveness.** With enough gas, a call that is no static write succeeds exactly when
  the EIP accepts it.
  - Otherwise it reverts with no output.
  - For a read, or a call that the EIP rejects, 3,000 gas suffices.
  - For a write, `25000 * scale + 3000` gas on one counter suffices.
    The scale is 1 before Glamsterdam, and 5 from it.
  - From Glamsterdam, 15,100 execution gas and 97,920 state gas also suffice for a write,
    and the state gas may come from the reservoir.
- **State gas.** From Glamsterdam, a call that starts with a fresh meter uses exactly
  the state gas of its write.
  - That is at most 97,920, and negative when the write clears a slot that the transaction filled.
  - A call that fails uses none.
- **System calls.** A system call of a block, with input that the EIP accepts, succeeds.
- **Two maps.** From deployment, any messages to the contract act as on a map and a set of writers.
  - The messages may come from any callers, blocks and forks, one after the other.
  - It assumes that the slots of the keys and writers in use have distinct Keccak-256 hashes.
  - A writer is in use when it calls `setValue`, or when `setAuthority` names it.
  - Two that share a hash would be a collision of Keccak-256 on two inputs of 64 bytes.
  - A read returns the value in the map.
  - Only the system caller changes the writers, and only a writer changes a value.
- **Deployment.** A creation that runs the initcode, and ends with no error, deploys the registry.
  - The new account holds the runtime code, and `SYSTEM` is its only writer.
  - Every other slot is 0, whatever the address held before.
  - A creation with value fails.
  - With no value, 61,000 gas suffices before Glamsterdam.
    From it, 13,000 execution gas and 390,150 state gas suffice, and it uses exactly that state gas.
    The state gas of the new account is apart.

[`Statements.lean`](SystemRegistryChecks/Statements.lean) pins the statements,
and the definitions of this folder that they use.
The generator check below pins the bytes.
So an edit to any of them fails the build.
[`Axioms.lean`](SystemRegistryChecks/Axioms.lean) checks the axioms of the theorems.
They are `propext`, `Classical.choice` and `Quot.sound` at most.

## What the proof trusts

- The Lean kernel, which checks every proof.
- The EVM semantics and the program logic of EthLib, pinned in `lakefile.lean`.
- [`Spec.lean`](SystemRegistryFv/Spec.lean), which writes the EIP in Lean.
- [`Maps.lean`](SystemRegistryFv/Maps.lean), which writes the two maps.
- The other definitions of the statements, printed in `Statements.lean`.
- `tools/generate-code.py`, which copies the bytes into Lean.

## Limits

- **Forks.** The draft starts to use the registry at Bogota, a fork after Glamsterdam.
  Glamsterdam is the last fork of the pinned EthLib, so the theorems do not cover Bogota.
- **Hypotheses.** The input has fewer than `2^256` bytes.
  Liveness also assumes that the account exists and that the caller can pay the value.
  A creation also assumes a frame that is not static, and a nonce below its maximum.
- **One message at a time.** The theorems are about a message, a creation or a system call.
  They are not about a whole transaction.
  The two maps take the storage of the contract to be the same between two of its messages,
  and leave out a message that a later revert undoes.
  The EVM ensures that, as only the code at an address writes its storage.
  This folder does not prove it.
- **Ends.** The safety theorems speak of a message that ends, with or without an error.
  With enough gas and no static write, a theorem shows that it ends.
  No theorem shows it for less gas or for a static write.
- **Other effects.** On a successful call, the theorems fix the storage, the accounts, the codes,
  the output and the logs.
  They do not fix the execution gas left, the refunds, the accessed slots or the transient storage.
  On a successful creation, they fix only the code and the storage.
- **Rejected system calls.** No theorem says what a block does when the EIP rejects its call.
- **Address.** The draft fixes no address, so the theorems hold at any address
  that is no precompile.
  They do not cover the choice of a salt or a call to a factory.
- **Fork steps.** The proof does not cover when a fork calls the registry, or which keys it records.
- **The deposit contract.** No theorem is about its code.
- **Liveness.** The gas bounds are rounded up, not the least that suffices.
  An accepted write also needs a frame that is not static.
  From Glamsterdam, the bound counts a new slot for every write, even one that needs none.

## Check

```sh
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail SystemRegistryFv Checks
```

The first command checks that `Code.lean` and `Layout.lean` match `bytecode/` and `src/`.
The second fetches the prebuilt files of Mathlib.
The CI workflow `formal-registry.yml` runs the same checks.
