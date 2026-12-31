# Lean 4 proof of the EIP-8483 registration contracts

This folder proves that the two EIP-8483 pre-registration contracts do what the EIP says.
The proofs read the bytes in `bytecode/`, so the assembler is not trusted.
The validator runtime code has 547 bytes, and the builder runtime code has 477.
The EIP is read at commit [`f47b12c`][eip-8483], where it was merged.

[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md

## What the proof trusts

- The Lean kernel, which checks every proof.
- The EVM semantics and program logic of EthLib, pinned in `lakefile.lean`.
- [`Spec.lean`](PqRegistrationsFv/Spec.lean), which writes the EIP in Lean.
- The proof of the leanXMSS verifier from lean-xmss, pinned in `lakefile.lean`.
- The code of the EIP-7997 factory, which the deployment theorems assume is in the state.

Some theorems take the answer of the verifier as a parameter.
They assume that the verifier answers as [`Verifier.lean`](PqRegistrationsFv/Verifier.lean) says.
The other theorems import the proof of the vendored verifier, and assume nothing of it.
That proof shows that the verifier answers the leanXMSS verdict on the decoded calldata.

## What is proved

Each result holds for both contracts from Shapella to Glamsterdam, unless its bullet says otherwise.
EthLib runs one gas counter before Glamsterdam, and the state gas meter of EIP-8037 from it.
So the results under one counter describe real execution before Glamsterdam.
From Glamsterdam, the results under the state gas meter, or under the meter of the fork, do.

- **Adding a request.** A call from any address but the system address does what the EIP says.
  - A call that the EIP accepts stores the request at the tail of the queue and logs its record.
  - Every other call reverts with no output and leaves the state as it was.
  - The validator accepts a registration of 2,394 bytes and a consolidation of 128 bytes.
  - The builder accepts a registration of 2,352 bytes.
  - A registration needs a proof of possession that the verifier accepts.
- **Proof of possession.** The contract calls the verifier with the ABI calldata of `verify`.
  The message is `keccak256(domain || chain id || first 88 bytes of input) || 0^8`.
- **Safety.** A call that ends with no error is one that the EIP accepts, with its writes and log.
  - It holds under any gas meter, and for any gas, static flag, depth and value.
  - A call that ends with an error leaves the state as it was, and returns no output.
  - A static call always fails.
  - With no code at the verifier address, only a validator consolidation can succeed.
- **Liveness.** With enough gas, a call never aborts.
  - Enough gas is `135500 * scale + 30000` (validator) or `113400 * scale + 30000` (builder).
  - The scale is the storage gas factor of the fork.
  - Under the state gas meter, that bound is on the execution gas left, from any meter.
  - The call ends with no error exactly when the EIP accepts, and reverts otherwise.
  - A consolidation succeeds whatever the verifier address holds.
- **State gas.** From Glamsterdam, a call that adds pays exactly the state gas of its writes.
  - It holds for any gas and any meter that the call starts from.
  - A write that sets a slot to a value other than zero pays 97,920,
    when the slot was zero before the transaction and is zero now.
  - A write that sets a slot back to zero refills that state gas,
    when the slot was zero before the transaction and is not zero now.
  - Every other write pays none.
  - So a call pays at most 6 times 97,920 (validator) or 5 times 97,920 (builder).
  - A call that ends with an error pays no state gas: its state gas used is as at its start.
  - That holds from a meter whose baseline is its reservoir,
    and that has drawn no state gas from the gas left.
- **System call.** A call from the system address does what the EIP says.
  - It holds for the frame, and for the system call of a block.
  - With input, it sets the inhibitor and returns nothing.
  - With no input, it returns at most 1,024 records and moves the head.
  - It then resets an empty queue and clears the inhibitor.
- **Queue bound.** Every call keeps the head of the queue at or before its tail.
  So the hypothesis of the system call theorems holds from an empty storage.
- **Queue.** The queue of the EIP is first in, first out.
  These results are about the EIP as `Spec.lean` writes it.
  The results above show that the code does what the EIP says, one call at a time.
  - The main result reads only what the system calls return, the logs and the queue left.
    Over any run of adds and system calls from an empty storage,
    the outputs, cut into records, then the records still queued,
    are the data that the accepted adds logged, in order.
    So no request is lost, repeated or reordered.
  - A record has 150 bytes (validator) or 108 bytes (builder),
    so the output of a system call cuts back into its list of records.
  - Each record is the data that the add logged.
    The builder record is the log itself.
    The validator record writes the last 2 bytes of the log, the sweep threshold, in reverse order:
    the EIP returns it little-endian, as SSZ does, and logs it big-endian, as the input has it.
  - In words of the storage, the requests that the system calls took, then those still queued,
    are the accepted requests, in order.
    A system call with no input takes the queue, up to 1,024 requests, and one with input none.
  - An accepted add puts its request at the end of the queue and keeps every earlier request.
  - A system call with no input takes up to 1,024 requests from the front, in order.
    It returns their records, and the queue loses exactly those requests.
  - When it takes the whole queue, the head and the tail go back to 0.
  - A system call with input sets the inhibitor, and every add fails while it is set.
    The next system call with no input clears it.
  - Over any run from an empty storage, the head of the queue stays at or before its tail.
- **Deployment.**
  - The initcode returns the runtime code for 124 (validator) or 106 (builder) gas.
  - A creation that runs the initcode deploys exactly the runtime code.
  - From Glamsterdam, it pays 232 or 196 execution gas and 836,910 or 729,810 state gas.
  - The initcode does not check the value, so a creation with value deploys the same code.
    The value moves to the new contract.
  - The EIP-7997 factory, called with the salt and the initcode, deploys at the EIP-8483 address.
  - From Glamsterdam, that call pays the state gas of the new account and of the code, no more.
  - The new account costs 183,600 state gas, or none if the address already holds a balance.

[`Statements.lean`](PqRegistrationsChecks/Statements.lean) pins every statement.
It also pins the definitions of this folder that the statements use, except the bytecodes.
The generator check below pins the bytecodes.
So an edit to any of them fails the build.
[`Axioms.lean`](PqRegistrationsChecks/Axioms.lean) checks the axioms of the theorems.
They are `propext`, `Classical.choice` and `Quot.sound` at most.

## Limits

- **Forks.** Glamsterdam is the last fork of EthLib, so no later fork is covered.
- **Chain id.** EthLib holds the chain id as a 64-bit number.
  So a chain id of `2^64` or more is not covered.
- **Precompiles.** The add theorems assume that no precompile answers at the verifier address.
  A real block maps each address to itself, and no fork has a precompile there.
  A theorem proves that the assumption holds for such a block.
- **Gas for liveness.** The constants are rounded upper bounds, not the least gas that suffices.
  From Glamsterdam, the sharpest bound splits execution gas and the EIP-8037 reservoir.
  The execution gas left must cover 110,000 (validator) or 100,000 (builder).
  With the reservoir, it must also cover six (validator) or five (builder) new slots of 97,920.
  That is `110000 + 6 * 97920 = 697520` and `100000 + 5 * 97920 = 589600` in all.
  Even with an empty reservoir, that is below the bound on one counter, 707,500 or 597,000.
  From any meter, the bound counts the reservoir less the state gas already spilled.
  That is conservative, and a message starts with no spill.
- **Calls that liveness excludes.** Liveness assumes a call that is not static.
  It also assumes an existing contract account and a depth below 1,024.
  A call with value must move its ether.
- **Creation with value.** The theorems assume that the transfer of the ether succeeds.
  The EIP says that the contracts have no withdrawal path, so a deployment should send no value.
  No theorem states that.
  The theorems about the factory cover a call with no value only.
- **Meter of a revert.** A reverted call pays no state gas when its meter enters a frame.
  Such a meter has drawn no state gas from the gas left, and its reservoir is its baseline.
  That holds at the start of every frame, and after the commit of EIP-7702 authorizations.
- **Transactions.** The theorems are about a message or a frame, not a whole transaction.
- **Gas left.** On success, the add theorems fix the storage, the output and the logs.
  They do not fix the gas left, the accessed addresses or the refunds.
- **Words.** The EIP computes slots with unbounded integers, and the code with 256-bit words.
  They agree while the queue holds fewer than about `2^254` requests.
  The queue theorems assume that every slot of the queue is below `2^256`.
  Over a run, that holds when the run has fewer than about `2^254` events.

## Check

```sh
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail PqRegistrationsFv Checks
```

The first command checks that `Code.lean` and `Layout.lean` match `bytecode/` and `src/`.
The second fetches the prebuilt files of Mathlib.
The CI workflow `formal.yml` runs these three commands.
