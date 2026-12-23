# Lean 4 proof of the EIP-8483 registration contracts

This folder proves that the two EIP-8483 pre-registration contracts do what the EIP says.
The proofs read the bytes in `bytecode/`, so the assembler is not trusted.
The validator runtime code has 547 bytes, and the builder runtime code has 477.
The EIP is read at commit [`abd1963`][eip-8483] of its pull request.

[eip-8483]: https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md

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
  - A call that ends with an error leaves the state as it was.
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
- **Deployment.**
  - The initcode returns the runtime code for 139 (validator) or 121 (builder) gas.
  - With value, it reverts for 20 gas.
  - A creation that runs the initcode with no value deploys exactly the runtime code.
  - From Glamsterdam, it pays 247 or 211 execution gas and 836,910 or 729,810 state gas.
  - A creation with value reverts, and the state reads as before it.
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
- **Gas for liveness.** The bound with no reservoir uses the scale of storage gas.
  From Glamsterdam, that scale is 5.
  So it asks `135500 * 5 + 30000 = 707500` (validator) of execution gas left.
  It asks `113400 * 5 + 30000 = 597000` (builder), whatever the reservoir holds.
  From Glamsterdam, a bound split between execution gas and the EIP-8037 reservoir is also proved.
  The execution gas left must cover 110,000 (validator) or 100,000 (builder).
  With the reservoir, it must also cover six (validator) or five (builder) new slots of 97,920.
  That is `110000 + 6 * 97920 = 697520` and `100000 + 5 * 97920 = 589600` in all.
  From any meter, the state gas already spilled into the gas left does not count in the reservoir.
  A message starts with no spill, so for a message the bound reads on its own gas and reservoir.
- **Calls that liveness excludes.** Liveness assumes a call that is not static.
  It also assumes an existing contract account and a depth below 1,024.
  A call with value must move its ether.
- **Creation with value.** Its revert is proved when the transfer of the ether succeeds.
- **Meter of a revert.** A reverted call pays no state gas when its meter enters a frame.
  Such a meter has drawn no state gas from the gas left, and its reservoir is its baseline.
  That holds at the start of every frame, and after the commit of EIP-7702 authorizations.
- **Transactions.** The theorems are about a message or a frame, not a whole transaction.
- **Gas left.** On success, the add theorems fix the storage, the output and the logs.
  They do not fix the gas left, the accessed addresses or the refunds.
- **Output of a failure.** With any gas, the output of a call that fails is not fixed.
  With enough gas, a call that fails reverts with no output.
- **Words.** The EIP computes slots with unbounded integers, and the code with 256-bit words.
  They agree while the queue holds fewer than about `2^254` requests.

## Check

```sh
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail PqRegistrationsFv Checks
```

The first command checks that `Code.lean` and `Layout.lean` match `bytecode/` and `src/`.
The second fetches the prebuilt files of Mathlib.
The CI workflow `formal.yml` runs these three commands.
