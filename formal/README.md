# Lean 4 proof of the EIP-8483 registration contracts

This folder proves that the bytecode of the two EIP-8483 pre-registration contracts does what the EIP says.
The proof covers the bytes in `bytecode/pq_validator_registrations/` and `bytecode/pq_builder_registrations/`: 547 and 477 runtime bytes, and their initcodes.
So geas is not trusted.

The result rests on:

- the Lean kernel, which checks every proof;
- the EVM semantics and the program logic of [EthLib](https://github.com/ethereum/EthLib), pinned in `lakefile.lean`;
- [`PqRegistrationsFv/Spec.lean`](PqRegistrationsFv/Spec.lean), which writes the EIP's text and pseudocode as Lean;
- [`PqRegistrationsFv/Verifier.lean`](PqRegistrationsFv/Verifier.lean), the one assumption on the leanXMSS verifier at `0xF6CC…8483`.

The EIP is read at commit [`abd1963`](https://github.com/ethereum/EIPs/blob/abd196349a5a41cf52b3edf169dca04180cf088d/EIPS/eip-8483.md) of its pull request.

## Files to review

- [`Spec.lean`](PqRegistrationsFv/Spec.lean): the constants, the queue, the records, the logs, the calldata of the check of the proof of possession, and the answer of a call.
- [`Verifier.lean`](PqRegistrationsFv/Verifier.lean): what the verifier answers on a call of the contract.
- `Validator/Add.lean`, `Builder/Add.lean`, `Validator/SystemCall.lean`, `Builder/SystemCall.lean`, `Constructor.lean` and `Bounded.lean`: the theorems.

The other files are the proof.
[`PqRegistrationsChecks/Statements.lean`](PqRegistrationsChecks/Statements.lean) pins the statements and the definitions they use, so an edit to any of them fails the build.
[`PqRegistrationsChecks/Axioms.lean`](PqRegistrationsChecks/Axioms.lean) pins their axioms: `propext`, `Classical.choice` and `Quot.sound` at most.

## Theorems

Each theorem holds for both contracts, from Shapella on, with the rules of the forks EthLib holds (up to Glamsterdam).

- `spec_add`: a call from an address other than the system address does what the EIP's add function does.
  - A call the EIP accepts stores the request at the tail of the queue, logs its record, and returns nothing.
  - Every other call reverts with no output and leaves the state as it was.
  - The validator contract accepts a registration (2,394 bytes) whose proof of possession the verifier accepts, and a consolidation (128 bytes).
  - The builder contract accepts a registration (2,352 bytes) whose proof of possession the verifier accepts.
  - Gas: at least `135500 * scale + 30000` (validator) or `113400 * scale + 4000` (builder), where the scale is EthLib's storage gas factor of the fork.
- `pop_calldata_validator`, `pop_calldata_builder`: the contract calls the verifier with the ABI calldata of `verify(bytes,bytes,bytes)` on the key, the message of the EIP and the signature.
  The message is `keccak256(domain || chain id || first 88 bytes of input) || 0^8`.
- `spec_systemCall`: a call from the system address does what the EIP's system call does.
  - With input, it sets the inhibitor and returns nothing.
  - With no input, it returns the first 1,024 records, moves the head, resets an empty queue, and clears the inhibitor.
- `systemCall_validator`, `systemCall_builder`: the same at the level of the block, through EthLib's system call, under the state gas meter of EIP-8037.
- `add_stateGas_validator_meter`, `add_stateGas_builder_meter`: from Glamsterdam, under the state gas meter of EIP-8037, a call ends as `spec_add` says and uses exactly the state gas of its writes.
  - Each write charges the state gas of a new slot (97,920) when the slot is zero now and was zero before the transaction, and the new word is not zero.
  - It refills that state gas when it clears such a slot, and charges none otherwise.
  - A call that reverts uses no state gas.
- `stateGas_le_validator`, `stateGas_le_builder`: so a call that adds uses at most 6 × 97,920 (validator) or 5 × 97,920 (builder) of state gas, and only for slots that are zero now and were zero before the transaction.
  The system call never clears the slots of the requests it takes, so after the queue empties, a call over nonzero words of earlier requests pays for slot 3 at most.
- `queueBounded_afterSystemCall`, `queueBounded_addValidator`, `queueBounded_addBuilder`: every call keeps the head of the queue at or before its tail.
  This discharges the hypothesis of the system call theorems from a zero storage.
- `initcode_returns_code`, `initcode_reverts_of_value`: the initcode returns exactly the runtime code for 139 (validator) or 121 (builder) gas, and reverts on value for 20 gas.
- `processCreateMessage_getAccountCode` before Glamsterdam, `processCreateMessage_getAccountCode_stateGas` from it: a creation that runs the initcode with no value deploys exactly the runtime code.
  From Glamsterdam, under the state gas meter of EIP-8037, the meter pays exactly 247 (validator) or 211 (builder) execution gas and 836,910 or 729,810 state gas, the reservoir first.
- `runFrame_initcode_reverts_stateGas`: under that meter, the initcode reverts on value for 20 gas and keeps its reservoir.
- `runFrame_factory` before Glamsterdam, `runFrame_factory_stateGas` from it: a call to the factory of EIP-7997 with the salt and the initcode returns the EIP-8483 address, which then holds the runtime code.
  From Glamsterdam, the meter at the end is exact, and the call uses the state gas of the new account (183,600, or none if the address holds a balance) and of the code.

## The verifier assumption

`spec_add` assumes that the code at the verifier address answers as `Verifier.lean` says:

- on the calldata the contract builds, with no value and at least 19,847 gas, it returns the word 1 when the verdict accepts and 0 otherwise;
- it keeps the state and the substate, and uses at most 19,847 gas.

The verdict is a parameter of every theorem, so the result holds for any scheme the verifier implements.
For the vendored verifier, the verdict is: decode the calldata as lean-xmss does, then accept by the leanXMSS scheme.
The proof of that verifier, `answers` in [ethereum/lean-xmss PR 64](https://github.com/ethereum/lean-xmss/pull/64), shows this answer for the same 780 bytes.

No build checks the two together yet:

- lean-xmss PR 64 pins EthLib `9a8d489`, and this folder pins `72c5557`, whose EVM differs;
- the step from the calldata the contract builds to the decoder of lean-xmss is not written as a theorem.

## Limits

- **Forks.** EthLib's last fork is Glamsterdam, so the theorems use its rules, not those of a later fork.
- **Chain id.** EthLib holds the chain id as a 64-bit number, so the proof says nothing about a chain id of `2^64` or more.
- **State gas meter.** `spec_add` uses EthLib's single gas counter; the state gas of a call that adds is proved under EIP-8037 only with the gas that `spec_add` asks for, not for a call with less gas that still succeeds.
- **Message level.** `spec_add` is a statement about the frame of the call, not about a whole transaction.
- **Excluded calls.** `spec_add` assumes a non-static call, code at the verifier address, no precompile there, a depth below 1,024 and enough gas.
  The EIP makes the excluded cases revert; the proof does not cover them.
- **Gas used.** On success, `spec_add` fixes the storage, the output and the logs, not the gas left, the accessed addresses or the refunds.
- **Deployment.** From Shapella on, the proof covers a call to the factory of EIP-7997 and the deposit of the code: under one counter before Glamsterdam, under the state gas meter of EIP-8037 from it.
  It assumes the frame runs the code of the factory; it does not cover the transaction that sends the call.
- **Words.** The EIP computes slots with unbounded integers and the code with 256-bit words.
  They agree while the queue holds fewer than about `2^254` requests.

## Check

```sh
python3 tools/generate-code.py --check   # Code.lean and Layout.lean match bytecode/ and src/
lake exe cache get                       # Mathlib's prebuilt files
lake build --wfail PqRegistrationsFv Checks
```

`tools/generate-code.py` writes `PqRegistrationsFv/Code.lean` from the hex files of `bytecode/`.
It also writes `PqRegistrationsFv/Layout.lean`, the offsets of the labels of `src/*/main.eas` that the proofs name.
The CI workflow `formal.yml` runs these three commands.
