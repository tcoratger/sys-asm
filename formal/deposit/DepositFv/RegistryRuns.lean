module

public import DepositFv.Verified

/-!
# The blocks that read and write the registry, under any gas meter

- A read gives the word of a key in the storage of the registry, and changes nothing.
- A write needs a grant of the deposit contract, and sets the word of the key.
- The registry is the one that the System Registry package proves.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.RequestQueue (setSlot)
open SystemRegistryFv (wordBytes_injective valueSlot authoritySlot)

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {entry state : TransactionState} {entrySubstate substate : Substate}
  {m s : Evm fork M} {pc start size : Nat} {role : Role} {facts : List (Nat × ByteArray)}
  {storages : Storages} {returnData : ByteArray}

omit [GasMeter M] [LawfulGasMeter M] in
/-- The frame after a call with no output range knows the size of its memory. -/
theorem known_size_of_callMemory {i isz : U256} {output before : ByteArray} {stack : List U256}
    (hsize : before.size = size) (hmod : size % 32 = 0) (hall : HoldsAll before facts)
    (hat : ∀ g, At CODE message pc stack (callMemory before output i isz 0 0) g state substate
      returnData (asCounter m g)) :
    KnownAny CODE message pc stack (size + (extendMemory size [(i, isz), (0, 0)]).expandBy) []
      state substate returnData m := by
  have sized := (holds_callMemory (output := output) (i := i) (isz := isz) (o := 0) (osz := 0)
    hsize hmod hall).1
  have memory : m.memory = callMemory before output i isz 0 0 :=
    (at_asCounter.mp (hat 0)).2.2.2.2.2.1
  have grownMod := size_memoryExtend_mod (memory := before) (by rw [hsize]; exact hmod)
    [(i, isz), (0, 0)]
  rw [size_memoryExtend, hsize] at grownMod
  exact fun g => ⟨by rw [show (asCounter m g).memory = m.memory from rfl, memory]; exact hat g,
    by rw [show (asCounter m g).memory = m.memory from rfl, memory]; exact sized, grownMod,
    fun _ hf => by cases hf⟩

/-- The address that the code pushes is that of the registry. -/
private theorem registry_word : EthLib.Base.toAddressMasked 0x8395 = REGISTRY_ADDRESS := by
  decide +kernel

/-- What memory holds after the read: the word of the key of the input, and the key. -/
abbrev readFacts (input : ByteArray) (role : Role) (storages : Storages) :
    List (Nat × ByteArray) :=
  [(2784, wordBytes (storages.registry (valueSlot (inputKey input role)))),
    (2624, wordBytes (inputKey input role))]

/-- **A run that passes the block of the read holds the word of the key in memory.** -/
theorem Running.looked (hfork : .shapella ≤ fork) (lookups : LookupAt CODE start role)
    -- The registry holds the code of the System Registry, and no precompile answers there.
    (hregistry : entry.getCode (entry.getAccount REGISTRY_ADDRESS).codeHash =
      .ok SystemRegistryFv.CODE)
    (hfree : NoPrecompileAt message REGISTRY_ADDRESS) (hsize : size = 0 ∨ size = 2688)
    (running : Running message entry entrySubstate s start [] size [] storages)
    (hok : ¬QuietFail s) :
    Running message entry entrySubstate s (start + LOOKUP_SIZE) [] 2816
      (readFacts message.calldata role storages) storages := by
  have h := lookups.block
  obtain ⟨m1, state, substate, returnData, known1, ⟨within1, hs1⟩, leaves, logs⟩ :=
    running.run (k := 1000) (lookups.resume 0 (by simp))
      (fun state substate returnData gas enough => lookup_run lookups hfork hsize enough) hok
  obtain ⟨m2, left, known2, within2, hs2⟩ := gas_run_meter (pc := start + 103)
    (by block_code h LOOKUP) (by block_code h LOOKUP) known1 within1 hs1 hok
  rw [show start + 103 + 1 = start + 104 from rfl] at known2
  have hcode := leaves.getCode hregistry
  obtain ⟨m3, output, flag, after, afterLogs, returned, at3, answer, runs3⟩ := call_known_meter
    (op := .staticcall) (address := REGISTRY_ADDRESS) (i := 0) (isz := 36) (o := 2784) (osz := 32)
    (rest := []) (Nat.le_trans (by decide) hfork) rfl (.inr rfl)
    (by block_code h LOOKUP)
    (ofByte_of_byte (byte := 0xfa)
      (by block_code h LOOKUP) rfl
      (Nat.le_trans (by decide) hfork))
    registry_word List.mem_cons_self (by rw [size_readInput]; rfl) hcode
    SystemRegistryFv.delegatedAddress_CODE known2 within2 hs2 hok
  obtain ⟨word, known3, wordOf⟩ := known_word_of_callMemory (known2 0).2.1
    (by rcases hsize with rfl | rfl <;> rfl) (known2 0).2.2.2 at3
  have grown : max size 2656 +
      (extendMemory (max size 2656) [((0 : U256), 36), ((2784 : U256), 32#256)]).expandBy =
        2816 := by
    rcases hsize with rfl | rfl <;> decide
  rw [grown] at known3
  -- The check of the answer.
  obtain ⟨accepted, m4, known4, runs4⟩ := checked_next (lookups.resume 105 (by simp))
    (fun gas enough => looked_run lookups rejects_code hfork enough) known3 runs3 hok
  rw [callError_eq_zero] at accepted
  obtain ⟨-, flagSet⟩ := accepted
  obtain ⟨caller, msg, child, answered, rfl, -⟩ := answer.resolve_left flagSet
  obtain ⟨returnedWord, reads, sameLogs⟩ := read_answered hfork hfree hcode answered
  rw [answered.returned] at returnedWord
  have held : word = storages.registry (valueSlot (inputKey message.calldata role)) :=
    wordBytes_injective (by
      obtain ⟨-, registry, -⟩ := leaves
      rw [wordOf (by rw [returnedWord, size_wordBytes]), returnedWord, extract_wordBytes, registry])
  subst held
  refine ⟨m4, after, afterLogs, returned, fun g => (known4 g).mono fun fact hf => ?_, runs4,
    leaves.readsAs reads, sameLogs.trans logs⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact List.mem_cons_self
  · rw [List.mem_singleton.mp hf]
    refine .tail _ (List.mem_filter.mpr ⟨.tail _ List.mem_cons_self, ?_⟩)
    simp only [Apart, size_wordBytes, BitVec.reduceToNat]
    rfl

/-- A run that passes the check of a free key had the word 0 there. -/
theorem Running.unused (hfork : .shapella ≤ fork) (block : UnusedAt CODE start) {word : U256}
    (running : Running message entry entrySubstate s start [] size
      ((2784, wordBytes word) :: facts) storages) (hok : ¬QuietFail s) :
    word = 0 ∧ Running message entry entrySubstate s (start + UNUSED_SIZE) [] size
      ((2784, wordBytes word) :: facts) storages :=
  running.check (k := 100) block.resume
    (fun _ _ _ _ enough => unused_run block rejects_code hfork enough) hok

/-- A run that passes the check of a used key had the word 1 there. -/
theorem Running.used (hfork : .shapella ≤ fork) (block : UsedAt CODE start) {word : U256}
    (running : Running message entry entrySubstate s start [] size
      ((2784, wordBytes word) :: facts) storages) (hok : ¬QuietFail s) :
    word = OCCUPIED ∧ Running message entry entrySubstate s (start + USED_SIZE) [] size
      ((2784, wordBytes word) :: facts) storages :=
  (running.check (k := 100) block.resume
    (fun _ _ _ _ enough => used_run block rejects_code hfork enough) hok).imp_left
      fun same => (SystemRegistryFv.Input.xor_eq_zero.mp same).symm

/-- **A run that passes the block of the write had a grant, and set the word of the key.** -/
theorem Running.wrote (hfork : .shapella ≤ fork) (writes : WriteAt CODE start)
    (hregistry : entry.getCode (entry.getAccount REGISTRY_ADDRESS).codeHash =
      .ok SystemRegistryFv.CODE)
    (hfree : NoPrecompileAt message REGISTRY_ADDRESS)
    (apart : REGISTRY_ADDRESS ≠ message.currentTarget) {key word : U256}
    (running : Running message entry entrySubstate s start [word] 2816
      [(2624, wordBytes key)] storages) (hok : ¬QuietFail s) :
    storages.Grants message.currentTarget ∧ message.isStatic = false ∧
      Running message entry entrySubstate s (start + WRITE_SIZE) [] 2816 []
        { storages with registry := setSlot storages.registry (valueSlot key) word } := by
  have h := writes.block
  have size : BitVec.ofNat 256 SystemRegistryFv.CODE.size ≠ 0 := by
    rw [SystemRegistryFv.CODE, NatCode.size_ofNat]
    decide
  -- The calldata of the write, and the check that the registry has a code.
  obtain ⟨-, m1, state, substate, returnData, known1, ⟨within1, hs1⟩, leaves, logs⟩ :=
    running.step (k := 5100) (passed := True) (storages' := storages) (pc' := start + 63)
      (stack' := writeStack) (size' := 2816) (facts' := [(0, writeInput key word)])
      (writes.resume 0 (by simp)) (fun state substate returnData gas leaves enough => by
        refine Triple.seq (writeInput_run writes hfork (by decide) (by omega))
          (Triple.exists_pre fun g => Triple.pure_pre fun left => ?_)
        refine Triple.consequence (codeSize_run writes hfork (by omega)
          (leaves.getCode hregistry) size) (fun _ h => h) ?_
        rintro z ⟨g', -, known⟩
        refine .inl (.inl ⟨trivial, g', _, _, ?_, ?_, known⟩)
        · exact leaves.readsAs ((TransactionState.ReadsAs.refl _).recordAccountRead _)
        · rfl) hok
  obtain ⟨m2, left, known2, within2, hs2⟩ := gas_run_meter
    (by block_code h WRITE) (by block_code h WRITE) known1 within1 hs1 hok
  rw [show start + 63 + 1 = start + 64 from rfl] at known2
  obtain ⟨m3, output, flag, after, afterLogs, returned, at3, answer, runs3⟩ := call_known_meter
    (op := .call) (address := REGISTRY_ADDRESS) (i := 0) (isz := 68) (o := 0) (osz := 0)
    (rest := []) (Nat.le_trans (by decide) hfork) rfl (.inl rfl)
    (by block_code h WRITE)
    (ofByte_of_byte (byte := 0xf1)
      (by block_code h WRITE) rfl
      (Nat.le_trans (by decide) hfork))
    registry_word List.mem_cons_self (by rw [size_writeInput]; rfl) (leaves.getCode hregistry)
    SystemRegistryFv.delegatedAddress_CODE known2 within2 hs2 hok
  have known3 := known_size_of_callMemory (known2 0).2.1 (by decide) (known2 0).2.2.2 at3
  -- The check of the answer.
  obtain ⟨accepted, m4, known4, runs4⟩ := checked_next (writes.resume 65 (by simp))
    (fun gas enough => written_run writes rejects_code hfork enough) known3 runs3 hok
  rw [bitwiseOr_eq_zero] at accepted
  have flagSet : flag ≠ 0 := by
    rintro rfl
    exact absurd accepted.2 (by decide)
  obtain ⟨caller, msg, child, answered, rfl, -⟩ := answer.resolve_left flagSet
  obtain ⟨granted, notStatic, -, written, sameLogs⟩ := write_answered hfork hfree answered
  rw [leaves.registry] at granted written
  exact ⟨granted, notStatic, m4, after, afterLogs, returned, known4, runs4,
    leaves.writesRegistry apart written, sameLogs.trans logs⟩

end DepositFv
