module

public import SystemRegistryFv.Safe

/-!
# The registry is two maps

- The [draft][registry] describes a map from keys to values, and a set of writers.
- The contract holds both in one storage, at slots that are Keccak-256 hashes.
- So the two agree as long as the keys and writers in use have distinct hashes.
- Under that one hypothesis, a run of calls has the effect it has on the two maps.

[registry]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#abstract
-/

@[expose] public section

namespace SystemRegistryFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

/-! ## The two maps -/

/-- A registry as the draft describes it: a word per key, and the writers that may write. -/
structure Registry where
  /-- The value of each key. -/
  values : U256 → U256
  /-- Whether each address may write. -/
  grants : Address → Bool

/-- The registry at its [deployment][deploy]: every value is 0, and `SYSTEM` alone may write.

[deploy]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#deployment-and-migration -/
def Registry.initial : Registry := ⟨fun _ => 0, fun writer => decide (writer = SYSTEM_ADDRESS)⟩

/-- A call that the registry received, and whether it ended with no error. -/
structure Received where
  /-- The caller. -/
  caller : Address
  /-- The value sent. -/
  value : U256
  /-- The input. -/
  input : ByteArray
  /-- Whether the call ended with no error. -/
  completed : Bool

/-- The registry after a call.

- An enabled writer sets the value of one key.
- The system caller sets the grant of one writer.
- Every other call changes nothing. -/
def Registry.after (registry : Registry) (received : Received) : Registry :=
  if received.completed = true ∧ received.value = 0 then
    match decode received.input with
    | some (.setValue key value) =>
      if registry.grants received.caller = true then
        { registry with
          values := fun other => if other = key then value else registry.values other }
      else registry
    | some (.setAuthority writer enabled) =>
      if received.caller = SYSTEM_ADDRESS then
        { registry with
          grants := fun other => if other = writer then enabled else registry.grants other }
      else registry
    | _ => registry
  else registry

/-- The storage of the contract after a call: its write, when it ended with no error. -/
def storageAfter (read : U256 → U256) (received : Received) : U256 → U256 :=
  if received.completed = true then
    match call received.caller received.value received.input read with
    | some outcome => outcome.store read
    | none => read
  else read

/-! ## Distinct slots -/

/-- The inputs of the hashes of the slots in use: a word, then the word of its domain. -/
def SlotInputs (keys : Set U256) (writers : Set Address) : Set ByteArray :=
  {input | (∃ key ∈ keys, input = wordBytes key ++ wordBytes VALUE_DOMAIN) ∨
    ∃ writer ∈ writers, input = wordBytes writer.toU256 ++ wordBytes AUTHORITY_DOMAIN}

/-- No two of the slots in use have the same Keccak-256 hash.

A pair that breaks it is a collision of Keccak-256 on two inputs of 64 bytes.

It is an assumption on the finite sets in use, and it is false for the set of all keys.

The [rationale][why] of the draft assumes it too.

[why]: https://github.com/ethereum/EIPs/blob/77b85685c71dfa7f3dce8bf6d28fc9b7497e9b04/EIPS/eip-draft_system_registry.md#rationale -/
def NoCollision (keys : Set U256) (writers : Set Address) : Prop :=
  ∀ first ∈ SlotInputs keys writers, ∀ second ∈ SlotInputs keys writers,
    keccak first = keccak second → first = second

/-- The bytes of a word determine it. -/
theorem wordBytes_injective {first second : U256} (h : wordBytes first = wordBytes second) :
    first = second := by
  refine U256.toBeBytes_inj (Vector.toArray_inj.mp ?_)
  exact congrArg ByteArray.data h

/-- Two words in turn determine both words. -/
theorem wordBytes_append_injective {a b c d : U256}
    (h : wordBytes a ++ wordBytes b = wordBytes c ++ wordBytes d) : a = c ∧ b = d := by
  have hdata := congrArg (fun bytes : ByteArray => bytes.data) h
  simp only [ByteArray.data_append] at hdata
  have hsize : (wordBytes a).data.size = (wordBytes c).data.size := by
    simp [wordBytes]
  obtain ⟨h1, h2⟩ := Array.append_inj hdata hsize
  exact ⟨wordBytes_injective (ByteArray.ext h1), wordBytes_injective (ByteArray.ext h2)⟩

section Distinct

variable {keys : Set U256} {writers : Set Address}

/-- Two keys in use have distinct value slots. -/
theorem valueSlot_inj (distinct : NoCollision keys writers) {first second : U256}
    (h1 : first ∈ keys) (h2 : second ∈ keys) (h : valueSlot first = valueSlot second) :
    first = second :=
  (wordBytes_append_injective
    (distinct _ (.inl ⟨_, h1, rfl⟩) _ (.inl ⟨_, h2, rfl⟩) h)).1

/-- Two writers in use have distinct authority slots. -/
theorem authoritySlot_inj (distinct : NoCollision keys writers) {first second : Address}
    (h1 : first ∈ writers) (h2 : second ∈ writers)
    (h : authoritySlot first = authoritySlot second) : first = second :=
  EthLib.Base.Address.toU256_injective (wordBytes_append_injective
    (distinct _ (.inr ⟨_, h1, rfl⟩) _ (.inr ⟨_, h2, rfl⟩) h)).1

/-- A value slot in use is no authority slot in use. -/
theorem valueSlot_ne_authoritySlot (distinct : NoCollision keys writers) {key : U256}
    {writer : Address} (h1 : key ∈ keys) (h2 : writer ∈ writers) :
    valueSlot key ≠ authoritySlot writer := fun h =>
  absurd (wordBytes_append_injective
    (distinct _ (.inl ⟨_, h1, rfl⟩) _ (.inr ⟨_, h2, rfl⟩) h)).2 (by decide)

end Distinct

/-! ## The storage holds the two maps -/

/-- A storage holds a registry, on the keys and the writers in use. -/
structure Holds (keys : Set U256) (writers : Set Address) (read : U256 → U256)
    (registry : Registry) : Prop where
  /-- The slot of a key holds its value. -/
  values : ∀ key ∈ keys, read (valueSlot key) = registry.values key
  /-- The slot of a writer holds 1 when it may write, and 0 when it may not. -/
  grants : ∀ writer ∈ writers,
    read (authoritySlot writer) = if registry.grants writer = true then 1 else 0

/-- The key and the writer whose slots a call may write or check are in use.

A read, or an input that encodes no request, needs neither. -/
def NamesInUse (keys : Set U256) (writers : Set Address) (received : Received) : Prop :=
  match decode received.input with
  | some (.setValue key _) => key ∈ keys ∧ received.caller ∈ writers
  | some (.setAuthority writer _) => writer ∈ writers
  | _ => True

variable {keys : Set U256} {writers : Set Address}

/-- The storage that the constructor leaves holds the initial registry. -/
theorem holds_initial (distinct : NoCollision keys writers) (hsystem : SYSTEM_ADDRESS ∈ writers) :
    Holds keys writers initialStorage .initial := by
  constructor
  · intro key hkey
    simp [initialStorage, setSlot, valueSlot_ne_authoritySlot distinct hkey hsystem,
      Registry.initial]
  · intro writer hwriter
    by_cases h : writer = SYSTEM_ADDRESS
    · simp [initialStorage, setSlot, Registry.initial, h]
    · have : authoritySlot writer ≠ authoritySlot SYSTEM_ADDRESS := fun e =>
        h (authoritySlot_inj distinct hwriter hsystem e)
      simp [initialStorage, setSlot, Registry.initial, h, this]

/-- One call keeps the storage and the two maps in step. -/
theorem Holds.after (distinct : NoCollision keys writers) {read : U256 → U256}
    {registry : Registry} {received : Received} (holds : Holds keys writers read registry)
    (names : NamesInUse keys writers received) :
    Holds keys writers (storageAfter read received) (registry.after received) := by
  unfold NamesInUse at names
  unfold storageAfter Registry.after
  by_cases hc : received.completed = true
  swap
  · simpa [hc] using holds
  by_cases hv : received.value = 0
  swap
  · rw [ite_eq_left hc, ite_eq_right fun h => hv h.2, call, ite_eq_left hv]
    exact holds
  simp only [hc, hv, true_and, ite_true, call, ne_eq, not_true_eq_false, ite_false]
  cases hd : decode received.input with
  | none => simpa using holds
  | some request =>
    rw [hd] at names
    simp only [Option.bind_some]
    cases request with
    | getValue key => simpa [Request.write, Outcome.store] using holds
    | setValue key value =>
      obtain ⟨hnames, hcaller⟩ := names
      have hgrant := holds.grants _ hcaller
      by_cases hg : registry.grants received.caller = true
      · rw [ite_eq_left hg] at hgrant
        simp only [Request.write, hgrant, ite_true, Option.map_some, Outcome.store, hg]
        constructor
        · intro other hother
          by_cases h : other = key
          · simp [setSlot, h]
          · have : valueSlot other ≠ valueSlot key := fun e =>
              h (valueSlot_inj distinct hother hnames e)
            simp [setSlot, h, this, holds.values _ hother]
        · intro writer hwriter
          have : authoritySlot writer ≠ valueSlot key :=
            (valueSlot_ne_authoritySlot distinct hnames hwriter).symm
          simp [setSlot, this, holds.grants _ hwriter]
      · rw [ite_eq_right hg] at hgrant
        have h01 : ¬(0 : U256) = 1 := by decide
        simpa [Request.write, hgrant, h01, hg] using holds
    | setAuthority writer enabled =>
      have hnames : writer ∈ writers := names
      by_cases hs : received.caller = SYSTEM_ADDRESS
      · simp only [Request.write, hs, ite_true, Option.map_some, Outcome.store]
        constructor
        · intro key hkey
          simp [setSlot, valueSlot_ne_authoritySlot distinct hkey hnames, holds.values _ hkey]
        · intro other hother
          by_cases h : other = writer
          · simp [setSlot, h]
          · have : authoritySlot other ≠ authoritySlot writer := fun e =>
              h (authoritySlot_inj distinct hother hnames e)
            simp [setSlot, h, this, holds.grants _ hother]
      · simpa [Request.write, hs] using holds

/-- From deployment, any list of calls has the effect that it has on the two maps. -/
theorem holds_run
    -- The keys and writers in use have slots with distinct hashes, the system caller included.
    (distinct : NoCollision keys writers) (hsystem : SYSTEM_ADDRESS ∈ writers)
    -- Every call of the run names only those.
    (run : List Received) (hnames : ∀ received ∈ run, NamesInUse keys writers received) :
    Holds keys writers (run.foldl storageAfter initialStorage)
      (run.foldl Registry.after .initial) := by
  suffices h : ∀ (run : List Received) read registry, Holds keys writers read registry →
      (∀ received ∈ run, NamesInUse keys writers received) →
      Holds keys writers (run.foldl storageAfter read) (run.foldl Registry.after registry) from
    h run _ _ (holds_initial distinct hsystem) hnames
  intro run
  induction run with
  | nil => exact fun _ _ holds _ => holds
  | cons received rest ih =>
    exact fun _ _ holds names => ih _ _ (holds.after distinct (names _ List.mem_cons_self))
      fun other h => names other (List.mem_cons_of_mem _ h)

/-! ## What the run of the code gives -/

section Message

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}

/-- **At any gas, a message to the contract changes its storage as one call of such a list.** -/
theorem storageOf_processMessage {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A fork with PUSH0 and SHR.
    (hfork : .shapella ≤ fork)
    -- The message runs the runtime code, and its code address is no precompile.
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    -- CALLDATASIZE pushes the size of the input as a word.
    (hdata : message.calldata.size < 2 ^ 256)
    -- The message ends with a frame.
    (hrun : processMessage fork message state substate meter held = .ok ended) :
    storageOf ended.val.state message.currentTarget =
      storageAfter (storageOf state message.currentTarget)
        ⟨message.caller, message.value, message.calldata, ended.val.error.isNone⟩ := by
  refine funext fun slot => ?_
  have hsafe := call_safe_meter hfork hcode hself hdata hrun
  cases herr : ended.val.error with
  | none =>
    obtain ⟨outcome, hcall, ⟨-, -, hw, -⟩, -⟩ := hsafe.1 herr
    unfold callOf at hcall
    simp only [storageAfter, Option.isNone_none, ite_true, hcall]
    exact hw.1 slot
  | some _ =>
    obtain ⟨-, hreads⟩ := hsafe.2 (by rw [herr]; nofun)
    simp only [storageAfter, Option.isNone_some, Bool.false_eq_true, ite_false]
    exact (hreads.1 _ List.not_mem_nil).2.1 _

/-- Messages that run the contract at one address in turn, from a storage to a storage.

- Each message starts from the storage that the one before it left.
- Any fork, meter, gas and caller may change from one message to the next.
- A message that a later revert undoes is not one of them. -/
inductive Trace (target : Address) : (U256 → U256) → List Received → (U256 → U256) → Prop where
  /-- No message keeps the storage. -/
  | nil (read : U256 → U256) : Trace target read [] read
  /-- One message runs the code, then the rest runs from the storage that it left. -/
  | cons {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
      {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {meter : Meter}
      {held : GasMeter.gasHeld meter ≤ message.gas}
      {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
      {rest : List Received} {last : U256 → U256}
      (hfork : .shapella ≤ fork) (hcode : message.code = CODE)
      (hself : precompileAddress fork message = none) (hdata : message.calldata.size < 2 ^ 256)
      (htarget : message.currentTarget = target)
      (hrun : processMessage fork message state substate meter held = .ok ended)
      (next : Trace target (storageOf ended.val.state target) rest last) :
      Trace target (storageOf state target)
        (⟨message.caller, message.value, message.calldata, ended.val.error.isNone⟩ :: rest) last

/-- The storage at the end of a trace is that of its list of calls. -/
theorem Trace.last_eq {target : Address} {read last : U256 → U256} {run : List Received}
    (trace : Trace target read run last) : last = run.foldl storageAfter read := by
  induction trace with
  | nil => rfl
  | cons hfork hcode hself hdata htarget hrun _ ih =>
    subst htarget
    rw [ih, List.foldl_cons, storageOf_processMessage hfork hcode hself hdata hrun]

/-- **From deployment, any messages to the contract act as on a map and a set of writers.** -/
theorem holds_trace {target : Address} {run : List Received} {last : U256 → U256}
    -- The messages run the contract in turn, from the storage that the constructor leaves.
    (trace : Trace target initialStorage run last)
    -- The keys and writers in use have slots with distinct hashes, the system caller included.
    (distinct : NoCollision keys writers) (hsystem : SYSTEM_ADDRESS ∈ writers)
    -- Every message names only those.
    (hnames : ∀ received ∈ run, NamesInUse keys writers received) :
    Holds keys writers last (run.foldl Registry.after .initial) :=
  trace.last_eq ▸ holds_run distinct hsystem run hnames

/-- **A read that ends with no error returns the value of the key in the two maps.** -/
theorem output_getValue {key : U256} {registry : Registry}
    (hfork : .shapella ≤ fork)
    (hcode : message.code = CODE) (hself : precompileAddress fork message = none)
    (hdata : message.calldata.size < 2 ^ 256)
    -- The storage holds the registry, and the key is in use.
    (holds : Holds keys writers (storageOf state message.currentTarget) registry)
    (hkey : key ∈ keys)
    -- The input is `getValue(key)`.
    (hinput : decode message.calldata = some (.getValue key)) :
    withForkMeter fork fun Meter => ∀ (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
      ended, processMessage fork message state substate meter held = .ok ended →
        ended.val.error = none → ended.val.output = wordBytes (registry.values key) := by
  refine withForkMeter_of fun Meter _ _ meter held ended hrun herr => ?_
  obtain ⟨outcome, hcall, ⟨-, hout, -⟩, -⟩ := (call_safe_meter hfork hcode hself hdata hrun).1 herr
  rw [hout, ← holds.values key hkey]
  unfold callOf call at hcall
  split at hcall
  · cases hcall
  · rw [hinput] at hcall
    simp only [Option.bind_some, Request.write, Option.map_some, Option.some.injEq] at hcall
    rw [← hcall]
    rfl

end Message

/-! ## What the two maps give -/

/-- **A grant changes only by a call of the system caller that names its writer.** -/
theorem grants_after_ne {registry : Registry} {received : Received} {writer : Address}
    (h : (registry.after received).grants writer ≠ registry.grants writer) :
    received.caller = SYSTEM_ADDRESS ∧ received.completed = true ∧ received.value = 0 ∧
      decode received.input =
        some (.setAuthority writer ((registry.after received).grants writer)) := by
  unfold Registry.after at h ⊢
  split at h
  swap
  · exact absurd rfl h
  rename_i hc
  rw [ite_eq_left hc]
  split at h
  · split at h <;> exact absurd rfl h
  · rename_i other enabled hd
    split at h
    swap
    · exact absurd rfl h
    rename_i hs
    by_cases hw : writer = other
    · subst hw
      simp [hs, hc.1, hc.2, hd]
    · simp [hw] at h
  · exact absurd rfl h

/-- **A value changes only by a call of an enabled writer that names its key.** -/
theorem values_after_ne {registry : Registry} {received : Received} {key : U256}
    (h : (registry.after received).values key ≠ registry.values key) :
    registry.grants received.caller = true ∧ received.completed = true ∧ received.value = 0 ∧
      decode received.input = some (.setValue key ((registry.after received).values key)) := by
  unfold Registry.after at h ⊢
  split at h
  swap
  · exact absurd rfl h
  rename_i hc
  rw [ite_eq_left hc]
  split at h
  · rename_i other value hd
    split at h
    swap
    · exact absurd rfl h
    rename_i hg
    by_cases hk : key = other
    · subst hk
      simp [hg, hc.1, hc.2, hd]
    · simp [hk] at h
  · split at h <;> exact absurd rfl h
  · exact absurd rfl h

end SystemRegistryFv
