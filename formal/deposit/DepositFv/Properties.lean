module

public import DepositFv.Outcome
public import EthLib.Execution.Proofs.State.Supply
public import SystemRegistryFv.Maps

/-!
# What safety gives: the payment, the states of a key, the cap and the inhibitor

- The contract receives exactly the amount that the log states, 1 ETH or more.
- Under the calls of this contract, a free key becomes used, or reserved and then used.
- No call of this contract frees a used key.
- A role takes at most 64 payments between two resets, and none while admission is stopped.
- Only the system caller resets the counts or moves the inhibitor.
-/

@[expose] public section

namespace DepositFv

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (storageOf)
open EthLib.Execution.Blocks.RequestQueue (setSlot)

variable {context : CallContext} {storages : Storages} {request : Request} {role : Role}

/-! ## The payment -/

/-- The amount in gwei that a request pays, or none for a request with no payment. -/
def Request.payment : Request → Option Nat
  | .deposit _ _ amount _ | .topUp _ _ amount | .finalize _ amount => some (gweiOf amount)
  | _ => none

/-- The role whose count a payment uses. -/
def Request.countedRole : Request → Option Role
  | .deposit role _ _ _ | .topUp role _ _ => some role
  | .finalize _ _ => some .validator
  | _ => none

/-- **An accepted request sends exactly what it pays**, and a payment is 1 ETH or more. -/
theorem Request.Accepted.value_eq (accepted : request.Accepted context storages) :
    context.value.toNat = request.payment.getD 0 * WEI_PER_GWEI ∧
      ∀ gwei ∈ request.payment, MIN_AMOUNT_GWEI ≤ gwei := by
  cases request with
  | deposit role config amount proof => exact ⟨accepted.1.2, by simpa [payment] using accepted.1.1⟩
  | topUp role key amount => exact ⟨accepted.1.2, by simpa [payment] using accepted.1.1⟩
  | finalize config amount => exact ⟨accepted.1.2, by simpa [payment] using accepted.1.1⟩
  | preregister config proof => exact ⟨by rw [accepted.1]; simp [payment], by simp [payment]⟩
  | setInhibited inhibited => exact ⟨by rw [accepted.1]; simp [payment], by simp [payment]⟩
  | resetCounts => exact ⟨by rw [accepted.1]; simp [payment], by simp [payment]⟩
  | capacity role =>
    refine ⟨?_, by simp [payment]⟩
    rw [show context.value = 0 from accepted]
    simp [payment]

/-! ## The cap and the inhibitor -/

/-- A count is not in the slot of the inhibitor. -/
theorem countSlot_ne_inhibited (role : Role) : role.countSlot ≠ INHIBITED_SLOT := by
  cases role <;> decide

/-- The two counts are in two slots. -/
theorem countSlot_injective {first second : Role} (same : first.countSlot = second.countSlot) :
    first = second := by
  cases first <;> cases second <;> first | rfl | exact absurd same (by decide)

/-- **While admission is stopped, no payment and no reservation passes.** -/
theorem Request.Accepted.open_of_user (accepted : request.Accepted context storages)
    (user : request.countedRole ≠ none ∨ ∃ config proof, request = .preregister config proof) :
    storages.Open := by
  cases request with
  | deposit role config amount proof => exact accepted.2.1.1
  | topUp role key amount => exact accepted.2.1.1
  | finalize config amount => exact accepted.2.1.1
  | preregister config proof => exact accepted.2.1
  | setInhibited _ | resetCounts | capacity _ => simp [countedRole] at user

/-- **Only the system caller moves the inhibitor.** -/
theorem Request.Accepted.caller_of_inhibited (accepted : request.Accepted context storages)
    (moved : (request.after context.chainId storages).own INHIBITED_SLOT ≠
      storages.own INHIBITED_SLOT) : context.caller = SYSTEM_ADDRESS := by
  have apart (role : Role) : INHIBITED_SLOT ≠ role.countSlot := (countSlot_ne_inhibited role).symm
  cases request with
  | setInhibited _ | resetCounts => exact accepted.2
  | _ => simp [Request.after, Storages.count, Storages.setKey, setSlot, apart] at moved

/-- **A payment counts one, and leaves the count of its role at 64 at most.** -/
theorem Request.Accepted.count_after (accepted : request.Accepted context storages)
    (counted : request.countedRole = some role) :
    ((request.after context.chainId storages).own role.countSlot).toNat =
        (storages.own role.countSlot).toNat + 1 ∧
      ((request.after context.chainId storages).own role.countSlot).toNat ≤ CAPACITY := by
  have one : ∀ r : Role, (storages.own r.countSlot).toNat < CAPACITY →
      (storages.own r.countSlot + 1).toNat = (storages.own r.countSlot).toNat + 1 ∧
        (storages.own r.countSlot + 1).toNat ≤ CAPACITY := by
    intro r below
    have small : (storages.own r.countSlot).toNat + 1 < 2 ^ 256 := by
      unfold CAPACITY at below; omega
    have sum : (storages.own r.countSlot + 1).toNat = (storages.own r.countSlot).toNat + 1 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt small
    exact ⟨sum, by omega⟩
  cases request with
  | deposit paying config amount proof =>
    obtain rfl : paying = role := Option.some.inj counted
    simpa [Request.after, Storages.count, Storages.setKey, setSlot] using one _ accepted.2.1.2
  | topUp paying key amount =>
    obtain rfl : paying = role := Option.some.inj counted
    simpa [Request.after, Storages.count, setSlot] using one _ accepted.2.1.2
  | finalize config amount =>
    obtain rfl : Role.validator = role := Option.some.inj counted
    simpa [Request.after, Storages.count, Storages.setKey, setSlot] using one _ accepted.2.1.2
  | preregister _ _ | setInhibited _ | resetCounts | capacity _ => cases counted

/-- **Any other request but a reset keeps the count of a role**, even an open or a stop. -/
theorem Request.count_eq (chainId : U256) (noReset : request ≠ .resetCounts)
    (other : request.countedRole ≠ some role) :
    (request.after chainId storages).own role.countSlot = storages.own role.countSlot := by
  have apart : ∀ paying : Role, paying ≠ role → role.countSlot ≠ paying.countSlot :=
    fun _ differ same => differ (countSlot_injective same).symm
  cases request with
  | deposit paying config amount proof =>
    have slots := apart paying fun same => other (congrArg some same)
    simp [Request.after, Storages.count, Storages.setKey, setSlot, slots]
  | topUp paying key amount =>
    have slots := apart paying fun same => other (congrArg some same)
    simp [Request.after, Storages.count, setSlot, slots]
  | finalize config amount =>
    have slots := apart .validator fun same => other (congrArg some same)
    simp [Request.after, Storages.count, Storages.setKey, setSlot, slots]
  | setInhibited _ => simp [Request.after, setSlot, countSlot_ne_inhibited]
  | resetCounts => exact absurd rfl noReset
  | preregister _ _ | capacity _ => rfl

/-- **The count of a role never passes 64**: each request keeps this bound. -/
theorem Request.Accepted.count_le (accepted : request.Accepted context storages)
    (below : (storages.own role.countSlot).toNat ≤ CAPACITY) :
    ((request.after context.chainId storages).own role.countSlot).toNat ≤ CAPACITY := by
  by_cases reset : request = .resetCounts
  · subst reset
    cases role <;> simp [Request.after, setSlot, Role.countSlot]
  · by_cases counted : request.countedRole = some role
    · exact (accepted.count_after counted).2
    · rw [Request.count_eq context.chainId reset counted]
      exact below

/-! ## The states of a key -/

/-- **The three moves of a registry word.**

A deposit takes a free word to used.

A reservation takes a free word to the digest of a configuration.

A finalization takes that digest to used.

Every other word stays, so a used key stays used. -/
theorem Request.Accepted.word_moves (accepted : request.Accepted context storages) (slot : U256)
    (moved : (request.after context.chainId storages).registry slot ≠ storages.registry slot) :
    -- A free word becomes used, by a deposit of its key.
    (storages.registry slot = 0 ∧
        (request.after context.chainId storages).registry slot = OCCUPIED ∧
        ∃ role config amount proof, request = .deposit role config amount proof ∧
          slot = keySlot role (keyOf config)) ∨
      -- A free word becomes the digest of a configuration of its key.
      (storages.registry slot = 0 ∧ ∃ config proof, request = .preregister config proof ∧
        slot = keySlot .validator (keyOf config) ∧
        (request.after context.chainId storages).registry slot =
          configDigest .validator context.chainId config ∧
        -- That digest is not the word of a used key.
        OCCUPIED.toNat < (configDigest .validator context.chainId config).toNat) ∨
      -- That digest becomes used, by a payment for the same configuration.
      ∃ config amount, request = .finalize config amount ∧
        slot = keySlot .validator (keyOf config) ∧
        storages.registry slot = configDigest .validator context.chainId config ∧
        (request.after context.chainId storages).registry slot = OCCUPIED := by
  cases request with
  | deposit role config amount proof =>
    by_cases here : slot = keySlot role (keyOf config)
    · refine .inl ⟨here ▸ accepted.2.2.2.1, ?_, role, config, amount, proof, rfl, here⟩
      simp [Request.after, Storages.setKey, setSlot, here]
    · simp [Request.after, Storages.count, Storages.setKey, setSlot, here] at moved
  | preregister config proof =>
    by_cases here : slot = keySlot .validator (keyOf config)
    · refine .inr (.inl ⟨here ▸ accepted.2.2.1, config, proof, rfl, here, ?_, accepted.2.2.2.1⟩)
      simp [Request.after, Storages.setKey, setSlot, here]
    · simp [Request.after, Storages.setKey, setSlot, here] at moved
  | finalize config amount =>
    by_cases here : slot = keySlot .validator (keyOf config)
    · refine .inr (.inr ⟨config, amount, rfl, here, here ▸ accepted.2.2.2.1, ?_⟩)
      simp [Request.after, Storages.setKey, setSlot, here]
    · simp [Request.after, Storages.count, Storages.setKey, setSlot, here] at moved
  | topUp _ _ _ | setInhibited _ | resetCounts | capacity _ => exact absurd rfl moved

/-- **A used key takes only top-ups**: no second deposit, reservation or finalization. -/
theorem Request.Accepted.not_occupied (accepted : request.Accepted context storages)
    {config : ByteArray}
    (first : (∃ amount proof, request = .deposit role config amount proof) ∨
      (role = .validator ∧ ((∃ proof, request = .preregister config proof) ∨
        ∃ amount, request = .finalize config amount))) :
    storages.registry (keySlot role (keyOf config)) ≠ OCCUPIED := by
  rcases first with ⟨amount, proof, rfl⟩ | ⟨rfl, ⟨proof, rfl⟩ | ⟨amount, rfl⟩⟩
  · rw [accepted.2.2.2.1]; decide
  · rw [accepted.2.2.1]; decide
  · intro used
    have above := accepted.2.2.1
    rw [← accepted.2.2.2.1, used] at above
    exact Nat.lt_irrefl _ above

/-- **A reserved key takes no deposit, no top-up and no second reservation.** -/
theorem Request.Accepted.not_reserved (accepted : request.Accepted context storages)
    {key : ByteArray}
    -- The word of the key is the digest of a configuration.
    (reserved : OCCUPIED.toNat < (storages.registry (keySlot role key)).toNat) :
    (∀ config amount proof, request = .deposit role config amount proof → keyOf config ≠ key) ∧
      (∀ amount, request ≠ .topUp role key amount) ∧
      (role = .validator → ∀ config proof, request = .preregister config proof →
        keyOf config ≠ key) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro config amount proof rfl rfl
    rw [accepted.2.2.2.1] at reserved
    exact absurd reserved (by decide)
  · rintro amount rfl
    rw [accepted.2.2] at reserved
    exact Nat.lt_irrefl _ reserved
  · rintro rfl config proof rfl rfl
    rw [accepted.2.2.1] at reserved
    exact absurd reserved (by decide)

/-- **A finalization of a reserved key is for the configuration that it is reserved for.**

The hypothesis is that the two inputs of the digest are no collision of Keccak-256. -/
theorem Request.Accepted.config_of_reserved {config reserved amount : ByteArray}
    (accepted : (Request.finalize config amount).Accepted context storages)
    (word : storages.registry (keySlot .validator (keyOf config)) =
      configDigest .validator context.chainId reserved)
    (noCollision : configDigest .validator context.chainId config =
        configDigest .validator context.chainId reserved →
      digestInput .validator context.chainId config =
        digestInput .validator context.chainId reserved) :
    config = reserved := by
  have inputs := congrArg ByteArray.data (noCollision (accepted.2.2.2.1.symm.trans word))
  simp only [digestInput, ByteArray.data_append] at inputs
  exact ByteArray.ext (Array.append_right_inj _ |>.mp inputs)

/-- The registry domains of the two roles are two different words. -/
private theorem occupancyDomain_apart {first second : Role}
    (same : first.occupancyDomain = second.occupancyDomain) : first = second := by
  have apart : Role.validator.occupancyDomain ≠ Role.builder.occupancyDomain := by
    decide +kernel
  cases first <;> cases second
  · rfl
  · exact absurd same apart
  · exact absurd same.symm apart
  · rfl

/-- **Two registry keys are equal only for the same role and the same key.**

The hypothesis is that their two inputs are no collision of Keccak-256. -/
theorem occupancyKey_injective {first second : Role} {key key' : ByteArray}
    (noCollision : occupancyKey first key = occupancyKey second key' →
      occupancyInput first key = occupancyInput second key')
    (same : occupancyKey first key = occupancyKey second key') : first = second ∧ key = key' := by
  have bytes := congrArg ByteArray.data (noCollision same)
  simp only [occupancyInput, ByteArray.data_append] at bytes
  have sizes : (wordBytes first.occupancyDomain).data.size =
      (wordBytes second.occupancyDomain).data.size :=
    (size_wordBytes _).trans (size_wordBytes _).symm
  obtain ⟨domains, keys⟩ := Array.append_inj bytes sizes
  exact ⟨occupancyDomain_apart (SystemRegistryFv.wordBytes_injective (ByteArray.ext domains)),
    ByteArray.ext keys⟩

/-- **Two keys share a registry word only if they are the same key in the same role.**

The two hypotheses are that neither of the two hashes behind a slot has a collision here. -/
theorem keySlot_injective {first second : Role} {key key' : ByteArray}
    (noCollision : occupancyKey first key = occupancyKey second key' →
      occupancyInput first key = occupancyInput second key')
    (slotNoCollision : keySlot first key = keySlot second key' →
      occupancyKey first key = occupancyKey second key')
    (same : keySlot first key = keySlot second key') : first = second ∧ key = key' :=
  occupancyKey_injective noCollision (slotNoCollision same)

/-! ## The log -/

/-- The fields of a request have the sizes of the encoding. -/
private def Request.Sized : Request → Prop
  | .deposit role config amount _ => config.size = role.configSize ∧ amount.size = 8
  | .topUp _ key amount => key.size = 40 ∧ amount.size = 8
  | .preregister config _ => config.size = 108
  | .finalize config amount => config.size = 108 ∧ amount.size = 8
  | .setInhibited _ | .capacity _ | .resetCounts => True

/-- Each decoded request has fields of the sizes of the encoding. -/
private theorem sized_of_decode {input : ByteArray} (decoded : decode input = some request) :
    request.Sized := by
  simp only [decode] at decoded
  repeat' split at decoded
  all_goals cases decoded
  all_goals simp only [Request.Sized, Role.configSize, ByteArray.size_extract, PROOF_SIZE] at *
  all_goals omega

/-- The last 8 bytes after a prefix are the 8 bytes appended to it. -/
private theorem extract_last {head tail : ByteArray} (size : tail.size = 8) :
    (head ++ tail).extract ((head ++ tail).size - 8) (head ++ tail).size = tail := by
  rw [ByteArray.size_append, size, Nat.add_sub_cancel]
  exact ByteArray.extract_append_eq_right rfl (by rw [size])

/-- **The log of a payment gives its amount**, in its last 8 bytes. -/
theorem gweiOf_log {input data : ByteArray} {gwei : Nat} (decoded : decode input = some request)
    (paid : request.payment = some gwei) (logged : request.log = some data) :
    gweiOf (data.extract (data.size - 8) data.size) = gwei := by
  have sized := sized_of_decode decoded
  -- Each log of a payment ends with the amount.
  have last : ∀ (head amount : ByteArray), amount.size = 8 → data = head ++ amount →
      gweiOf (data.extract (data.size - 8) data.size) = gweiOf amount := by
    rintro head amount size rfl
    rw [extract_last size]
  cases request with
  | deposit role config amount proof =>
    cases role <;> cases logged <;>
      exact (last _ amount sized.2 rfl).trans (Option.some.inj paid)
  | topUp role key amount =>
    cases role <;> cases logged <;>
      exact (last _ amount sized.2 rfl).trans (Option.some.inj paid)
  | finalize config amount =>
    cases logged
    exact (last _ amount sized.2 rfl).trans (Option.some.inj paid)
  | preregister _ _ | setInhibited _ | resetCounts | capacity _ => cases paid

/-- A log starts with its tag. -/
private theorem byteAtOrZero_tag (tag : UInt8) (rest : ByteArray) :
    EthLib.Base.byteAtOrZero (⟨#[tag]⟩ ++ rest) 0 = tag := by
  rw [EthLib.Base.byteAtOrZero_append]
  rfl

/-- **The tag of a log gives its size**, so a reader can cut each record without its amount. -/
theorem size_log {input data : ByteArray} (decoded : decode input = some request)
    (logged : request.log = some data) :
    (data.size, EthLib.Base.byteAtOrZero data 0) ∈
      [(117, 0x07), (69, 0x08), (49, 0x09), (49, 0x0a), (109, 0x0b)] := by
  have sized := sized_of_decode decoded
  cases request with
  | deposit role config amount proof =>
    cases role <;> cases logged <;>
      simp [ByteArray.append_assoc, byteAtOrZero_tag, sized.1, sized.2, Role.configSize,
        show ∀ tag : UInt8, (⟨#[tag]⟩ : ByteArray).size = 1 from fun _ => rfl]
  | topUp role key amount =>
    cases role <;> cases logged <;>
      simp [ByteArray.append_assoc, byteAtOrZero_tag, sized.1, sized.2,
        show ∀ tag : UInt8, (⟨#[tag]⟩ : ByteArray).size = 1 from fun _ => rfl]
  | preregister config proof =>
    cases logged
    simp [byteAtOrZero_tag, show config.size = 108 from sized,
      show ∀ tag : UInt8, (⟨#[tag]⟩ : ByteArray).size = 1 from fun _ => rfl]
  | finalize config amount =>
    cases logged
    simp [ByteArray.append_assoc, byteAtOrZero_tag, sized.1, sized.2,
      show ∀ tag : UInt8, (⟨#[tag]⟩ : ByteArray).size = 1 from fun _ => rfl]
  | setInhibited _ | resetCounts | capacity _ => cases logged

/-! ## A message -/

variable {fork : Fork} {M : Type} [GasMeter M] [LawfulGasMeter M] {message : Message fork}
  {state : TransactionState} {substate : Substate} {verifierCode : ByteArray} {ended : Evm fork M}

/-- **A payment gives the contract exactly its amount**, and any other request gives nothing. -/
theorem Safe.balanceOf (hfork : .paris ≤ fork)
    (safe : Safe message state substate verifierCode ended) (ok : ended.error = none)
    (decoded : decode message.calldata = some request)
    -- CALL moves its value, and the caller is another account.
    (transfers : message.shouldTransferValue = true)
    (other : message.caller ≠ message.currentTarget) :
    ended.state.balanceOf message.currentTarget =
      state.balanceOf message.currentTarget + request.payment.getD 0 * WEI_PER_GWEI := by
  obtain ⟨entry, _, accepted, entered, fulfilled⟩ := safe.1 ok
  obtain rfl : request = accepted :=
    Option.some.inj (decoded.symm.trans fulfilled.decoded)
  have value : message.value.toNat = request.payment.getD 0 * WEI_PER_GWEI :=
    (Request.Accepted.value_eq fulfilled.accepted).1
  have balance : entry.balanceOf message.currentTarget =
      state.balanceOf message.currentTarget + message.value.toNat := by
    rw [Entered, SystemRegistryFv.startState_of_paris hfork] at entered
    rcases entered with ⟨none, rfl, -⟩ | ⟨-, moved, -⟩
    · have zero : message.value = 0 := Classical.byContradiction fun h => none ⟨transfers, h⟩
      simp [zero]
    · have sum := TransactionState.balanceOf_moveEther moved message.currentTarget
      rwa [ite_eq_right other, ite_eq_left rfl] at sum
  rw [← value, ← balance]
  obtain ⟨-, -, -, accounts, -⟩ := fulfilled.state
  simp only [TransactionState.balanceOf, TransactionState.getAccount,
    accounts message.currentTarget]

end DepositFv
