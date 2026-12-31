module

public import DepositFv

/-!
# The axioms of the main theorems

The build fails if a main theorem rests on anything but Lean's three standard axioms.
-/

/--
info: 'DepositFv.call_safe_meter' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.call_safe_meter

/--
info: 'DepositFv.call_safe' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.call_safe

/--
info: 'DepositFv.call_live' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.call_live

/--
info: 'DepositFv.call_live_meter' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.call_live_meter

/--
info: 'DepositFv.succeeds_iff_accepted' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.succeeds_iff_accepted

/--
info: 'DepositFv.succeeds_iff_accepted_meter' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.succeeds_iff_accepted_meter

/--
info: 'DepositFv.systemCall_deposit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.systemCall_deposit

/--
info: 'DepositFv.Safe.balanceOf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Safe.balanceOf

/--
info: 'DepositFv.Request.Accepted.value_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.value_eq

/--
info: 'DepositFv.Request.Accepted.open_of_user' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.open_of_user

/--
info: 'DepositFv.Request.Accepted.caller_of_inhibited' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.caller_of_inhibited

/--
info: 'DepositFv.Request.Accepted.count_after' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.count_after

/--
info: 'DepositFv.Request.count_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.count_eq

/--
info: 'DepositFv.Request.Accepted.count_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.count_le

/--
info: 'DepositFv.Request.Accepted.word_moves' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.word_moves

/--
info: 'DepositFv.Request.Accepted.not_occupied' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.not_occupied

/--
info: 'DepositFv.Request.Accepted.not_reserved' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.not_reserved

/--
info: 'DepositFv.Request.Accepted.config_of_reserved' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.Request.Accepted.config_of_reserved

/--
info: 'DepositFv.occupancyKey_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.occupancyKey_injective

/--
info: 'DepositFv.keySlot_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.keySlot_injective

/--
info: 'DepositFv.size_log' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.size_log

/--
info: 'DepositFv.gweiOf_log' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.gweiOf_log

/--
info: 'DepositFv.create_safe_meter' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.create_safe_meter

/--
info: 'DepositFv.create_safe' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.create_safe

/--
info: 'DepositFv.create_live' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.create_live

/--
info: 'DepositFv.create_live_stateGas' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DepositFv.create_live_stateGas
