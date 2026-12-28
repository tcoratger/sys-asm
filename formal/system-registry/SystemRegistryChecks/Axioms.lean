module

public import SystemRegistryFv

/-!
# The axioms of the main theorems

The build fails if a main theorem rests on anything but Lean's three standard axioms.
-/

/--
info: 'SystemRegistryFv.runtime_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.runtime_run

/--
info: 'SystemRegistryFv.call_safe_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_safe_meter

/--
info: 'SystemRegistryFv.call_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_safe

/--
info: 'SystemRegistryFv.call_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_live

/--
info: 'SystemRegistryFv.call_live_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_live_meter

/--
info: 'SystemRegistryFv.call_live_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_live_split

/--
info: 'SystemRegistryFv.EndsAs.error_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.EndsAs.error_eq_none_iff

/--
info: 'SystemRegistryFv.call_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.call_stateGas

/--
info: 'SystemRegistryFv.stateGas_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.stateGas_le

/--
info: 'SystemRegistryFv.changes_only_authorized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.changes_only_authorized

/--
info: 'SystemRegistryFv.static_write_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.static_write_fails

/--
info: 'SystemRegistryFv.read_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.read_open

/--
info: 'SystemRegistryFv.systemCall_registry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.systemCall_registry

/--
info: 'SystemRegistryFv.valueSlot_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.valueSlot_inj

/--
info: 'SystemRegistryFv.authoritySlot_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.authoritySlot_inj

/--
info: 'SystemRegistryFv.valueSlot_ne_authoritySlot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.valueSlot_ne_authoritySlot

/--
info: 'SystemRegistryFv.holds_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.holds_initial

/--
info: 'SystemRegistryFv.Holds.after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.Holds.after

/--
info: 'SystemRegistryFv.holds_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.holds_run

/--
info: 'SystemRegistryFv.Trace.last_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.Trace.last_eq

/--
info: 'SystemRegistryFv.holds_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.holds_trace

/--
info: 'SystemRegistryFv.storageOf_processMessage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.storageOf_processMessage

/--
info: 'SystemRegistryFv.output_getValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.output_getValue

/--
info: 'SystemRegistryFv.grants_after_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.grants_after_ne

/--
info: 'SystemRegistryFv.values_after_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.values_after_ne

/--
info: 'SystemRegistryFv.create_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.create_safe

/--
info: 'SystemRegistryFv.create_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.create_live

/--
info: 'SystemRegistryFv.create_live_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SystemRegistryFv.create_live_stateGas
