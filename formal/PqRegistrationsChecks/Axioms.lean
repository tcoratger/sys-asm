module

public import PqRegistrationsFv

/-!
# The axioms of the main theorems

The build fails if a main theorem rests on anything but Lean's three standard axioms.
-/

/--
info: 'PqRegistrationsFv.Validator.spec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_add

/--
info: 'PqRegistrationsFv.Builder.spec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_add

/--
info: 'PqRegistrationsFv.Validator.spec_addOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_addOn

/--
info: 'PqRegistrationsFv.Builder.spec_addOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_addOn

/--
info: 'PqRegistrationsFv.Validator.spec_systemCall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_systemCall

/--
info: 'PqRegistrationsFv.Builder.spec_systemCall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_systemCall

/--
info: 'PqRegistrationsFv.Validator.systemCall_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.systemCall_validator

/--
info: 'PqRegistrationsFv.Builder.systemCall_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.systemCall_builder

/--
info: 'PqRegistrationsFv.Validator.supportedCode_CODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.supportedCode_CODE

/--
info: 'PqRegistrationsFv.Builder.supportedCode_CODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.supportedCode_CODE

/--
info: 'PqRegistrationsFv.Validator.supportedCode_INITCODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.supportedCode_INITCODE

/--
info: 'PqRegistrationsFv.Builder.supportedCode_INITCODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.supportedCode_INITCODE

/--
info: 'PqRegistrationsFv.Validator.initcode_returns_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.initcode_returns_code

/--
info: 'PqRegistrationsFv.Validator.initcode_reverts_of_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.initcode_reverts_of_value

/--
info: 'PqRegistrationsFv.Builder.initcode_returns_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.initcode_returns_code

/--
info: 'PqRegistrationsFv.Builder.initcode_reverts_of_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.initcode_reverts_of_value

/--
info: 'PqRegistrationsFv.pop_calldata_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.pop_calldata_validator

/--
info: 'PqRegistrationsFv.pop_calldata_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.pop_calldata_builder

/--
info: 'PqRegistrationsFv.queueBounded_afterSystemCall' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueBounded_afterSystemCall

/--
info: 'PqRegistrationsFv.queueBounded_addValidator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueBounded_addValidator

/--
info: 'PqRegistrationsFv.queueBounded_addBuilder' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueBounded_addBuilder

/--
info: 'PqRegistrationsFv.Validator.create2Address_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.create2Address_eq

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_eq

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_getAccountCode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_getAccountCode

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_predeploy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_predeploy

/--
info: 'PqRegistrationsFv.Builder.create2Address_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.create2Address_eq

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_eq

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_getAccountCode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_getAccountCode

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_predeploy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_predeploy

/--
info: 'PqRegistrationsFv.Validator.runFrame_factory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.runFrame_factory

/--
info: 'PqRegistrationsFv.Builder.runFrame_factory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.runFrame_factory

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder

/--
info: 'PqRegistrationsFv.Validator.static_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.static_validator

/--
info: 'PqRegistrationsFv.Builder.static_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.static_builder

/--
info: 'PqRegistrationsFv.Validator.noCode_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.noCode_validator

/--
info: 'PqRegistrationsFv.Builder.noCode_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.noCode_builder

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator_meter

/--
info: 'PqRegistrationsFv.Validator.static_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.static_validator_meter

/--
info: 'PqRegistrationsFv.Validator.noCode_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.noCode_validator_meter

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator_fork

/--
info: 'PqRegistrationsFv.Validator.static_validator_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.static_validator_fork

/--
info: 'PqRegistrationsFv.Validator.noCode_validator_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.noCode_validator_fork

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator_xmss_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator_xmss_meter

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator_xmss_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator_xmss_fork

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder_meter

/--
info: 'PqRegistrationsFv.Builder.static_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.static_builder_meter

/--
info: 'PqRegistrationsFv.Builder.noCode_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.noCode_builder_meter

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder_fork

/--
info: 'PqRegistrationsFv.Builder.static_builder_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.static_builder_fork

/--
info: 'PqRegistrationsFv.Builder.noCode_builder_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.noCode_builder_fork

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder_xmss_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder_xmss_meter

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder_xmss_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder_xmss_fork

/--
info: 'PqRegistrationsFv.decode_verifyCalldata' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.decode_verifyCalldata

/--
info: 'PqRegistrationsFv.meets_verifies_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.meets_verifies_xmss

/--
info: 'PqRegistrationsFv.verifierSound_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.verifierSound_xmss

/--
info: 'PqRegistrationsFv.Validator.spec_add_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_add_xmss

/--
info: 'PqRegistrationsFv.Builder.spec_add_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_add_xmss

/--
info: 'PqRegistrationsFv.Validator.add_safe_validator_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_safe_validator_xmss

/--
info: 'PqRegistrationsFv.Builder.add_safe_builder_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_safe_builder_xmss

/--
info: 'PqRegistrationsFv.Validator.spec_add_xmss_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_add_xmss_live

/--
info: 'PqRegistrationsFv.Builder.spec_add_xmss_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_add_xmss_live

/--
info: 'PqRegistrationsFv.Validator.add_live_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_live_validator

/--
info: 'PqRegistrationsFv.Builder.add_live_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_live_builder

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder

/--
info: 'PqRegistrationsFv.Validator.consolidation_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.consolidation_live

/--
info: 'PqRegistrationsFv.meets_verifiesMeter_xmss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.meets_verifiesMeter_xmss

/--
info: 'PqRegistrationsFv.Validator.spec_add_xmss_live_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.spec_add_xmss_live_meter

/--
info: 'PqRegistrationsFv.Builder.spec_add_xmss_live_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.spec_add_xmss_live_meter

/--
info: 'PqRegistrationsFv.Validator.add_live_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_live_validator_meter

/--
info: 'PqRegistrationsFv.Builder.add_live_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_live_builder_meter

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator_meter

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder_meter

/--
info: 'PqRegistrationsFv.Validator.consolidation_live_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.consolidation_live_meter

/--
info: 'PqRegistrationsFv.Validator.add_live_validator_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_live_validator_fork

/--
info: 'PqRegistrationsFv.Builder.add_live_builder_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_live_builder_fork

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator_fork

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder_fork

/--
info: 'PqRegistrationsFv.Validator.consolidation_live_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.consolidation_live_fork

/--
info: 'PqRegistrationsFv.Validator.add_stateGas_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.add_stateGas_validator_meter

/--
info: 'PqRegistrationsFv.Builder.add_stateGas_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.add_stateGas_builder_meter

/--
info: 'PqRegistrationsFv.Validator.stateGas_le_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Validator.stateGas_le_validator

/--
info: 'PqRegistrationsFv.Builder.stateGas_le_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Builder.stateGas_le_builder

/--
info: 'PqRegistrationsFv.Validator.add_stateGas_safe_validator_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_stateGas_safe_validator_meter

/--
info: 'PqRegistrationsFv.Builder.add_stateGas_safe_builder_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_stateGas_safe_builder_meter

/--
info: 'PqRegistrationsFv.Validator.stateGas_le_safe_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.stateGas_le_safe_validator

/--
info: 'PqRegistrationsFv.Builder.stateGas_le_safe_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.stateGas_le_safe_builder

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_reverts_of_value_stateGas

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_reverts_of_value_stateGas

/--
info: 'PqRegistrationsFv.Validator.runFrame_factory_stateGas_of_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.runFrame_factory_stateGas_of_meter

/--
info: 'PqRegistrationsFv.Builder.runFrame_factory_stateGas_of_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.runFrame_factory_stateGas_of_meter

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_stateGas

/--
info: 'PqRegistrationsFv.Validator.processCreateMessage_getAccountCode_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.processCreateMessage_getAccountCode_stateGas

/--
info: 'PqRegistrationsFv.Validator.runFrame_initcode_reverts_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.runFrame_initcode_reverts_stateGas

/--
info: 'PqRegistrationsFv.Validator.runFrame_factory_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.runFrame_factory_stateGas

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_stateGas

/--
info: 'PqRegistrationsFv.Builder.processCreateMessage_getAccountCode_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.processCreateMessage_getAccountCode_stateGas

/--
info: 'PqRegistrationsFv.Builder.runFrame_initcode_reverts_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.runFrame_initcode_reverts_stateGas

/--
info: 'PqRegistrationsFv.Builder.runFrame_factory_stateGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.runFrame_factory_stateGas

/--
info: 'PqRegistrationsFv.toList_verifyCalldata' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.toList_verifyCalldata

/--
info: 'PqRegistrationsFv.answer_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.answer_eq

/--
info: 'PqRegistrationsFv.Validator.add_live_validator_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_live_validator_from

/--
info: 'PqRegistrationsFv.Builder.add_live_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_live_builder_from

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator_from

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder_from

/--
info: 'PqRegistrationsFv.Validator.consolidation_live_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.consolidation_live_from

/--
info: 'PqRegistrationsFv.Validator.add_stateGas_validator_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_stateGas_validator_from

/--
info: 'PqRegistrationsFv.Builder.add_stateGas_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_stateGas_builder_from

/--
info: 'PqRegistrationsFv.Validator.stateGas_le_validator_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.stateGas_le_validator_from

/--
info: 'PqRegistrationsFv.Builder.stateGas_le_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.stateGas_le_builder_from

/--
info: 'PqRegistrationsFv.Validator.add_stateGas_safe_validator_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_stateGas_safe_validator_from

/--
info: 'PqRegistrationsFv.Builder.add_stateGas_safe_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_stateGas_safe_builder_from

/--
info: 'PqRegistrationsFv.Validator.stateGas_le_safe_validator_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.stateGas_le_safe_validator_from

/--
info: 'PqRegistrationsFv.Builder.stateGas_le_safe_builder_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.stateGas_le_safe_builder_from

/--
info: 'PqRegistrationsFv.writeStateGas_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.writeStateGas_eq

/--
info: 'PqRegistrationsFv.stateGasUsed_processMessage_of_error_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.stateGasUsed_processMessage_of_error_from

/--
info: 'PqRegistrationsFv.writesStateGas.eq_1' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.writesStateGas.eq_1

/--
info: 'PqRegistrationsFv.writesStateGas.eq_2' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.writesStateGas.eq_2

/--
info: 'PqRegistrationsFv.queueOf_insert' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueOf_insert

/--
info: 'PqRegistrationsFv.queueOf_afterSystemCall' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueOf_afterSystemCall

/--
info: 'PqRegistrationsFv.systemCallOutput_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.systemCallOutput_eq

/--
info: 'PqRegistrationsFv.takenRequests_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.takenRequests_empty

/--
info: 'PqRegistrationsFv.afterSystemCall_reset' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.afterSystemCall_reset

/--
info: 'PqRegistrationsFv.afterSystemCall_clears' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.afterSystemCall_clears

/--
info: 'PqRegistrationsFv.afterSystemCall_inhibits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.afterSystemCall_inhibits

/--
info: 'PqRegistrationsFv.chunks_concatBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.chunks_concatBytes

/--
info: 'PqRegistrationsFv.Contract.fifo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Contract.fifo

/--
info: 'PqRegistrationsFv.Contract.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Contract.bounded

/--
info: 'PqRegistrationsFv.Contract.outputs_chunks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Contract.outputs_chunks

/--
info: 'PqRegistrationsFv.Contract.fifo_logs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.Contract.fifo_logs

/--
info: 'PqRegistrationsFv.validatorRecord_ofNat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.validatorRecord_ofNat

/--
info: 'PqRegistrationsFv.size_validatorRecord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.size_validatorRecord

/--
info: 'PqRegistrationsFv.queueOf_addValidator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueOf_addValidator

/--
info: 'PqRegistrationsFv.drain_validator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.drain_validator

/--
info: 'PqRegistrationsFv.addValidator_inhibited' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.addValidator_inhibited

/--
info: 'PqRegistrationsFv.fifo_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.fifo_validator

/--
info: 'PqRegistrationsFv.queueBounded_validator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueBounded_validator

/--
info: 'PqRegistrationsFv.builderRecord_ofNat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.builderRecord_ofNat

/--
info: 'PqRegistrationsFv.size_builderRecord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.size_builderRecord

/--
info: 'PqRegistrationsFv.queueOf_addBuilder' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueOf_addBuilder

/--
info: 'PqRegistrationsFv.drain_builder' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.drain_builder

/--
info: 'PqRegistrationsFv.addBuilder_inhibited' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.addBuilder_inhibited

/--
info: 'PqRegistrationsFv.fifo_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.fifo_builder

/--
info: 'PqRegistrationsFv.queueBounded_builder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.queueBounded_builder

/--
info: 'PqRegistrationsFv.builderRecordOf_requestWords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.builderRecordOf_requestWords

/--
info: 'PqRegistrationsFv.validatorRecordOf_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.validatorRecordOf_words

/--
info: 'PqRegistrationsFv.validatorRecordOf_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.validatorRecordOf_log

/--
info: 'PqRegistrationsFv.validatorRecordOf_added' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.validatorRecordOf_added

/--
info: 'PqRegistrationsFv.builderRecordOf_added' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.builderRecordOf_added

/--
info: 'PqRegistrationsFv.fifo_validator_logs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.fifo_validator_logs

/--
info: 'PqRegistrationsFv.fifo_builder_logs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PqRegistrationsFv.fifo_builder_logs

/--
info: 'PqRegistrationsFv.Validator.add_live_validator_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_live_validator_split

/--
info: 'PqRegistrationsFv.Validator.add_live_validator_split_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.add_live_validator_split_start

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator_split

/--
info: 'PqRegistrationsFv.Validator.ok_iff_accepts_validator_split_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Validator.ok_iff_accepts_validator_split_start

/--
info: 'PqRegistrationsFv.Builder.add_live_builder_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_live_builder_split

/--
info: 'PqRegistrationsFv.Builder.add_live_builder_split_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.add_live_builder_split_start

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder_split

/--
info: 'PqRegistrationsFv.Builder.ok_iff_accepts_builder_split_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PqRegistrationsFv.Builder.ok_iff_accepts_builder_split_start
