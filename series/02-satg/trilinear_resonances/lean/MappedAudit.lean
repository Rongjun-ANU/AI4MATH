import SATG.Main

-- Supplemental review queries. Run separately in an isolated rebuild.
set_option pp.universes true
set_option pp.proofs false

#print SATG.CGLAllCasesStatement
#print SATG.Data.UniformLargeValuesStatement
#print SATG.Data.UniformMagnitudeStatement
#print SATG.Data.UniformMStatement
#print SATG.Data.SequenceStabilityStatement
#print SATG.Data.UniformStabilityStatement
#print SATG.Data.InRange
#print SATG.Data.Q
#print SATG.Data.Q0
#print SATG.Data.M
#print SATG.Data.defect
#print SATG.Data.phaseMin
#check @SATG.Data
#print SATG.Data
#check @SATG.Data.Character.intervalResidue_injective
#print axioms SATG.Data.Character.intervalResidue_injective
#check @SATG.Data.Q_attained
#print axioms SATG.Data.Q_attained
#check @SATG.Data.norm_trilinearSum_le_Q
#print axioms SATG.Data.norm_trilinearSum_le_Q
#check @SATG.Data.uniformMagnitude_implies_uniformM
#print axioms SATG.Data.uniformMagnitude_implies_uniformM
#check @SATG.Data.Character.phaseMin_eq
#print axioms SATG.Data.Character.phaseMin_eq
#check @SATG.Data.Character.phaseMin_attained_triple
#print axioms SATG.Data.Character.phaseMin_attained_triple
#check @SATG.Data.Character.trilinear_character_expansion
#print axioms SATG.Data.Character.trilinear_character_expansion
#check @SATG.Data.Character.charCoefficient_principal
#print axioms SATG.Data.Character.charCoefficient_principal
#check @SATG.Data.Character.norm_charCoefficient_of_ne_one
#print axioms SATG.Data.Character.norm_charCoefficient_of_ne_one
#check @SATG.Data.Character.parseval
#print axioms SATG.Data.Character.parseval
#check @SATG.Data.Character.parseval_le
#print axioms SATG.Data.Character.parseval_le
#check @SATG.Data.Character.parseval_units
#print axioms SATG.Data.Character.parseval_units
#check @SATG.Data.Character.common_character_witness
#print axioms SATG.Data.Character.common_character_witness
#check @SATG.Data.Character.common_character_Q0_witness
#print axioms SATG.Data.Character.common_character_Q0_witness
#check @SATG.Data.Character.Q_lower_bound
#print axioms SATG.Data.Character.Q_lower_bound
#check @SATG.Data.completed_dual_unit
#print axioms SATG.Data.completed_dual_unit
#check @SATG.Data.completed_dual_interval
#print axioms SATG.Data.completed_dual_interval
#check @SATG.Data.second_dual
#print axioms SATG.Data.second_dual
#check @SATG.Data.offDiagonal_eq_centred
#print axioms SATG.Data.offDiagonal_eq_centred
#check @SATG.Data.offDiagonal_eq_zero_of_energyFull_eq_zero
#print axioms SATG.Data.offDiagonal_eq_zero_of_energyFull_eq_zero
#check @SATG.Data.centredDefect_mean_zero
#print axioms SATG.Data.centredDefect_mean_zero
#check @SATG.Data.withH
#print axioms SATG.Data.withH
#check @SATG.Data.pair_cauchy_first
#print axioms SATG.Data.pair_cauchy_first
#check @SATG.Data.pair_cauchy_second
#print axioms SATG.Data.pair_cauchy_second
#check @SATG.Data.pair_cauchy_third
#print axioms SATG.Data.pair_cauchy_third
#check @SATG.Data.uncentred_obstruction_of_attained
#print axioms SATG.Data.uncentred_obstruction_of_attained
#check @SATG.Data.uniformLargeValues_of_cgl
#print axioms SATG.Data.uniformLargeValues_of_cgl
#check @SATG.Data.uniformTruncatedThirdMoment_of_largeValues
#print axioms SATG.Data.uniformTruncatedThirdMoment_of_largeValues
#check @SATG.Data.uniformTruncatedThirdMoment_of_cgl
#print axioms SATG.Data.uniformTruncatedThirdMoment_of_cgl
#check @SATG.Data.generalUpperBound_of_cgl
#print axioms SATG.Data.generalUpperBound_of_cgl
#check @SATG.Data.critical_lower_bound
#print axioms SATG.Data.critical_lower_bound
#check @SATG.Data.generalTerms_le_critical
#print axioms SATG.Data.generalTerms_le_critical
#check @SATG.Data.criticalUpperBound_of_cgl
#print axioms SATG.Data.criticalUpperBound_of_cgl
#check @SATG.Data.E_le_slack
#print axioms SATG.Data.E_le_slack
#check @SATG.Data.simultaneousLargeSet_card_subcritical
#print axioms SATG.Data.simultaneousLargeSet_card_subcritical
#check @SATG.Data.discarded_tripleProductSum_le_of_thirdMoment
#print axioms SATG.Data.discarded_tripleProductSum_le_of_thirdMoment
#check @SATG.Data.tendsto_discarded_subcritical
#print axioms SATG.Data.tendsto_discarded_subcritical
#check @SATG.Data.norm_sum_ratioCharacter_le
#print axioms SATG.Data.norm_sum_ratioCharacter_le
#check @SATG.Data.gram_operator_norm_le_checked
#print axioms SATG.Data.gram_operator_norm_le_checked
#check @SATG.Data.largeSet_energy_le_checked
#print axioms SATG.Data.largeSet_energy_le_checked
#check @SATG.Data.largeSet_energy_empty
#print axioms SATG.Data.largeSet_energy_empty
#check @SATG.Data.largeSet_energy_singleton
#print axioms SATG.Data.largeSet_energy_singleton
#check @SATG.Data.trilinear_div_Q0_le_majorant
#print axioms SATG.Data.trilinear_div_Q0_le_majorant
#check @SATG.Data.tripleProductSum_large_le_one_add_gram
#print axioms SATG.Data.tripleProductSum_large_le_one_add_gram
#check @SATG.Data.uniformMagnitude_of_cgl
#print axioms SATG.Data.uniformMagnitude_of_cgl
#check @SATG.Data.sharp_magnitude_of_cgl
#print axioms SATG.Data.sharp_magnitude_of_cgl
#check @SATG.Data.sharp_magnitude_M_of_cgl
#print axioms SATG.Data.sharp_magnitude_M_of_cgl
#check @SATG.Data.tendsto_defect_of_nearMaximiser_largeSet
#print axioms SATG.Data.tendsto_defect_of_nearMaximiser_largeSet
#check @SATG.Data.tendsto_defect_of_cgl_and_magnitude
#print axioms SATG.Data.tendsto_defect_of_cgl_and_magnitude
#check @SATG.Data.common_character_stability_of_cgl
#print axioms SATG.Data.common_character_stability_of_cgl
#check @SATG.Data.common_character_stability_uniform_of_cgl
#print axioms SATG.Data.common_character_stability_uniform_of_cgl
#check @SATG.Data.uniformStability_iff_sequenceStability
#print axioms SATG.Data.uniformStability_iff_sequenceStability
#check @SATG.Data.main_magnitude_and_stability_of_cgl
#print axioms SATG.Data.main_magnitude_and_stability_of_cgl
#check @SATG.Data.main_magnitude_and_uniform_stability_of_cgl
#print axioms SATG.Data.main_magnitude_and_uniform_stability_of_cgl
#check @SATG.Data.scaled_maximiser_example
#print axioms SATG.Data.scaled_maximiser_example
#check @SATG.Data.scaled_maximiser_log_example
#print axioms SATG.Data.scaled_maximiser_log_example
#check @SATG.Data.no_uniform_power_rate_for_scaled_maximisers
#print axioms SATG.Data.no_uniform_power_rate_for_scaled_maximisers
#check @SATG.Data.no_fixed_power_rate_for_scaled_maximisers
#print axioms SATG.Data.no_fixed_power_rate_for_scaled_maximisers
