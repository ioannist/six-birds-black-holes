import SixBirdsBH.AllSixFinite.Main

/-!
# Standalone Axiom Audit for `SixBirdsBH.AllSixFinite`

Zero modifications to signed-off `AxiomAudit.lean` or `AxiomAuditTheory.lean`.
Run via: `cd lean && lake env lean AxiomAuditAllSixFinite.lean`.
Every exported theorem must depend ONLY on standard Lean logical axioms
(`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx` or custom axioms.
-/

open SixBirdsBH.AllSixFinite

#print axioms all_six_finite_unification_master
#print axioms all_six_obstructions_and_minimality
#print axioms all_six_five_wire_unified_closure

-- Constituent checks across all 8 submodules
#print axioms no_classical_shared_center
#print axioms full_support_gamma_excludes_shared_native
#print axioms classical_cut_balanced_sector_deficit
#print axioms p37_no_storage_isometric_intertwiner
#print axioms closed_suffix_law_eq_iff
#print axioms placed_word_excludes_p41_probability
#print axioms native_word_excludes_p41_probability
#print axioms tropical_no_strict_valley
#print axioms fixed_wire_no_vanishing_localization
#print axioms early_bell_catalog_minimality
#print axioms scheduled_fixed_bell_partner_minimality
#print axioms classical_core_closure
#print axioms quantum_core_closure
#print axioms recovery_budgets
#print axioms source_resource_return
#print axioms physical_xi_profile
#print axioms supported_petz_returns_operator
#print axioms c5_exact_joint_tables
#print axioms c5_matched_G0_F37
#print axioms c5_matched_G0_no_joint_access
#print axioms c5_actual_shared_B
#print axioms c5_flagged_actual_optimum
#print axioms c5_actual_cech_selected_yes
#print axioms c5_g0_compiled_law
#print axioms c5_earlier_binary_calibration
#print axioms c5_record_has_no_all_late_clock_preserving_cover
#print axioms t1_clock_one_radiation
#print axioms t1_terminal_inverse
#print axioms t1_terminal_catalog_injective
#print axioms t1_hidden_fiber_bits
#print axioms t2_terminal_energy_transport
#print axioms t2_actual_gibbs
#print axioms t3_actual_scan
#print axioms t3_terminal_separates_orders
#print axioms t3_stationary_scan
#print axioms t7_exact_minimax_radii
#print axioms t8_marker_store_minimum
#print axioms t8_attained_later_marker
#print axioms t8_actual_spt6
#print axioms t9_pair_permanent_expiry
#print axioms t9_actual_localization_columns
#print axioms t9_localization_exact
#print axioms t9_symmetric_capacity_exact
