import SixBirdsBH.Replica.Gravitational.ReplicaOriginalMismatch

/-!
# Rejecting Axiom Audit for Original Two-Time `F₂₂` No-Open-Window Obstruction

Audits all 75 public declarations across the four original-observable sewing modules:
- `ReplicaThermalStrictness` (9 declarations)
- `ReplicaDoubleCapPrimitive` (37 declarations)
- `ReplicaComplexArcTransfer` (16 declarations)
- `ReplicaOriginalMismatch` (13 declarations)
-/

-- ReplicaThermalStrictness (9)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.thermalExponent
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.thermalHandleRatio
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.thermalExponent_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.jtTrumpet_div_canonZ
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.mul_exp_neg_div_strictMono
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.thermalHandleRatio_eq_integral
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.integrableOn_thermalRatio_integrand
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.thermalHandleRatio_strictMonoOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.normalizedResidue_pos

-- ReplicaDoubleCapPrimitive (37)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.timeStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.complexTimeZ
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.complexTimeZ_ofReal
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.isOpen_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.convex_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.zero_mem_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.beta_mem_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.isOpen_timeStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.convex_timeStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.isPreconnected_timeStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.complexTimeZ_mem_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.capAlpha_mem_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arc_re_pos_of_mem_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.stripPrimitive
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.stripSecondPrimitive
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.hasDerivAt_stripPrimitive
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.differentiableOn_stripPrimitive
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.hasDerivAt_stripSecondPrimitive
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.doubleCapIntegral_eq_secondPrimitive_eval
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.real_second_deriv_doubleCap_eq
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.analytic_vanish_on_timeStrip_of_real_interval
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.cauchy_lipschitz_on_halfBall
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.cauchy_deriv_bound_on_halfBall
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.differentiableOn_integral_of_hol_dominated
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.stripBox
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.stripBox_props
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.vitali_on_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arcS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arcT
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arcS_re
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.arcT_re
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.compact_arcStrip_bounds
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.norm_cexp_neg_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.exists_upper_bound_of_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.tendstoUniformlyOn_mul_compact
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaDirac.doubleCapIntegral_tendsto_of_tendstoLocallyUniformlyOn

-- ReplicaComplexArcTransfer (16)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.Eq_nonneg_on_Icc
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.featC
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.featRow
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.featMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.differentiableOn_physicalRows_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.norm_physicalFBase_uniform_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.physical_signed_row_interior_complex
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.finiteSineCoeffC
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.weightedSineBilinearC
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.finiteSineCoeffC_re_im
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.norm_weightedSineBilinearC_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.deformedFeatureDerivC
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.norm_sum_featRow_mul_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.norm_physicalQMat_sum_uniform_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.norm_physicalLRow_VRow_sum_uniform_le
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.physical_complex_arc_transfer

-- ReplicaOriginalMismatch (13)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracPartnerQ_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracBaseF0_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.toGravSource
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.toGravSource_exchanged
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.b2GravFull
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.differentiableOn_gF_full_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.differentiableOn_C_FZ_full_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.differentiableOn_J_grav_full_arcStrip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.b2GravFull_eq_doubleCap
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.b2Factor2_eq_b2Factor1_identical
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.OriginalGravitationalData.b2CoMovingJoint
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.original_f22_no_open_window_agreement
