import SixBirdsBH.Replica.Gravitational.PacketBGWall
import SixBirdsBH.Replica.Gravitational.PacketBGExpansion
import SixBirdsBH.Replica.Gravitational.PacketBGCoefficients
import SixBirdsBH.Replica.Gravitational.PacketBGReturn

/-!
# Rejecting Axiom Audit — Fixed-`ℓ` BG Specialization & Weighted Parity-Cancellation Return (`prop:replica`)
-/

-- PacketBGWall.lean (24)
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.offcritical_profile
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.one_cut_band
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.potential_cont
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.potential_holomorphic
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.soft_edge_shape
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.soft_edges
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.strict_exterior_gap
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGOneCutHyp.unique_wall_equilibrium
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bohrRawDensityWeight_perm
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bohrRawPotentialComplex
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bohrRawPotentialComplexTerm
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bohrRawPotentialComplex_differentiable
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bohrRawPotentialComplex_ofReal
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.chebyshev_T_complex_norm_le
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.chebyshev_T_complex_norm_le.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.collisionSet_volume_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativeWallLaw_integral_eq_ordered
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.native_wall_bg_hyp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.native_wall_mass_eq_factorial_mul_ordered
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.symmetric_box_integral_eq_factorial_mul_ordered
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.tiltedDensity_eq_bohrRawDensityWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.law.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.bohrRawPartition.eq_1

-- PacketBGExpansion.lean (45)
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W1Coeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W1Coeff_neg_one_continuousOn
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W1Coeff_one_continuousOn
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W1Coeff_two_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W1Coeff_zero_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W2Coeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W2Coeff_one_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.W2Coeff_zero_continuousOn
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.calW1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.calW2
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.hW1_asymp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Expansion.hW2_asymp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.BGProp11Input
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgBetaTerm
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgBetaTerm_eq_zero_of_beta_two_odd
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgBetaTerm_one_two_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgBetaTerm_one_zero_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgBetaTerm_two_one_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourCovCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourCovCoeff_one_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourMeanCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourMeanCoeff_two_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourMeanCoeff_zero_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourRadius
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourRadius.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgContourRadius_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgExpansionOfNative
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW1.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW1_continuousOn_compact
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW1_eq_ordered
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW2
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW2.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW2_continuousOn_compact
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW2_eq_ordered
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bgW2_raw_continuousOn_compact
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bg_linearStat_cov_expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.bg_linearStat_mean_expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.linearStat
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativeWallLaw_linearStat_cov_eq_circleIntegral
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativeWallLaw_linearStat_eq_circleIntegral
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.resolventSum
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.sphere_subset_compl_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.sphere_subset_compl_wall_of_gt

-- PacketBGCoefficients.lean (25)
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.covCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.hCov_asymp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.hCov_cont
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.hMean_asymp
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.hMean_cont
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.WeightedRHFixedEllExpansion.meanCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.asymptotic_coeff_unique_one_point
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.asymptotic_coeff_unique_two_point
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.c24Norm
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.c24Norm_le_of_forall
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.c24Norm_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.cov_linearStat_ofReal
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.edgeWeightExponent
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.integral_linearStat_ofReal
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.linearStat_ofReal_eq
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativeWallRealCov
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.realLinearStat
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.rh_cov_coeffs_eq_bg_on_weightedPoly
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.rh_mean_coeffs_eq_bg_on_weightedPoly
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdge
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdgePoly
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdgePolyComplex
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdgePolyComplex_differentiable
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdgePolyComplex_ofReal

-- PacketBGReturn.lean (15)
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.divWeightedEdge
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.divWeightedEdge_contDiff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.exists_poly_c24_near
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.exists_poly_cm_near
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativePacketRawTest
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativePacketRawTest_contDiff
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.nativePacketRawTest_support_strict
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.polyAntideriv
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.polyAntideriv_deriv
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.polyAntideriv_eval_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.polyAntideriv_hasDerivAt
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.rh_parity_vanish_on_canonical_packet_family
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.rh_parity_vanish_on_compact_c24
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.rh_parity_vanish_on_weighted_c24
#print axioms SixBirdsBH.Replica.Gravitational.PacketBG.weightedEdge_divWeightedEdge

