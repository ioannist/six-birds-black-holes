import SixBirdsBH.Replica.Gravitational.WallPinchBound
import SixBirdsBH.Replica.Gravitational.WallPinchTransport
import SixBirdsBH.Replica.Gravitational.WallPinchLimit
import SixBirdsBH.Replica.Gravitational.WallPinchPosterior

/-!
# Rejecting Axiom Audit — Pinched Native Limit and Single-Witness Return
-/

-- WallPinchBound.lean (16)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.empProb_old_marginal
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.exists_cumulantProdFlatCent_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.exists_pinch_cactus_uniform_bounds
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.fourEdgeFlatTriplePred.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.geodesicWordMeanFlatProbPred.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.norm_chartAlpha_sub_one_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.norm_inv_sqrt_one_sub_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchConnectedGamma_sub_linearCent_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchConnectedGamma_sub_linearCent_le.match_1_8
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCentGamma
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinch_denom_mul_empProb_le_one
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinch_single_cactus_abs_sum_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.realizedEdges.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.sum_prod_erase_eq_old_avg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.sum_prod_erase_eq_old_avg.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.sum_prod_erase_eq_old_avg.match_1_3

-- WallPinchTransport.lean (23)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.classicalLocation_sub_coarseCentroid_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.eff_interchangeExpect_l1_disp_tendsto_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.eff_interchangeExpect_l1_disp_tendsto_zero.match_1_8
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.empProb_mul_weightMean_eq_rankSum
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchTrMeasPerm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchTrSingPerm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.interchangeExpect_l1_disp_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.interchangeExpect_l2_disp_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permL1Disp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permL1Disp_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.physical_weights_uc_on_chamber
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchQuadDen
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchQuadDen.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchQuadNum
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchQuadNum.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchRankNum
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchRankNum.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchRankNum.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchRankNum_centroid_eq_quad
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchRankRatio_sub_quadRatio_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.sample_centroid_eq_quadDen
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.sum_oldCoord_eq_avg
#print axioms SixBirdsBH.Replica.Gravitational.WallFactory.interchangeExpect.eq_1

-- WallPinchLimit.lean (23)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_11
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_13
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_15
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_25
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_5
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_7
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.distinctCorners_fin4_iff.match_1_9
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.empProb_div_succ_sum_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.empProb_sq_sum_le_inv_J
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.empProb_sum_eq_one
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCentGamma_sub_rankRatio_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_10
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_12
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_14
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_16
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_6
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchLinearCent_inner_eq.match_1_8
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchNativeConst
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchQuadRatio_tendsto_nativeConst
#print axioms SixBirdsBH.Replica.Gravitational.WallCoarse.gapEnd.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cap.eq_1

-- WallPinchPosterior.lean (13)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostBorelMat
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostCompactU
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostMeasMat
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostMeasPerm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostProbHaar
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instPinchPostSingPerm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.m4c2_avgTrace_tendsto_nativeConst
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.m4c2_selected_physical_root_return
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permL1Disp.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchGoodEvent.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pinchNativeConst.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalSourcePoly.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torusSpectrum.congr_simp

