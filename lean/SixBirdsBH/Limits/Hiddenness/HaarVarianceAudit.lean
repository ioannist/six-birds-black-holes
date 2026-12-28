import SixBirdsBH.Limits.Hiddenness.HaarFourthMomentReturn

/-!
# Rejecting Axiom Audit for A3.3b (`HaarProjectionCycles`, `HaarCutContraction`, `HaarVarianceCertificate`, `HaarFourthMomentReturn`)

Enumerates all `90` non-private declarations across the four substantive A3.3b modules
(38 + 13 + 28 + 11). Every `#print axioms` line must remain strictly inside
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.
-/

-- Module 1: HaarProjectionCycles (38 non-private declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarMatrixMeasurable
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarMatrixBorel
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarUnitaryCompact
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarFrameHaarProb
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.Perm4Class
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.fixedCount4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.twoCycleElems4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.perm4Class
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.classCycles
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cycleCount4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.classRep
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.fixedCount4_conj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.twoCycleElems4_conj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.perm4Class_conj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cycleCount4_conj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.fixedCount4_inv
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.twoCycleElems4_inv
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.perm4Class_inv
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cycleCount4_inv
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.perm4Class_classRep
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.exists_conj_classRep
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.copyPermMatrix_comm_tensorPower_any
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_mul_tensorPower_conj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_mul_tensorPower_eq
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_classRep_mul_tensorPower
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_mul_tensorPower_idempotent
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_conjTranspose_mul
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_copyPerm_mul_tensorPower_orbit
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.hermRe
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.hermIm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.herm_decomp
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.traceLeftCLM
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.traceLeftCLM_apply
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_mul_haarAverage
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarAverage_trace_copyPerm_densityPower4s
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.checkpoint_haarAverage_cyc4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.checkpoint_haarAverage_dbl2

-- Module 2: HaarCutContraction (13 non-private declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarCutMatrixMeasurable
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarCutMatrixBorel
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarCutUnitaryCompact
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarCutFrameHaarProb
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cutTupleEquiv
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cutPermMatrix
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_cutPerm_mul_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_cutPerm_mul_tensorPower
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_cutPerm_trans2_density
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.trace_cutPerm_dbl2_density
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarIntegral_cutPurity_eq_trace
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarIntegral_cutPurity_sq_eq_trace
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.cutSwapPadded_haarAverage_eq_trace_cutPerm

-- Module 3: HaarVarianceCertificate (28 non-private declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.classCycleHist
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.expectedHist
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.classCycleHist_eq_expected
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.classPoly
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.sumClasses
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.sum_perm4_by_class
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.sum_class_pow_cycleCount4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.sum_class_pow_cycleCount4_invol
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.wgQ
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.wgW
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.wgZ
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_id
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_trans2
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_dbl2
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_cyc3
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_cyc4
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.gram_row_all
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.scaled_haarAverage_eq_sum_wgZ
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.meanContractNum
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.secondContractNum
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.meanContractNum_poly
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.varianceContractNum_poly
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.scaled_haarMoments_eq_contractNum
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarIntegral_cutPurity_eq_invariantPurity
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVariance_cutPurity_eq
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarianceExpr
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.control_boundaries
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.control_four_two_two_one

-- Module 4: HaarFourthMomentReturn (11 non-private declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarRetMatrixMeasurable
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarRetMatrixBorel
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarRetUnitaryCompact
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarRetFrameHaarProb
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarVarianceExpr_le_sharp
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.sharp_const_lt_twelve
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haarCenteredPurityMoment_one_eq_variance
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haar_fourth_moment_sharp
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haar_fourth_moment
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.haar_fourth_moment_schedules
#print axioms SixBirdsBH.Limits.Hiddenness.HaarVariance.native_iid_selected_without_variance
