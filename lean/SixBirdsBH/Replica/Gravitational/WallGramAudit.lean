import SixBirdsBH.Replica.Gravitational.WallGramDual
import SixBirdsBH.Replica.Gravitational.WallGramSolve
import SixBirdsBH.Replica.Gravitational.WallGramCovariance
import SixBirdsBH.Replica.Gravitational.WallGramWinding
import SixBirdsBH.Replica.Gravitational.WallGramResidual
import SixBirdsBH.Replica.Gravitational.WallGramTrace
import SixBirdsBH.Replica.Gravitational.WallGramReturn

/- Focused rejecting audit of all 99 M2 physical-correction WallGram declarations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.SymPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chebT
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symFeature
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symPoly
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dualCos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGram
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chebT_cos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chebT_abs_le_one
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chebT_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symFeature_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symPoly_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symFeature_cos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symFeature_abs_le_one
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.card_symPair_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.abs_sin_nat_mul_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dualCos_eq_mul_sin
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.abs_dualCos_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.integral_cos_int_mul_pi
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cos_orthog
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dualCos_orthog
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dual_extract
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patchK_cont_uncurry
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patchK_cont_right
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patchK_cont_left
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symPoly_cont_uncurry
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.symPoly_cont_right
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.kernel_floor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.native_continuous_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGram_symm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGram_quad
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.angle_cs
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gram_coercivity

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGramMat
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGram_mulVec_injective
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGram_isUnit_det
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramSolve
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramPoly
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramSolve_spec
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramSolve_unique
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramPoly_moment
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramSolve_sup_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chebT_chamber_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramPoly_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gramPoly_pairGrowth

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covDiagCoeff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covFunctional
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covAngle
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.kernelMul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.covWeight_bounds
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.basis2D_inner
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.finite_bessel_2d
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ibp_twice_cos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cov_feature_bound

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingScore
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingBsqTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingBsq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingBlinTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingBlin
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_bsq_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_blin_bound

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cMark
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cRes
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cMark_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cRes_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ResCollarSpec
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualCollar
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualH
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualKernelQ
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualNative
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualKernelBound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualNativeBound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualKernelBound_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualNativeBound_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualH_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualH_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualKernelQ_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residualKernelQ_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residual_native_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residual_native_feature_bound

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wJac
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_jacobi_sq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wJac_small_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wJac_large_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tracePlusTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceMinusTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tracePlus
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceMinus
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceSplit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_split_bound

#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalDefect
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalDefect_feature_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalDefectVec
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalSourcePoly
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalSourcePoly_moment
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalSourcePoly_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physicalSourcePoly_pairGrowth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_gram_width_return
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_gram_width_posterior
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_gram_width_posterior_const
