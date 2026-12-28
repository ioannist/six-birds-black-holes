import SixBirdsBH.Replica.Gravitational.WallRootContraction
import SixBirdsBH.Replica.Gravitational.WallRootMean
import SixBirdsBH.Replica.Gravitational.WallRootJoint
import SixBirdsBH.Replica.Gravitational.WallRootReturn

/-!
# Rejecting Axiom Audit — Simultaneous Physical Mean and Cap Root Return
-/

-- WallRootContraction.lean (10)
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.banach_closed_ball_two_point_root
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.blockDiagEquiv
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.blockDiagEquiv_apply
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.blockDiagEquiv_symm_apply
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.blockDiagEquiv_symm_opNorm_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.fderiv_and_two_point_of_hess_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.lpCoordCLM
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_blockOp_le_hs
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_sum_smul_le_l2
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_toLp_smul_eq

-- WallRootMean.lean (3)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.physFullMeanMapDeriv1.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.full_mean_root_of_package
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.full_mean_root_of_package.match_1_1

-- WallRootJoint.lean (26)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.condFullFourCycle.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.condFullFourCycleDeriv1.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.hsNormSq.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.AugHead
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.augEval
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.augEval.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.full_joint_root_of_package
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.full_joint_root_of_package.match_1_10
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.full_joint_root_of_package.match_1_2
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instBorelSpaceHsHead
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instBorelSpaceHsOp
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instBorelSpaceMatrixComplex_sixBirdsBH
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSingletonClassPermFin_sixBirdsBH
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpaceHsHead
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpaceHsOp
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpaceMatrixComplex_sixBirdsBH
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpacePermFin_sixBirdsBH
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.jointResidual
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.jointResidual.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.jointResidual.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.lpSingleCLM
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.lpSingleCLM.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.lp_integrable_of_coords
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.mat_cancel_of_mul_eq_one
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.mat_mul_hsHead_sq_sum_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.whitenedTarget

-- WallRootReturn.lean (50)
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capBound
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capKernel
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capKernel_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capProfile
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capProfile_int
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.capProfile_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.rawBound
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.rawConst
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.rawConst_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.FourPrimaryTargetData.rawIntegral
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.abs_capTargetFunctional_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.abs_dressedFourEval_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.abs_rawTargetFunctional_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.b₀_lt_targetLengthCap
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capModeFilter
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capModeFilter.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capTargetFunctional
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capTargetFunctional_eq_zero_of_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capTargetVec
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.capTargetVec_eq_zero_of_lt
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.ceilHead
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.ceilHead_div_log_tendsto_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.cheb_cos_orthog
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.complexLab_N_ge_one
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.dressedFourEval
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.hsHead_coe_continuous
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instBorelSpaceHsHead_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instBorelSpaceMatrixComplex_sixBirdsBH_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSingletonClassPermFin_sixBirdsBH_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpaceHsHead_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpaceMatrixComplex_sixBirdsBH_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.instMeasurableSpacePermFin_sixBirdsBH_1
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.m4b4_selected_physical_root_return
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_capTargetVec_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_rawTargetVec_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.norm_rieszHead_le
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.physicalHeadSobolev
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.physicalHeadSobolev_ge_three
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.physicalModeWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.physicalModeWeight_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.physicalModeWeight_ge_one
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.qHermiteChebCoeff
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.qHermiteChebDeg
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.rawFourPrimaryScale
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.rawFourPrimaryScale_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.rawTargetFunctional
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.rawTargetVec
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.rieszHead
#print axioms SixBirdsBH.Replica.Gravitational.WallRoot.targetLengthCap

