import SixBirdsBH.Replica.Gravitational.PacketPhysicalDisk
import SixBirdsBH.Replica.Gravitational.PacketLaplaceJets
import SixBirdsBH.Replica.Gravitational.PacketContourTransfer
import SixBirdsBH.Replica.Gravitational.PacketEulerReturn

/-!
# Rejecting Axiom Audit — Quantitative Euler Native Return (`prop:replica`)
-/

-- PacketPhysicalDisk.lean (9)
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.disk_shift_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.disk_shift_tendsto_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.eightPacketWeight_disk_integral
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.euler_sinh_prod
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.prelimitDensity
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.prelimitDensity_eq
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.prelimitDensity_tendsto_disk_uniform
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.prelimitDensity_tendsto_disk_uniform.match_1_2
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.prelimitProdTerm

-- PacketLaplaceJets.lean (6)
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.cauchy_iteratedDeriv_zero_le
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.cov_eq_polarize
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.cum3_eq_polarize
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.one_sided_laplace_centered_moment
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.one_sided_laplace_cumulants
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.one_sided_laplace_moments

-- PacketContourTransfer.lean (66)
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.B_diagRem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.B_diagWall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.B_osc
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.c_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.diagRem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.diagSmoothCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hB_diagRem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hB_diagWall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hB_osc
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hDiagRem_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hDiag_compat
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hDiag_cont
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hDiag_decomp
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hK_src
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hOsc_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hOsc_smooth
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hc_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.hκ₀
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.oscNeg
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.oscPos
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.tilted
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.tilted.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.LimitingContourInterface.κ₀
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.B_G1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.B_rem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.B_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.C0
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.G1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hB_G1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hB_rem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hB_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hCov0_compat
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hCov1_compat
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hExpand
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hG1_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hG1_diff
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hLogDet_det
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hLogDet_im
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hLogDet_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hRem_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hRem_diff
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.hr
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.logDet
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.r
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.TiltedContourData.rem
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.diagSmoothCoeff_one_eq_physicalHandleCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.diagSmoothCoeff_two_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.diagSmoothCoeff_zero_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.exp_neg_le_inv_pow
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.expect_eq_diag_kernel_integral
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.ibpOp
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.ibpOp.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.invPhaseDeriv
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.linearStat
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.linearStat.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.linearStat_measurable
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.linearStat_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.oscillatory_ibp3_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.phaseXi
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.raw_mean_expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.raw_var_and_cum3_expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.tilted_C0_eq_physicalAnnulusCoeff
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.tilted_G1_second_deriv_eq_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.tilted_laplace_bridge

-- PacketEulerReturn.lean (10)
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.eightPacketWeight_contDiff24
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.euler_native_return
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.packet_eq_linearStat
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.physicalAnnulusCoeff_add
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.physicalPacketAnnulusCov
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.physicalPacketHandleMean
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.physicalPacketHandleMean.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.raw_eight_packet_cov_expansion
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.raw_eight_packet_cum3_bound
#print axioms SixBirdsBH.Replica.Gravitational.PacketEuler.raw_eight_packet_mean_expansion
