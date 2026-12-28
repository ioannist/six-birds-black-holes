import SixBirdsBH.Replica.Gravitational.PacketNativePath
import SixBirdsBH.Replica.Gravitational.PacketNativeKernel
import SixBirdsBH.Replica.Gravitational.PacketNativeCube
import SixBirdsBH.Replica.Gravitational.PacketNativeReturn

/-!
# Rejecting Axiom Audit — Native-Wall Joint Bounded-Test Limit Return (`prop:replica`)
-/

-- PacketNativePath.lean (30)
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeEll
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeEll.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeEll_le_one
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeEll_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeEll_tendsto_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas_M_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas_intensity_bounds
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas_intensity_eq
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas_intensity_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas_q_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeM
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeM_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeQ
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeQ.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeQ_lt_one
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeQ_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeQ_tendsto_one
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeUnitIntensity
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeUnitIntensity_le
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeUnitIntensity_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeUnitIntensity_tendsto_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_wall_raw_packet_laplace
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.neg_log_nativeQ
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalCoord
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalCoord_mem_wall
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalCoord_physicalEnergy
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalEnergy_physicalCoord
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalJacobian_pos
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.physicalScale_pos

-- PacketNativeKernel.lean (34)
#print axioms SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt.hankel.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt.tiltedWeight.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.K
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.hK_cont
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.hK_unif
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.hμ_laplace
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.hμ_prob
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.NativeLimitingDpp.μ
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finitePhysicalKernel
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finitePhysicalKernel_continuous
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finitePhysicalKernel_eq_of_orthonormal
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finitePhysicalKernel_posSemidef
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finiteRawKernel
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finiteRawKernel_eq_of_orthonormal
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.finite_rank_det_eq_fredholm
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.fredholmDet
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.fredholmDet_tendsto_of_uniform
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.fredholmTerm
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.fredholmTerm_abs_le
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.hankel_zero_det_ne_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.hankel_zero_eq_mass
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.nativeGas.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_dpp_eight_packet_laplace_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_dpp_general_laplace_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_wall_eight_packet_laplace_eq_fredholm
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_wall_general_laplace_eq_fredholm
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.posSemidef_det_le_pow
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.setIntegral_wall_physicalEnergy
#print axioms SixBirdsBH.Replica.Gravitational.PacketSpread.Band.mk.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.PacketSpread.Gas.law.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketSpread.Gas.mk.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.PacketSpread.nativeBand.eq_1

-- PacketNativeCube.lean (30)
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.Cube
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.abs_sub_cutTest_le
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.bounded_continuous_tendsto_of_joint_laplace
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeBoundaryGap
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeBoundaryGap.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeBoundaryGap_le_one
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeBoundaryGap_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCoord
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCoord.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCoord_eq_monomial
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCutoff
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCutoff.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeCutoff_range
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial_add
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial_apply
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial_toCube_of_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubeMonomial_zero
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubePolySubalgebra
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cubePolySubalgebra_separatesPoints
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cube_continuous_tendsto_of_monomials
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cutTest
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cutTest.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cutTest.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.cutTest_toCube_of_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.toCube
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.toCube.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.toCube_apply_of_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.toCube_continuous

-- PacketNativeReturn.lean (17)
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.eightPacketWeight
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.eightPacketWeight.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.eightPacketWeight_continuous
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.eightPacketWeight_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.eightPacketWeight_supp
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalPacketSum
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalPacketSum.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalPacketSum_eightPacketWeight
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalPacketSum_measurable
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalPacketSum_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalSpectrumSum
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalSpectrumSum.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalSpectrumSum_eightPacketWeight
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalSpectrumSum_measurable
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.generalSpectrumSum_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.joint_bounded_test_limit_from_dpp
#print axioms SixBirdsBH.Replica.Gravitational.PacketNative.native_limit_from_dpp

