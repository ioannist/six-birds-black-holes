import SixBirdsBH.Replica.Gravitational.ReplicaQJTSourceReturn

/-!
# Rejecting Axiom Audit for Literal Prescribed `q`-JT Source Construction (A3.1)

Audits all 112 public declarations across the three A3.1 modules:
- `ReplicaQJTDensity` (35 declarations, including `abbrev qjtMesh`)
- `ReplicaQJTQuantile` (65 declarations)
- `ReplicaQJTSourceReturn` (12 declarations)
-/

-- ReplicaQJTDensity (35)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMesh
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMesh_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMesh_le_one
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMesh_tendsto_nhdsWithin
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtQ_eq_canonicalHeatQ
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtARaw_eq_bohrRawRadius
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalEdgeDensity_eq_diracRhoS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawH
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtEdgeMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_continuous
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_cont
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_nonneg_all
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_pos_open
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawH_pos_open
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawH_C1
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_C1
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_int_one
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_fac
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtEdgeMass_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalHeatEdgeFactor_le_cube
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtEdgeMass_ge_cube
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtEdgeMass_tendsto_atTop
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_pullback_eq
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQGammaModSq_one_le_one
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQGammaModSq_one_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQEdgeDensity_ge_on_Ioc
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQEdgeDensity_le_exp_two
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRhoS_le_sq_on_Icc
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQEdgeDensity_le_sq_on_Ioc
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRhoS_le_exp_envelope
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQEdgeDensity_le_exp_envelope
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.canonicalQEdgeDensity_tendsto_diracRhoS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.continuousOn_canonicalQEdgeDensity_Ioo

-- ReplicaQJTQuantile (65)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRho_strictMonoOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.le_sinh_of_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonCoeff
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonCoeff_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRho_ge_sqrt
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_zero
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.hasDerivAt_qjtMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.continuous_qjtMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_strictMonoOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_le_mul_diracRho
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_le_cube_div
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_ge_linear
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_tendsto_atTop
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_surjOn_Ici
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_qjtCanonInv
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_qjtMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_zero
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_strictMonoOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_tendsto_atTop
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtCanonInv_continuousOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.hasDerivAt_qjtCanonInv
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.contDiffOn_qjtCanonInv_Ioi
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtLCut
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtR
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtLCut_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_qjtLCut
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtLCut_tendsto_atTop
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass_pos_open
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass_right
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass_left
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.hasDerivAt_qjtTailMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.continuous_qjtTailMass
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon_continuousOn
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon_right_zero
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon_left_Lcut
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon_pos_open
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.hasDerivAt_qjtECanon
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtECanon_C1
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtAngle_mem_Ioo
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtTailMass_pull_eq_integral
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_qjtR_eq_integral
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.hasDerivAt_qjtR
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtDenomFloor
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtDenomFloor_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtDenomFloor_cube
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRho_qjtR_ge_on_Ioc
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.one_mem_qjtAngle_Ioo
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRho_qjtR_ge_one
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtUniformA0
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtUniformA0_pos
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.abs_deriv_qjtR_small
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.abs_deriv_qjtR_large
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRho_le_envelope
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawRSup
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawR_le_sup
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawRSup_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawGLip
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRawGLip_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.abs_deriv_qjtECanon_le

-- ReplicaQJTSourceReturn (12)
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.diracRhoS_eq_mul_diracRho
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtMass_diracEnergyS_eq_integral
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.eventually_mem_qjtAngle_Ioo
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtIntegral_tendsto_diracRhoS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtR_tendsto_diracEnergyS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.deriv_qjtR_tendsto
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.qjtRho_tendsto_diracRhoS
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.literalPrescribedQJTData
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.literal_qjt_staged_collision_application
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.LiteralQJTGravitationalData
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.LiteralQJTGravitationalData.toOriginalGravitationalData
#print axioms SixBirdsBH.Replica.Gravitational.ReplicaCoMoving.literal_qjt_original_f22_no_open_window_agreement
