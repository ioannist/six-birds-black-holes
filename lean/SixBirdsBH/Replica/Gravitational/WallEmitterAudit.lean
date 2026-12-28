import SixBirdsBH.Replica.Gravitational.WallEmitterSource
import SixBirdsBH.Replica.Gravitational.WallEmitterTick
import SixBirdsBH.Replica.Gravitational.WallEmitterRates
import SixBirdsBH.Replica.Gravitational.WallEmitterPrefix
import SixBirdsBH.Replica.Gravitational.WallEmitterReturn

/-!
# Rejecting Axiom Audit — Selected Physical Emitter Return (`prop:cooling` (iii))
-/

-- WallEmitterSource.lean (50)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.EmitterState
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.PermSample
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.blockFrameConj_apply_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.blockFrameConj_entry_norm_le
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.blockFrameConj_normSq_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.bohrMehlerKernel_chamber_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.bohrMehlerKernel_symm_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.draw_eq_of_vec_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCoupling
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCoupling.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCouplingPre
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCouplingPre.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCouplingPre_normSq_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCoupling_memLp_four
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCoupling_offDiag_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterEnergy
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterEnergy_injective
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterEnergy_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterGKernel_chamber_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLaw
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLaw.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLaw_ae_of_perm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLaw_isProbability
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.fullPhysMat.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsDensity
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsDensity_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop_denom_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop_denom_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsPop_sum_one
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.integrable_and_integral_emitterLaw
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.integral_factoryMeasure_eq_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.l2_opNorm_le_sum_abs
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.memLp_four_of_integrable_norm_pow_four
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.nativeGKernel_sq_chamber
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pairAmp_fourth_moment_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pairAmp_symm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSampleMeasure
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSampleMeasure_isProbability
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSample_coupling_memLp_four
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSample_coupling_norm_pow_four_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSample_coupling_norm_pow_four_integrable.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitter
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitter.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitter_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.physicalSourcePoly_symm
#print axioms SixBirdsBH.Replica.Gravitational.WallFactory.factoryMeasure.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedSquare.congr_simp

-- WallEmitterTick.lean (21)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitter_general_tag_tick_limits
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitter_general_tag_tick_limits.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitter_prob_tag_tick_limits
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instOneOp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instOneRate
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instOneRate_nonneg_and_null
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instTwoRate
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.negUnitTag
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.negUnitTag_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.negUnitTag_mem
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.posUnitTag
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.posUnitTag_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.posUnitTag_mem
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickOneOp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickOneOp_eq_yes_branch
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickOneWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickOneWeight.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickOneWeight_nonneg_and_null
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickTwoWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tickTwoWeight.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.unitTag_decomp

-- WallEmitterRates.lean (16)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.abs_normSq_add_sub
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterConnConst
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterConnConst_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLaw.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitter_rates_close_to_avg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitter_rates_close_to_avg.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.gibbsDensity.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instOneRate_pre_eq_placedSingle
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.instTwoRate_pre_eq_placedDouble
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitter.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallFactory.factorySlot.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedBare.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedDouble.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedSingle.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateA.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateQ.congr_simp

-- WallEmitterPrefix.lean (26)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterCoupling_memLp_four_legal
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLawLegal
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLawLegal.eq_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLawLegal_ae_of_perm
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLawLegal_eq_of_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.emitterLawLegal_isProbability
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.integrable_and_integral_emitterLawLegal
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.legalFieldArg
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.legalFieldArg_chamber_ae
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.legalFieldArg_eq_clamp_of_not_tail
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.legalFieldArg_eq_of_tail
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.legalFieldArg_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pairAmpScale_fixed_dim_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.pairAmp_fourth_moment_bound_of_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSample_coupling_norm_pow_four_integrable_of_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permSample_coupling_norm_pow_four_integrable_of_scale.match_1_1
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitterLegal
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitterLegal.congr_simp
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitterLegal_eq_of_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitterLegal_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.permToEmitterLegal_snd_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tailChamberReady
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.tailChamberReady_eventually
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.torusSpectrum_fixed_dim_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.wind_fixed_dim_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sampleVariance.congr_simp

-- WallEmitterReturn.lean (2)
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.m5_cooling_tagged_emitter_return
#print axioms SixBirdsBH.Replica.Gravitational.WallChart.m5_cooling_tagged_emitter_return.match_1_8

