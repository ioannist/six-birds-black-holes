import SixBirdsBH.Singularity.RetirementJetContinuous
import SixBirdsBH.Singularity.RetirementJetEuler
import SixBirdsBH.Singularity.RetirementJetSecond
import SixBirdsBH.Singularity.RetirementAreaSecond
import SixBirdsBH.Singularity.RetirementFrozenSecond
import SixBirdsBH.Singularity.RetirementSlopeEuler
import SixBirdsBH.Singularity.RetirementEulerRecover
import SixBirdsBH.Singularity.RetirementRadialLimits
import SixBirdsBH.Singularity.RetirementAngularInputs
import SixBirdsBH.Singularity.RetirementAngularInequality
import SixBirdsBH.Singularity.RetirementProfileActual
import SixBirdsBH.Singularity.RetirementPaddedOptics
import SixBirdsBH.Singularity.RetirementFixedClockChoice
import SixBirdsBH.Singularity.RetirementSlowTaper
import SixBirdsBH.Singularity.RetirementOutsideJet
import SixBirdsBH.Singularity.RetirementMovingPressure
import SixBirdsBH.Singularity.RetirementThreeWeights

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Singularity.Retirement.Area.moving
#print axioms SixBirdsBH.Singularity.Retirement.Area.second
#print axioms SixBirdsBH.Singularity.Retirement.CJet.exp
#print axioms SixBirdsBH.Singularity.Retirement.CJet.rpow
#print axioms SixBirdsBH.Singularity.Retirement.CJet.power
#print axioms SixBirdsBH.Singularity.Retirement.Jet.recover
#print axioms SixBirdsBH.Singularity.Retirement.Second.one
#print axioms SixBirdsBH.Singularity.Retirement.Second.const
#print axioms SixBirdsBH.Singularity.Retirement.Second.power
#print axioms SixBirdsBH.Singularity.Retirement.Second.slow
#print axioms SixBirdsBH.Singularity.Retirement.Second.fast
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.profile
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.reserve
#print axioms SixBirdsBH.Singularity.Retirement.Wide.slower
#print axioms SixBirdsBH.Singularity.Retirement.Wide.weight_rate
#print axioms SixBirdsBH.Singularity.Retirement.Wide.sat_charge
#print axioms SixBirdsBH.Singularity.Retirement.Wide.taper_rate
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.margin
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.margin_pos
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.weights
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.fixed_loss
#print axioms SixBirdsBH.Singularity.Retirement.Wide.enclosed_radial
#print axioms SixBirdsBH.Singularity.Retirement.Wide.enclosed_second
#print axioms SixBirdsBH.Singularity.Retirement.Wide.physical_bound
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.inverse_margin
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.padded
#print axioms SixBirdsBH.Singularity.Retirement.remove_weight
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.angular_strip
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.room_of_seed
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.room_cost
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.mild
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.reserves
#print axioms SixBirdsBH.Singularity.Retirement.on_tail
#print axioms SixBirdsBH.Singularity.Retirement.swap_tail
#print axioms SixBirdsBH.Singularity.Retirement.keep_cont
#print axioms SixBirdsBH.Singularity.Retirement.Jet.swap
#print axioms SixBirdsBH.Singularity.Retirement.CJet.swap
#print axioms SixBirdsBH.Singularity.Retirement.CJet.const
#print axioms SixBirdsBH.Singularity.Retirement.CJet.add
#print axioms SixBirdsBH.Singularity.Retirement.CJet.sub
#print axioms SixBirdsBH.Singularity.Retirement.CJet.mul
#print axioms SixBirdsBH.Singularity.Retirement.CJet.div
#print axioms SixBirdsBH.Singularity.Retirement.CJet.square
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.z_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.T_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.H_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.A_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.poly_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.D_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.V_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.HA_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.HD_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.X_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.x_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.y_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.J_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.W_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.m_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.E_second
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.mass_second
#print axioms SixBirdsBH.Singularity.Retirement.Wide.slopeAt
#print axioms SixBirdsBH.Singularity.Retirement.Wide.favorable
#print axioms SixBirdsBH.Singularity.Retirement.Wide.moving
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.slope_limit
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.density_rate
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.slope_rate
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.clean_slope
#print axioms SixBirdsBH.Singularity.Retirement.Frozen.slope_first
#print axioms SixBirdsBH.Singularity.Retirement.CJet.rule
#print axioms SixBirdsBH.Singularity.Retirement.Second.add
#print axioms SixBirdsBH.Singularity.Retirement.Second.sub
#print axioms SixBirdsBH.Singularity.Retirement.Second.mul
#print axioms SixBirdsBH.Singularity.Retirement.Second.square
#print axioms SixBirdsBH.Singularity.Retirement.Second.div
#print axioms SixBirdsBH.Singularity.Retirement.Second.rpow
#print axioms SixBirdsBH.Singularity.Retirement.Second.exp
