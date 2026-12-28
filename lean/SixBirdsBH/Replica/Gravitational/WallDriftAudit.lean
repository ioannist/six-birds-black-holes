import SixBirdsBH.Replica.Gravitational.WallDriftEnvelope
import SixBirdsBH.Replica.Gravitational.WallDriftHead
import SixBirdsBH.Replica.Gravitational.WallDriftJoint
import SixBirdsBH.Replica.Gravitational.WallDriftOrder
import SixBirdsBH.Replica.Gravitational.WallDriftEllipse
import SixBirdsBH.Replica.Gravitational.WallDriftResolvent
import SixBirdsBH.Replica.Gravitational.WallDriftFactor
import SixBirdsBH.Replica.Gravitational.WallDriftFamily
import SixBirdsBH.Replica.Gravitational.WallDriftTrace
import SixBirdsBH.Replica.Gravitational.WallDriftTerms
import SixBirdsBH.Replica.Gravitational.WallDriftSeries
import SixBirdsBH.Replica.Gravitational.WallDriftOld
import SixBirdsBH.Replica.Gravitational.WallDriftCells
import SixBirdsBH.Replica.Gravitational.WallDriftReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.headLog
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.slowHead
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.headLog_grows
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.headLog_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.head_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sum_exp_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torusSpectrum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.coeff_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torus_return
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.diskScale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cellLength
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.binAverage
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torusCoeff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.disk_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bin_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bin_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyGrowth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyGrowth.restrictEq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyGrowth.mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyGrowth.add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.family
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyGrowth.fixed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bg_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_factor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_second
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldResolvent
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldWave
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldIntegrand
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldBG
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.old_weight_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.old_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wave_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weightedTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weightedSum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.thinWall
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipseArg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipsePoint
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipseRoot
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.thin_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipse_arg_re
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.root_ne
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.root_squared
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipse_deriv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ellipse_mode
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ordered_draw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift_lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.displaced_ordered
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torusDrift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torusSlope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift_deriv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift_joint
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.dominate
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.growth_const
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.growth_index
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.growth_exp
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.pair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safeGrowth.pow
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceFirst
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceSecond
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldLinear
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldSquare
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oldCoeff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.old_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ward_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_growth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.clip_ge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.level_ge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.linearKernel
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.squareKernel
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_unit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_angle
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_twice_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.linear_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.amplitude_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.linear_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square_price
