import SixBirdsBH.Replica.Gravitational.WallRankTail
import SixBirdsBH.Replica.Gravitational.WallRankCubic
import SixBirdsBH.Replica.Gravitational.WallRankSquare
import SixBirdsBH.Replica.Gravitational.WallRankAverage
import SixBirdsBH.Replica.Gravitational.WallRankDecay
import SixBirdsBH.Replica.Gravitational.WallRankTransport
import SixBirdsBH.Replica.Gravitational.WallRankFamily
import SixBirdsBH.Replica.Gravitational.WallRankRules
import SixBirdsBH.Replica.Gravitational.WallRankIntegral
import SixBirdsBH.Replica.Gravitational.WallRankLift
import SixBirdsBH.Replica.Gravitational.WallRankUniform
import SixBirdsBH.Replica.Gravitational.WallRankPrimitive
import SixBirdsBH.Replica.Gravitational.WallRankTwice
import SixBirdsBH.Replica.Gravitational.WallRankPrice
import SixBirdsBH.Replica.Gravitational.WallRankScale
import SixBirdsBH.Replica.Gravitational.WallRankReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.meanDistance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.meanDistance_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.meanDistance_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_rank
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mismatch_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_two
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scale_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scale_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scale_two
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scale_three
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shift_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bias_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shift_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.step_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.two_bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mismatch_bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mismatch
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.primitive_one
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twice_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mismatch_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.step_price_lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flat_rank
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rank_bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.uniform_bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.base
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.lifts
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.score
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.defects
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.familyMean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.averaged
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.chords
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.uniform
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.slope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.fiber
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.lower
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.fixed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.shifted
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.stronger
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.stronger_first
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_decay_seq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rankNumber
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radius
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rank_one
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radius_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ranked_tail
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rare
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.measurable_rare
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance2
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radius_sq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_good
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.distance_wall
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cube
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cube_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cube_pow
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.step_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.forward
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ranked
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.primitive
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.primitive_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.deriv_primitive
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.primitive_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.increment
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.step
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.step_diff
