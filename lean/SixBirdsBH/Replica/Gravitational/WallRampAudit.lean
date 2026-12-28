import SixBirdsBH.Replica.Gravitational.WallRampGrid
import SixBirdsBH.Replica.Gravitational.WallRampDensity
import SixBirdsBH.Replica.Gravitational.WallRampSpread
import SixBirdsBH.Replica.Gravitational.WallRampNear
import SixBirdsBH.Replica.Gravitational.WallRampTransport
import SixBirdsBH.Replica.Gravitational.WallRampTurn
import SixBirdsBH.Replica.Gravitational.WallRampBath
import SixBirdsBH.Replica.Gravitational.WallRampBills
import SixBirdsBH.Replica.Gravitational.WallRampProduct
import SixBirdsBH.Replica.Gravitational.WallRampRow
import SixBirdsBH.Replica.Gravitational.WallRampTrace
import SixBirdsBH.Replica.Gravitational.WallRampAdjoint
import SixBirdsBH.Replica.Gravitational.WallRampShared
import SixBirdsBH.Replica.Gravitational.WallRampError
import SixBirdsBH.Replica.Gravitational.WallRampCoarse
import SixBirdsBH.Replica.Gravitational.WallRampRatio
import SixBirdsBH.Replica.Gravitational.WallRampCap
import SixBirdsBH.Replica.Gravitational.WallRampPointwise
import SixBirdsBH.Replica.Gravitational.WallRampJoint
import SixBirdsBH.Replica.Gravitational.WallRampMeasurable
import SixBirdsBH.Replica.Gravitational.WallRampAveraged
import SixBirdsBH.Replica.Gravitational.WallRampLimit
import SixBirdsBH.Replica.Gravitational.WallRampPrimitive
import SixBirdsBH.Replica.Gravitational.WallRampLeibniz
import SixBirdsBH.Replica.Gravitational.WallRampEndpoint
import SixBirdsBH.Replica.Gravitational.WallRampSections
import SixBirdsBH.Replica.Gravitational.WallRampDiagonal
import SixBirdsBH.Replica.Gravitational.WallRampProjected
import SixBirdsBH.Replica.Gravitational.WallRampSmooth
import SixBirdsBH.Replica.Gravitational.WallRampMixed
import SixBirdsBH.Replica.Gravitational.WallRampBound
import SixBirdsBH.Replica.Gravitational.WallRampProjection
import SixBirdsBH.Replica.Gravitational.WallRampReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.zig_mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avgRate
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.variation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cap_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rawGoal
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Projected.raw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.both_raw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Projected
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.reverse
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.rising
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.falling
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.project
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Projected.regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shared_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.observed_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateDerivative_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.up
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.down
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.smooth_row
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radius_fee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_min
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tollFactor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.toll_fee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pointwise_fee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.uniform_on
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.lip_on
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.mixed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pointwise
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_rect
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.product_lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lip_enlarge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.along_x
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dx_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.section_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.family
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Smooth.flip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.population
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.observed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateDerivative
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_cap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lower_cap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.prime_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.slope_change
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.line_weight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_family
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fall_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.divide_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ratePrice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ratio_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.upward
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.downward
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weightedLine
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.upward_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise_integral
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.population
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.observed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.difference
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.coarse
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_first
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.cross
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.both
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.rest
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise_size
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise_first
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise_last
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.positive_part
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.negative_part
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flipK
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dx
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flip_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.x_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.x_slope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Family.x_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.full_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.half_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twice_deriv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.whole_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tail_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shared
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.center
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.target
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.prime
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.crossTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.leftover
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_add
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.four_terms
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.moving_edge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fixed_edge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tail_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.jointWalk
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.integral_walk
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tail
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.walk_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tail_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.traceRow
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pert
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.trace
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.perturb
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.joint_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Row
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Row.mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.toll
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_toll
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.ordered
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rise
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fall
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.turn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.turn_mono
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.turn_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.turn_range
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fall_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.zig
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.turn_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ramp_transport
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shift_q
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oscillation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.spread_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shifted_interval
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ceiling
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bounded_density
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_interval
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gapSum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.telescope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.grid
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.grid_error
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.insideRow
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.adjointRow
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.adjoint_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_swap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_swap_weight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pert_swap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.close
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.osc_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.close_cost
