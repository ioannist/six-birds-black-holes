import SixBirdsBH.Replica.Gravitational.WallArcLaw
import SixBirdsBH.Replica.Gravitational.WallArcCompact
import SixBirdsBH.Replica.Gravitational.WallArcChord
import SixBirdsBH.Replica.Gravitational.WallArcVariation
import SixBirdsBH.Replica.Gravitational.WallArcSplit
import SixBirdsBH.Replica.Gravitational.WallArcCancellation
import SixBirdsBH.Replica.Gravitational.WallArcDifferentiation
import SixBirdsBH.Replica.Gravitational.WallArcSmooth
import SixBirdsBH.Replica.Gravitational.WallArcPolarize
import SixBirdsBH.Replica.Gravitational.WallArcInverse
import SixBirdsBH.Replica.Gravitational.WallArcChamber
import SixBirdsBH.Replica.Gravitational.WallArcJacobian
import SixBirdsBH.Replica.Gravitational.WallArcDiscriminant
import SixBirdsBH.Replica.Gravitational.WallArcScore
import SixBirdsBH.Replica.Gravitational.WallArcEnvelopes
import SixBirdsBH.Replica.Gravitational.WallArcWard
import SixBirdsBH.Replica.Gravitational.WallArcSelected
import SixBirdsBH.Replica.Gravitational.WallArcQuantiles
import SixBirdsBH.Replica.Gravitational.WallArcPartition
import SixBirdsBH.Replica.Gravitational.WallArcCoupling
import SixBirdsBH.Replica.Gravitational.WallArcDouble
import SixBirdsBH.Replica.Gravitational.WallArcLipschitz
import SixBirdsBH.Replica.Gravitational.WallArcQuadratic
import SixBirdsBH.Replica.Gravitational.WallArcBase
import SixBirdsBH.Replica.Gravitational.WallArcExpansion
import SixBirdsBH.Replica.Gravitational.WallArcWall
import SixBirdsBH.Replica.Gravitational.WallArcConfinement
import SixBirdsBH.Replica.Gravitational.WallArcDecay
import SixBirdsBH.Replica.Gravitational.WallArcVariance
import SixBirdsBH.Replica.Gravitational.WallArcExpected
import SixBirdsBH.Replica.Gravitational.WallArcCenter
import SixBirdsBH.Replica.Gravitational.WallArcProduct
import SixBirdsBH.Replica.Gravitational.WallArcDensity
import SixBirdsBH.Replica.Gravitational.WallArcResidual
import SixBirdsBH.Replica.Gravitational.WallArcVanish
import SixBirdsBH.Replica.Gravitational.WallArcLift
import SixBirdsBH.Replica.Gravitational.WallArcIdentity
import SixBirdsBH.Replica.Gravitational.WallArcJet
import SixBirdsBH.Replica.Gravitational.WallArcFee
import SixBirdsBH.Replica.Gravitational.WallArcFlat
import SixBirdsBH.Replica.Gravitational.WallArcRaw

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.split
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.L_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.R_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.H
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_band
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.on_q
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.density_expectation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc_expectation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.firstCost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_variance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.first_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_const
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bias_sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bias_balance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.L
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.R
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.L_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.R_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.product_rule
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.direction
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_id
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_decay_seq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flat_sample
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flat_bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.integral_derivative
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.differentiate
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.unnormalized
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.ward
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bad
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.measurable_bad
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_good
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.secondCost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_estimate
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_rank
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.meanFee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_estimate
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_decay_seq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fee_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wall
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.potential
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.law
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.order
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.band_inside
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radius_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wall_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.probability
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inside
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wall_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wall_cost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_apply
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shifted_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.change_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.box
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.box_compact
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.box_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.finite_box
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flat_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scalar_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.defect_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factorSum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factors_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.slopeSum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.potential_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.changeWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.measure_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.score
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.score_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_twice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_xi
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.expansion
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.balance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.centered_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factors
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.full_square
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.shifted
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.constant_mass
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.match_deriv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.match_A
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.edgeMean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.defect
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.solves
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.marginal
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.base
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.xi
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.marginal_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.marginal_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.xi_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.exchange
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square_expansion
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safe
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gap_band
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.safe_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lift_band
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lift_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lifted
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.domain
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.injection
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.jacobian
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.jacobian_det
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.derivative
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.interior_dense
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.in_wall
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.vanishes
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weightedDerivative
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square_chord
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.line_mem
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lip_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lip_of_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean_lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_weighted
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inverse
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residual
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residual_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.product_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.residual_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_sub
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.second
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.double_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.coeff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arcs
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.prob
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.coeff_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.coeff_one
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_contract
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_product
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.q_swap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.extend
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affine
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.edge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.first
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.edge_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_affine
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.delta
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.positive_cost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.local_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.transport
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.A_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_product
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.A_product
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.A_symmetric
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.width
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cell
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.widths
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cells
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.on_cell
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_balance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.zero_base
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scaled_score
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.left
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.right
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined.diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean_diff
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.line
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fundamental
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_diag
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chord_symm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rank
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rank_mem
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut_mem
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut_at
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut_zero
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut_last
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cut_classical
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.adjacent
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.A
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.A_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cancellation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.error_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.second_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bias
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.error
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bias_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.error_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.seg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.on_arc
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.on_seg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined.int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined.swap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined.bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.confined.cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.walk
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.difference
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.monotone
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.onto
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Field.inside
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc_eval
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc_ae
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.W
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.arc_stein
