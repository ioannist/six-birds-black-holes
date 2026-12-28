import SixBirdsBH.Replica.Gravitational.CenteredEditDual
import SixBirdsBH.Replica.Gravitational.CenteredEditPair
import SixBirdsBH.Replica.Gravitational.CenteredEditProduct
import SixBirdsBH.Replica.Gravitational.CenteredEditInverse
import SixBirdsBH.Replica.Gravitational.CenteredEditNormalize
import SixBirdsBH.Replica.Gravitational.CenteredEditRank
import SixBirdsBH.Replica.Gravitational.CenteredEditHeat
import SixBirdsBH.Replica.Gravitational.CenteredEditCompression
import SixBirdsBH.Replica.Gravitational.CenteredEditInputs
import SixBirdsBH.Replica.Gravitational.CenteredEditClass
import SixBirdsBH.Replica.Gravitational.CenteredEditPrimary
import SixBirdsBH.Replica.Gravitational.CenteredEditMultipliers
import SixBirdsBH.Replica.Gravitational.CenteredEditCap
import SixBirdsBH.Replica.Gravitational.CenteredEditQuotient
import SixBirdsBH.Replica.Gravitational.CenteredEditMoment
import SixBirdsBH.Replica.Gravitational.CenteredEditBias
import SixBirdsBH.Replica.Gravitational.CenteredEditCenter
import SixBirdsBH.Replica.Gravitational.CenteredEditLink
import SixBirdsBH.Replica.Gravitational.CenteredEditGram
import SixBirdsBH.Replica.Gravitational.CenteredEditFingerprint
import SixBirdsBH.Replica.Gravitational.CenteredEditMarginal
import SixBirdsBH.Replica.Gravitational.CenteredEditLeading
import SixBirdsBH.Replica.Gravitational.CenteredEditWords
import SixBirdsBH.Replica.Gravitational.CenteredEditArcs
import SixBirdsBH.Replica.Gravitational.CenteredEditClosed
import SixBirdsBH.Replica.Gravitational.CenteredEditSeries
import SixBirdsBH.Replica.Gravitational.CenteredEditSummable
import SixBirdsBH.Replica.Gravitational.CenteredEditExpansion
import SixBirdsBH.Replica.Gravitational.CenteredEditSign
import SixBirdsBH.Replica.Gravitational.CenteredEditUniform
import SixBirdsBH.Replica.Gravitational.CenteredEditCompact
import SixBirdsBH.Replica.Gravitational.CenteredEditSchedules
import SixBirdsBH.Replica.Gravitational.CenteredEditSpeed
import SixBirdsBH.Replica.Gravitational.CenteredEditIntervals
import SixBirdsBH.Replica.Gravitational.CenteredEditReadouts
import SixBirdsBH.Replica.Gravitational.CenteredEditReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.multiplier
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.heat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.e_change
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.diagonal_meas
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.diagonal_paid
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.heat_paid
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.scalar_paid
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.energy_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.arcs
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.arcs_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.caps
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.caps_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.two
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.two_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.two_eval
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.family
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.same_limits
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.same_uniform
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.own_means
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.leading_and_bias
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Readout
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.render
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.realize
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.at_time
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.unit
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.scale
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.selected
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.unit_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.scale
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.selected_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.polynomial
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.polynomial_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.polynomial_eq
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.moving
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.path_joint
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.compact_preservation
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.compact_centered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.projection_le
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.corner
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.dark_diag
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window.dark
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.leading
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.total
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.leading_zero
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Fingerprint
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Fingerprint.transport
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.fingerprint_iff
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.signs
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.with_signs
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.bilinear
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.along
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.fixed
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.heat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.add
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.mul
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.cap
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.scalar
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.AllTimes.two
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.CompactData
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.CompactData.test
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.CompactData.bound
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.CompactData.transport
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.compact_iff
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eps_width
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.split
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.primary
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.budget
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.budget_price
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.B_near
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.primary_meas
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.primary_paid
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link.pair_bounded
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.cov
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.gram_self
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.bounded_diag
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link.pair
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.path
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.uniformly
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.original
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.base_value
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.pullback
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.base_mean
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.base_cov
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.base_bilinear
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link.reverse
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.conjugate
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.star_lp
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link.conjugate
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.residual
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.correction
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.link_eq
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Link.lp
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.link
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.joint
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.old
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.old_eq
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.old_cov
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.sign_link
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.preserve
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.center
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.separate
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.exact
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.variance_bound
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.centered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.fixed
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.rest_int
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.zero
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.zero_mean
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eval
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.ref
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.darkRef
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.plus
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.times
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.average
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eps_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.sides
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.plus
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.times
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.measurable_trace
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.average
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.plus
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.times
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.average
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.value
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.bias
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.rest
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.measure
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.sample
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.moment
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.lp
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.rest_lp
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.trace_change
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.reference
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.dim
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.weaken
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.low
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.trace
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.add
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.neg
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.right
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.left
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.partition
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.oven
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.reciprocal
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.floor_cap
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.cap_eq
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.unit_cap
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.expansion_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.projective
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flow
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flowCost
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flow_window
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window.linear
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window.constant
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.diagOf
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window.diag
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Window.diff
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Paid.speed_trace
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.speed
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.inv_meas
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.inv_covered
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.hh
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Covered.hh
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.quotient
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.measurable_expansion
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.expansion
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.expansion_meas
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.near_series
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.finite_sum
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.stable_series
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.blank
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.constant
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.constant
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.same
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.rank
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.projection
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.compress
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.limit
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.limit
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.limit
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.limit
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.stable_zero
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flat_sub
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flat_norm
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flat_le
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Bill.flat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.flat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.flat
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.UnitAt
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.flip
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.capPrice
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.inverse
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.neg
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.inverseCost
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.inverse
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.nn
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.weaken
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.weaken
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.add
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.add
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Near.mul
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.right
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Local.left
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.weaken
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.add
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.mul
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.Stable.more
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.width
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.side
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eps_zero
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eps_nn
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.eps_le
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.small
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.width_nn
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.band_pos
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.ref_in
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.dark_ref_in
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.base_in
#print axioms SixBirdsBH.Replica.Gravitational.CenteredEdit.current_in
