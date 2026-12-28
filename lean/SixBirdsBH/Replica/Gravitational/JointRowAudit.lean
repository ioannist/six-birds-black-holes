import SixBirdsBH.Replica.Gravitational.JointRowDirection
import SixBirdsBH.Replica.Gravitational.JointRowMoments
import SixBirdsBH.Replica.Gravitational.JointRowStabilizer
import SixBirdsBH.Replica.Gravitational.JointRowProduct
import SixBirdsBH.Replica.Gravitational.JointRowAverage
import SixBirdsBH.Replica.Gravitational.JointRowOrbit
import SixBirdsBH.Replica.Gravitational.JointRowContraction
import SixBirdsBH.Replica.Gravitational.JointRowWhole
import SixBirdsBH.Replica.Gravitational.JointRowCovariance
import SixBirdsBH.Replica.Gravitational.JointRowLoss
import SixBirdsBH.Replica.Gravitational.JointRowCost
import SixBirdsBH.Replica.Gravitational.JointRowEnergy
import SixBirdsBH.Replica.Gravitational.JointRowBounds
import SixBirdsBH.Replica.Gravitational.JointRowCalibration
import SixBirdsBH.Replica.Gravitational.JointRowShares
import SixBirdsBH.Replica.Gravitational.JointRowIntensity
import SixBirdsBH.Replica.Gravitational.JointRowDeletion
import SixBirdsBH.Replica.Gravitational.JointRowAggregate
import SixBirdsBH.Replica.Gravitational.JointRowSurplus
import SixBirdsBH.Replica.Gravitational.JointRowDeviation
import SixBirdsBH.Replica.Gravitational.JointRowSubset
import SixBirdsBH.Replica.Gravitational.JointRowTag
import SixBirdsBH.Replica.Gravitational.JointRowEqual
import SixBirdsBH.Replica.Gravitational.JointRowConnected
import SixBirdsBH.Replica.Gravitational.JointRowCorrection
import SixBirdsBH.Replica.Gravitational.JointRowPrice
import SixBirdsBH.Replica.Gravitational.JointRowTaggedEstimate
import SixBirdsBH.Replica.Gravitational.JointRowBath
import SixBirdsBH.Replica.Gravitational.JointRowWeights
import SixBirdsBH.Replica.Gravitational.JointRowRelabel
import SixBirdsBH.Replica.Gravitational.JointRowTransport
import SixBirdsBH.Replica.Gravitational.JointRowFullBudget
import SixBirdsBH.Replica.Gravitational.JointRowCells
import SixBirdsBH.Replica.Gravitational.JointRowLabelled
import SixBirdsBH.Replica.Gravitational.JointRowSum
import SixBirdsBH.Replica.Gravitational.JointRowPrincipal
import SixBirdsBH.Replica.Gravitational.JointRowDownward
import SixBirdsBH.Replica.Gravitational.JointRowScale
import SixBirdsBH.Replica.Gravitational.JointRowTriple
import SixBirdsBH.Replica.Gravitational.JointRowRates
import SixBirdsBH.Replica.Gravitational.JointRowConditional
import SixBirdsBH.Replica.Gravitational.JointRowHead
import SixBirdsBH.Replica.Gravitational.JointRowMesh
import SixBirdsBH.Replica.Gravitational.JointRowCeilings
import SixBirdsBH.Replica.Gravitational.JointRowDecay
import SixBirdsBH.Replica.Gravitational.JointRowAsymptotic

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.Joint.expected_diagonal
#print axioms SixBirdsBH.Replica.Gravitational.Joint.own_loss
#print axioms SixBirdsBH.Replica.Gravitational.Joint.tagged
#print axioms SixBirdsBH.Replica.Gravitational.Joint.weight_bound
#print axioms SixBirdsBH.Replica.Gravitational.Joint.amplitude
#print axioms SixBirdsBH.Replica.Gravitational.Joint.intensity
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.reverse
#print axioms SixBirdsBH.Replica.Gravitational.Joint.move_entry
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.off_mean
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.off_pair
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Schedule.asymptotic
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Slot
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Others
#print axioms SixBirdsBH.Replica.Gravitational.Joint.identify
#print axioms SixBirdsBH.Replica.Gravitational.Joint.chosen
#print axioms SixBirdsBH.Replica.Gravitational.Joint.slot_single
#print axioms SixBirdsBH.Replica.Gravitational.Joint.slot_empty
#print axioms SixBirdsBH.Replica.Gravitational.Joint.slot_size
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.split
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Schedule.upper
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Schedule.product
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Schedule.vanishes
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Schedule.final_price
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.subset
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.near
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.everywhere
#print axioms SixBirdsBH.Replica.Gravitational.Joint.power_change
#print axioms SixBirdsBH.Replica.Gravitational.Joint.budget_change
#print axioms SixBirdsBH.Replica.Gravitational.Joint.rows
#print axioms SixBirdsBH.Replica.Gravitational.Joint.budget_rows
#print axioms SixBirdsBH.Replica.Gravitational.Joint.head_one
#print axioms SixBirdsBH.Replica.Gravitational.Joint.head_half
#print axioms SixBirdsBH.Replica.Gravitational.Joint.real_comparison
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.comparison
#print axioms SixBirdsBH.Replica.Gravitational.Joint.transport
#print axioms SixBirdsBH.Replica.Gravitational.Joint.transport_preserves
#print axioms SixBirdsBH.Replica.Gravitational.Joint.move_joint
#print axioms SixBirdsBH.Replica.Gravitational.Joint.rename
#print axioms SixBirdsBH.Replica.Gravitational.Joint.trace_move
#print axioms SixBirdsBH.Replica.Gravitational.Joint.gram_move
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cross_move
#print axioms SixBirdsBH.Replica.Gravitational.Joint.size_move
#print axioms SixBirdsBH.Replica.Gravitational.Joint.price_power
#print axioms SixBirdsBH.Replica.Gravitational.Joint.diameter
#print axioms SixBirdsBH.Replica.Gravitational.Joint.mesh_price
#print axioms SixBirdsBH.Replica.Gravitational.Joint.mass_cast
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_mean
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_pair
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.surplus_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.surplus_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.price_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.price_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.labelU
#print axioms SixBirdsBH.Replica.Gravitational.Joint.label_left
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cont_label
#print axioms SixBirdsBH.Replica.Gravitational.Joint.label_preserves
#print axioms SixBirdsBH.Replica.Gravitational.Joint.head
#print axioms SixBirdsBH.Replica.Gravitational.Joint.log_lower
#print axioms SixBirdsBH.Replica.Gravitational.Joint.grows
#print axioms SixBirdsBH.Replica.Gravitational.Joint.log_head
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.difference
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.deletion
#print axioms SixBirdsBH.Replica.Gravitational.Joint.physical
#print axioms SixBirdsBH.Replica.Gravitational.Joint.physical_small
#print axioms SixBirdsBH.Replica.Gravitational.Joint.ordered_total
#print axioms SixBirdsBH.Replica.Gravitational.Joint.missing_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.pair_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.coefficient
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.normalized
#print axioms SixBirdsBH.Replica.Gravitational.Joint.twice
#print axioms SixBirdsBH.Replica.Gravitational.Joint.uncorrelated
#print axioms SixBirdsBH.Replica.Gravitational.Joint.intensity_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.integrate
#print axioms SixBirdsBH.Replica.Gravitational.Joint.integrate_twice
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.total_mean
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.single_mean
#print axioms SixBirdsBH.Replica.Gravitational.Joint.none
#print axioms SixBirdsBH.Replica.Gravitational.Joint.response_le
#print axioms SixBirdsBH.Replica.Gravitational.Joint.small_response
#print axioms SixBirdsBH.Replica.Gravitational.Joint.double_response
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.bill
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.full_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.rest_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.rest_le
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.mass_low
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.mass_high
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.diagonal
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.off
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.loss_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.spin_row
#print axioms SixBirdsBH.Replica.Gravitational.Joint.spin_entry
#print axioms SixBirdsBH.Replica.Gravitational.Joint.entry_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.total_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.beam_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.weightMean
#print axioms SixBirdsBH.Replica.Gravitational.Joint.gamma
#print axioms SixBirdsBH.Replica.Gravitational.Joint.triple
#print axioms SixBirdsBH.Replica.Gravitational.Joint.gamma_eq
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.nbound
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.extra_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.sum_scaleCost
#print axioms SixBirdsBH.Replica.Gravitational.Joint.scaleCost
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.coefficient_scaleCost
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.at_middle
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.outside
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.counts
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.interior
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.npos
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.full_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.rest_sum
#print axioms SixBirdsBH.Replica.Gravitational.Joint.filterWeight
#print axioms SixBirdsBH.Replica.Gravitational.Joint.off_slot
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Window.localize
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.pay_weights
#print axioms SixBirdsBH.Replica.Gravitational.Joint.defect_symm
#print axioms SixBirdsBH.Replica.Gravitational.Joint.extra_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.err_le
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_power
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_bound
#print axioms SixBirdsBH.Replica.Gravitational.Joint.total_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.loss_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cumulant
#print axioms SixBirdsBH.Replica.Gravitational.Joint.principal
#print axioms SixBirdsBH.Replica.Gravitational.Joint.principal_move
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.pay
#print axioms SixBirdsBH.Replica.Gravitational.Joint.connected
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Calibrated.exact
#print axioms SixBirdsBH.Replica.Gravitational.Joint.difference_div
#print axioms SixBirdsBH.Replica.Gravitational.Joint.separated_bound
#print axioms SixBirdsBH.Replica.Gravitational.Joint.repeated_bound
#print axioms SixBirdsBH.Replica.Gravitational.Joint.split
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.loss_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.mass_diag
#print axioms SixBirdsBH.Replica.Gravitational.Joint.gram_id
#print axioms SixBirdsBH.Replica.Gravitational.Joint.whole_cast
#print axioms SixBirdsBH.Replica.Gravitational.Joint.mass_columns
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cross_cost
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cross_nn
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cross_budget
#print axioms SixBirdsBH.Replica.Gravitational.Joint.trim
#print axioms SixBirdsBH.Replica.Gravitational.Joint.trim_pair
#print axioms SixBirdsBH.Replica.Gravitational.Joint.cut
#print axioms SixBirdsBH.Replica.Gravitational.Joint.correction
#print axioms SixBirdsBH.Replica.Gravitational.Joint.Core.trim_correction
#print axioms SixBirdsBH.Replica.Gravitational.Joint.row
#print axioms SixBirdsBH.Replica.Gravitational.Joint.direction
#print axioms SixBirdsBH.Replica.Gravitational.Joint.spin_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.act_cont
#print axioms SixBirdsBH.Replica.Gravitational.Joint.average
#print axioms SixBirdsBH.Replica.Gravitational.Joint.projected
#print axioms SixBirdsBH.Replica.Gravitational.Joint.disjoint
#print axioms SixBirdsBH.Replica.Gravitational.Joint.shift
#print axioms SixBirdsBH.Replica.Gravitational.Joint.spin
#print axioms SixBirdsBH.Replica.Gravitational.Joint.spin_id
#print axioms SixBirdsBH.Replica.Gravitational.Joint.fixes
#print axioms SixBirdsBH.Replica.Gravitational.Joint.rotates
#print axioms SixBirdsBH.Replica.Gravitational.Joint.one
#print axioms SixBirdsBH.Replica.Gravitational.Joint.two
#print axioms SixBirdsBH.Replica.Gravitational.Joint.power_estimate
#print axioms SixBirdsBH.Replica.Gravitational.Joint.budget_stack
#print axioms SixBirdsBH.Replica.Gravitational.Joint.energy
#print axioms SixBirdsBH.Replica.Gravitational.Joint.single
#print axioms SixBirdsBH.Replica.Gravitational.Joint.repeated
#print axioms SixBirdsBH.Replica.Gravitational.Joint.separate
