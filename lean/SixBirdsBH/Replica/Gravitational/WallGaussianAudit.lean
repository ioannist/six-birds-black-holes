import SixBirdsBH.Replica.Gravitational.WallGaussianMarginal
import SixBirdsBH.Replica.Gravitational.WallGaussianIntensity
import SixBirdsBH.Replica.Gravitational.WallGaussianPointwise
import SixBirdsBH.Replica.Gravitational.WallGaussianMoments
import SixBirdsBH.Replica.Gravitational.WallGaussianAverage
import SixBirdsBH.Replica.Gravitational.WallGaussianCross
import SixBirdsBH.Replica.Gravitational.WallGaussianMean
import SixBirdsBH.Replica.Gravitational.WallGaussianConnected
import SixBirdsBH.Replica.Gravitational.WallGaussianEdge
import SixBirdsBH.Replica.Gravitational.WallGaussianWindow
import SixBirdsBH.Replica.Gravitational.WallGaussianSixSums
import SixBirdsBH.Replica.Gravitational.WallGaussianProduct
import SixBirdsBH.Replica.Gravitational.WallGaussianCollapse
import SixBirdsBH.Replica.Gravitational.WallGaussianTwo
import SixBirdsBH.Replica.Gravitational.WallGaussianFirst
import SixBirdsBH.Replica.Gravitational.WallGaussianOne
import SixBirdsBH.Replica.Gravitational.WallGaussianCount
import SixBirdsBH.Replica.Gravitational.WallGaussianScale
import SixBirdsBH.Replica.Gravitational.WallGaussianDecay
import SixBirdsBH.Replica.Gravitational.WallGaussianReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.connected_shift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.uncorrelated_shift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.conditional_fields
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fields_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.scaled_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_radius
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.square_radius
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.log_cell_count
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radiusPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radiusPair_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.count_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oneGrid
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oneAffine
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_integral
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.field_once
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oneCost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.residual
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.deviation
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.joint
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twiceBill
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.field_twice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.squareField_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.sq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.winding
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.renormalization
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.linear_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.collapse_twice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.power
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.even
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.square
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.fourth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pairCost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cost_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.six_sums
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_window
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.response_pair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_gamma
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_linear
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.factor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.pair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.affine
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.pair_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.error
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.close
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge.bounded
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.multiplyPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.observedPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averagedPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.linearPair
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.zero_middle
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cross_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.middle_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.linear_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.centering
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.ticket_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.compare_field
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.field_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.single_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal.double_mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mean_shift
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.summed_middle_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairMarginal
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.squareField
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.renorm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ticket
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.linearField
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Edge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Panel
