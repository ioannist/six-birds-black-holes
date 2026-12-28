import SixBirdsBH.Replica.Gravitational.WallWindEnvelope
import SixBirdsBH.Replica.Gravitational.WallWindMode
import SixBirdsBH.Replica.Gravitational.WallWindMotion
import SixBirdsBH.Replica.Gravitational.WallWindMean
import SixBirdsBH.Replica.Gravitational.WallWindCompare
import SixBirdsBH.Replica.Gravitational.WallWindCap
import SixBirdsBH.Replica.Gravitational.WallWindObservation
import SixBirdsBH.Replica.Gravitational.WallWindFreeze
import SixBirdsBH.Replica.Gravitational.WallWindSigned
import SixBirdsBH.Replica.Gravitational.WallWindDecay
import SixBirdsBH.Replica.Gravitational.WallWindTransfer
import SixBirdsBH.Replica.Gravitational.WallWindCoordinates
import SixBirdsBH.Replica.Gravitational.WallWindGrids
import SixBirdsBH.Replica.Gravitational.WallWindJoin
import SixBirdsBH.Replica.Gravitational.WallWindReturn
import SixBirdsBH.Replica.Gravitational.WallWindSummable

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.series
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.mean
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageBudget
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wind_envelope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.torus_winding
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affineLimits
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affine_limits
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.GridLimit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.GridLimit.attach
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.GridLimit.same
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.plain_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affineFirst
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affineSecond
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wind_flip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affine_first
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.affine_second
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.attached_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windLaw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_decay
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.frozen_signed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.paired_signed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.frozen_equality
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighed
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighed_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighed_int
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.capMove
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.bounded_ratio
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.ratio_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weighted_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.price_diff_mul
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.product
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sample_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.row
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.row_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.bounded
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.shared_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.flipWind
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.flip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.single_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.double_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.spatial
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windPrice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.threshold_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wind_scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.term_cost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.converges
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl.size
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.SignedGrid
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.transfer_wind
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.plain_grid
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Kink.pair_lip
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.swap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WindControl
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wind
