import SixBirdsBH.Closure.Smoothness.RetimedRankCharges
import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCharges
import SixBirdsBH.Closure.Smoothness.RetimedActualPrices
import SixBirdsBH.Closure.Smoothness.RetimedLatePowers
import SixBirdsBH.Closure.Smoothness.RetimedActualExterior
import SixBirdsBH.Closure.Smoothness.RetimedSourcePieces
import SixBirdsBH.Closure.Smoothness.RetimedCoframeCost
import SixBirdsBH.Closure.Smoothness.RetimedCompactTotal
import SixBirdsBH.Closure.Smoothness.RetimedExteriorTotal
import SixBirdsBH.Closure.Smoothness.RetimedFourRegions
import SixBirdsBH.Closure.Smoothness.RetimedPhysicalDilation
import SixBirdsBH.Closure.Smoothness.RetimedJointExponents
import SixBirdsBH.Closure.Smoothness.RetimedInstalledReserves

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Constants.use
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Constants.entry
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.four_regions
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.physical_width
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.private_clock
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.sound_cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.raw_from_reversed
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Piece.power
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Piece.decay
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Piece.rates
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Piece.normalize
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.bill
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.raw
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.convert
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.compact_power
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.rank_endpoint
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.ExteriorPoint
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.exterior_point
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.Window
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.joint
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.overlap_test
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.CompactPoint
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.compact_point
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.installed
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.compactRead
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.compact_total
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.sign_test
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.raw_total
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.unscale
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.rescale_floor
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.compact_raw
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.measured
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.terms
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.total
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.raw
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Pieces.reversed
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.outerList
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.innerList
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.schedule
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.late_schedule
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.choose
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.top
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.room
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.late_cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.ages
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Late.critical
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.coframe
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.amplify
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.amplify_pos
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.boost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.scaled
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.coframe_entry
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.exterior
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.background
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.background_far
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.nonneg
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.sum
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Scale.Envelope.compact
