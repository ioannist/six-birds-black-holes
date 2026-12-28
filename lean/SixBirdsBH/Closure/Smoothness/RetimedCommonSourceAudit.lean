import SixBirdsBH.Closure.Smoothness.RetimedBilateral
import SixBirdsBH.Closure.Smoothness.RetimedInsertions
import SixBirdsBH.Closure.Smoothness.RetimedReachedInsertion
import SixBirdsBH.Closure.Smoothness.RetimedTwoSlotLimit
import SixBirdsBH.Closure.Smoothness.RetimedCommonTensor
import SixBirdsBH.Closure.Smoothness.RetimedInteriorWitness
import SixBirdsBH.Closure.Smoothness.RetimedExteriorWitness
import SixBirdsBH.Closure.Smoothness.RetimedWardSource
import SixBirdsBH.Closure.Smoothness.RetimedOldMate
import SixBirdsBH.Closure.Smoothness.RetimedDatedCosts
import SixBirdsBH.Closure.Smoothness.RetimedPhysicalHistory

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.primitive_cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.finite_cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.fromPhysical
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.term
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.bill
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.known
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.identify
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.common
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.all_components
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.primitive
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.combine
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.switch_return
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.primitive_return
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.combine_limit
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.price
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.chart
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.masks
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.same
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Probe.observable
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Probe.contraction
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Probe.computed
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Material.cost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mask.physical
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mask.regulated
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mask.identify
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.PairProbe.response
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.PairProbe.kernel
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.PairProbe.operator
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.PairProbe.point
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.PairProbe.ordered
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.pickups
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mounted.count
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.addCost
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.fee
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.bare
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.fees
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.length
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Exposure.account
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Bench
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Bench.expose
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Bench.size
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Bench.item
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Bench.book
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.exteriorSlots
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.outside
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.first
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.second
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.sample
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.on_row
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.visible
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Mate.test
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.ward
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.trace_detect
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.Observed
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.compactSlots
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.Inside
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.inside
#print axioms SixBirdsBH.Closure.Smoothness.NarrowStation.Source.Live.HistoryAt.released
