import SixBirdsBH.Closure.Smoothness.JTOnePass
import SixBirdsBH.Closure.Smoothness.JTEvenCell
import SixBirdsBH.Closure.Smoothness.JTWarmCut
import SixBirdsBH.Closure.Smoothness.JTStripDecoder
import SixBirdsBH.Closure.Smoothness.JTTracking
import SixBirdsBH.Closure.Smoothness.JTGaugeChart
import SixBirdsBH.Closure.Smoothness.JTFullHistory
import SixBirdsBH.Closure.Smoothness.JTProtocol
import SixBirdsBH.Closure.Smoothness.JTCoherentLoad
import SixBirdsBH.Closure.Smoothness.JTLoaderDrive
import SixBirdsBH.Closure.Smoothness.JTSchedule
import SixBirdsBH.Closure.Smoothness.JTArrival
import SixBirdsBH.Closure.Smoothness.JTPrices
import SixBirdsBH.Closure.Smoothness.JTLateSlots
import SixBirdsBH.Closure.Smoothness.JTRetirement
import SixBirdsBH.Closure.Smoothness.JTFixedMember
import SixBirdsBH.Closure.Smoothness.JTInstrument
import SixBirdsBH.Closure.Smoothness.JTJointSource

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.place
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.sign
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.modulus
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.columns
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.unit
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.total
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.encode
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.compose
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.reverse
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.identity
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.sums
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.conserving
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.feed
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.marginals
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.input
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.entry
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.arbitrary
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.defect
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.correction
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.compression
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.closed
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.moves
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.two_ranges
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Tracking.size
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.start
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.read_start
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.lab
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.target
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.restore
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.whole
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.one_choice
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.simultaneous
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Retirement.Safe
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Retirement.stiffness
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Retirement.shutdown
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Retirement.member
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.release
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.advance
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.first
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.proper
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.live
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.inside
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.calendar
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.driven
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.norm_one
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.column
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.ladder
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.initial
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.loader
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.finite_width
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.pump
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.branches
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.bin
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.amp
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.swap
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.edge
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.weight
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.left
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.right
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.solves
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.phase
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.started
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.restoration
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.endpoints
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Loader.supported
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.onSource
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.onBank
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.six
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.one_cell
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.thermal
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.install
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.forget
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.through
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.record
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Gauge.every
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.cp_blocks
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.liftDecoder
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.respects_star
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.acquired
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.budget
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.common
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.cubic
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.pi_bounds
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.slope
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.ray
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.tau
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.slant
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.passage
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.hit
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Calendar.all_rays
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.warm
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Passage
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.originalState
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.at_every_cut
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.tone
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.signal
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.margin
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.settings
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.basis
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Z
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.parity
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.frame
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.physical
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.even
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.bitRead
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.unital
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.localBit
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.localized
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.noise_table
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.shear
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.decode
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.one_pass
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.formation
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.cells
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.on_pair
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.four_rails
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.strength
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.price
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.squeeze
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.tuned
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.noise
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.Row
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.Row.cost
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.eventually_small
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.prefixOf
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.now
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.cost
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.choose_once
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.Fits
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.fixed
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.total
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.Trial
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.FinitePlan.trial
