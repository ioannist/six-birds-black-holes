import SixBirdsBH.Replica.Gravitational.ThermalMarkGrades
import SixBirdsBH.Replica.Gravitational.ThermalMarkBands
import SixBirdsBH.Replica.Gravitational.ThermalMarkLadder
import SixBirdsBH.Replica.Gravitational.ThermalMarkAverage
import SixBirdsBH.Replica.Gravitational.ThermalMarkPolynomial
import SixBirdsBH.Replica.Gravitational.ThermalMarkSpectrum
import SixBirdsBH.Replica.Gravitational.ThermalMarkPath
import SixBirdsBH.Replica.Gravitational.ThermalMarkWords
import SixBirdsBH.Replica.Gravitational.ThermalMarkPolar
import SixBirdsBH.Replica.Gravitational.ThermalMarkResolvent
import SixBirdsBH.Replica.Gravitational.ThermalMarkAdjoint
import SixBirdsBH.Replica.Gravitational.ThermalMarkCell
import SixBirdsBH.Replica.Gravitational.ThermalMarkTaper
import SixBirdsBH.Replica.Gravitational.ThermalMarkBody
import SixBirdsBH.Replica.Gravitational.ThermalMarkField
import SixBirdsBH.Replica.Gravitational.ThermalMarkClock
import SixBirdsBH.Replica.Gravitational.ThermalMarkMatch
import SixBirdsBH.Replica.Gravitational.ThermalMarkReadout
import SixBirdsBH.Replica.Gravitational.ThermalMarkSeries
import SixBirdsBH.Replica.Gravitational.ThermalMarkWeights
import SixBirdsBH.Replica.Gravitational.ThermalMarkChannel
import SixBirdsBH.Replica.Gravitational.ThermalMarkGamma
import SixBirdsBH.Replica.Gravitational.ThermalMarkContour
import SixBirdsBH.Replica.Gravitational.ThermalMarkRacah
import SixBirdsBH.Replica.Gravitational.ThermalMarkVertex
import SixBirdsBH.Replica.Gravitational.ThermalMarkCancellation
import SixBirdsBH.Replica.Gravitational.ThermalMarkHeat
import SixBirdsBH.Replica.Gravitational.ThermalMarkAppend
import SixBirdsBH.Replica.Gravitational.ThermalMarkVolume
import SixBirdsBH.Replica.Gravitational.ThermalMarkGrid
import SixBirdsBH.Replica.Gravitational.ThermalMarkMicro
import SixBirdsBH.Replica.Gravitational.ThermalMarkCentral
import SixBirdsBH.Replica.Gravitational.ThermalMarkLower
import SixBirdsBH.Replica.Gravitational.ThermalMarkGibbs
import SixBirdsBH.Replica.Gravitational.ThermalMarkMass
import SixBirdsBH.Replica.Gravitational.ThermalMarkShape
import SixBirdsBH.Replica.Gravitational.ThermalMarkLimits
import SixBirdsBH.Replica.Gravitational.ThermalMarkUniform
import SixBirdsBH.Replica.Gravitational.ThermalMarkFibres
import SixBirdsBH.Replica.Gravitational.ThermalMarkPrices
import SixBirdsBH.Replica.Gravitational.ThermalMarkOrdered
import SixBirdsBH.Replica.Gravitational.ThermalMarkLocal
import SixBirdsBH.Replica.Gravitational.ThermalMarkNative

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Flat
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Quiet
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.init
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.empty
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.add
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.scale
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.pass
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.kernel
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.kernel_unit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.kernel_paid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.off
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.initial_paid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.cost
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.cost_paid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.all_fields
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vol_upper
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rho_big
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.width
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.top_close
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.all_grades
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.weak
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.native
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vol
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vol_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.endpoint_exists
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.point
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.slot
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.point_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.point_value
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.point_order
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.bracket_slot
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.pair_contains
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Ordered.birth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.ready
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Readout.whole
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.radiation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.derivative
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_inc
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_bounds
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.V_next
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Ordered.length
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Ordered.bilinear
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Ordered.shift
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Meter.grade_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body.test_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Match.eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Match.vacuum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Match.price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Match.initial
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.one_integral
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.append
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.append_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.tagged
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.tagged_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rate_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rate_one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.poly_rate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.shrink
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.all_prices
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cheap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.cheap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.swap_price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.fresh_price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.window
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.loss
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rate_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.loss_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.propagate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.uniform
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.decay
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.capPrice
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.C_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.poly
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.simple
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vacant
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.occupied
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Disintegrates
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Disintegrates.bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.globalAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.swapAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.loopAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.localAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.loop_price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.weight
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.normalized
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.annihilation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field.noise
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.quartet_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.density2
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.beyond
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.two_body
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.around
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.patch
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.diff_patch
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Level
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.level
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body.Birth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body.grade
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body.up
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body.all
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.step
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.climbs
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.cost
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Polar.approx
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.ρ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.normalizer
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.heat
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vertex
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.norm_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rho_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rho_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.rho_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.G_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.vertex_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_G
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.G_upper
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.escaping
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.upper_leg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.prefactor
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.relative_tends
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.continuous_G
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.constant
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.size
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.relative
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.size_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.shape
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.heat_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.kernel
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Racah
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.regular
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.half_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.ratio_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.whole
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.major
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.pointwise
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.converge_mass
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.share
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.limit_share
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.share_unit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_loss
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_jump
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.damp_grade
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Meter.close
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.diag
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.factors
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.four_roots
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.factors_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.density
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.cauchy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.pair_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.main
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.blanket
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.gibbs
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.portion
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.coordinate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.both_meas
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.sandwich
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.halfLine
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.ratio
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.reflection
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.half_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.quotient
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.Y
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.reduce
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.keep
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.symmetric
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.contraction
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.norm_Y
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve.commute
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.cross
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.Return
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.channel
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.cut
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.take
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.take_bounds
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.take_measurable
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.take_tends
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.source_ratio
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Parts.original
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Parts.supported
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Parts.split_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Parts.error
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.choices
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Ready.approximation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.central
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.keep
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.center
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.central_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.fixed_z
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.central_z
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.converges
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.pair_width
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.raised
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.walk
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Seed.poly
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Ready.even
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Ready.partialSum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Ready.trial
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Tiny
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.even
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.partialSum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.at_even
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.at_sum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.even_pow
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.even_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.sum_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.telescope
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.trial
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.trial_mem
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.trial_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.trial_error
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.S
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.diff
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.Flat
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.err
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.forward
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.raised
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.lowered
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.shifted
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands.bounded
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.squares
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.cap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.inside
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.more
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.split
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.Birth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.upper
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.pair
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.path
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell.path_ready
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades.up
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.bracket
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.flip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.reverse_estimate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.full_bracket
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Growth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Growth.plus
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Growth.poly
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Envelope
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.envelope_exists
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Bands
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Body
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Cell
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Field
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Grades
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Match
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Meter
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series.Native
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Ordered
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Parts
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Polar
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Readout
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Path.Ready
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Resolve
#print axioms SixBirdsBH.Replica.Gravitational.ThermalMark.Series
