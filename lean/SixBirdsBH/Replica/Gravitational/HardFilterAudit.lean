import SixBirdsBH.Replica.Gravitational.HardFilterShift
import SixBirdsBH.Replica.Gravitational.HardFilterMatrix
import SixBirdsBH.Replica.Gravitational.HardFilterPolynomial
import SixBirdsBH.Replica.Gravitational.HardFilterAtSource
import SixBirdsBH.Replica.Gravitational.HardFilterBasis
import SixBirdsBH.Replica.Gravitational.HardFilterExpansion
import SixBirdsBH.Replica.Gravitational.HardFilterCoherent
import SixBirdsBH.Replica.Gravitational.HardFilterTail
import SixBirdsBH.Replica.Gravitational.HardFilterCoefficients
import SixBirdsBH.Replica.Gravitational.HardFilterOriginal
import SixBirdsBH.Replica.Gravitational.HardFilterOccupied
import SixBirdsBH.Replica.Gravitational.HardFilterStack
import SixBirdsBH.Replica.Gravitational.HardFilterKraus
import SixBirdsBH.Replica.Gravitational.HardFilterRest
import SixBirdsBH.Replica.Gravitational.HardFilterPair
import SixBirdsBH.Replica.Gravitational.HardFilterReference
import SixBirdsBH.Replica.Gravitational.HardFilterUniform
import SixBirdsBH.Replica.Gravitational.HardFilterCode
import SixBirdsBH.Replica.Gravitational.HardFilterPacketLists
import SixBirdsBH.Replica.Gravitational.HardFilterOrbit
import SixBirdsBH.Replica.Gravitational.HardFilterTransfer
import SixBirdsBH.Replica.Gravitational.HardFilterComplement
import SixBirdsBH.Replica.Gravitational.HardFilterReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.joint
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.wanted
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.miss
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.absent
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.present
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.extra
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.row_error
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.concat
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.scale
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.prepend
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Realized.scale_by
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Realized.sum
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Realized.on_mode
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.samples
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.zeroBox
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.balance
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.input
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.target
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.reserve
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.unit_target
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Coordinates
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.chart
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.ideal
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.defect
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.exhaust_error
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.act
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.pull
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.whole
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.realize
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Instrument
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.choose_filter
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.native
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.single_le
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.number_step
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.number_parent
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.unique
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.cap_pos
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.weight_le
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code.col
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code.reset
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code.inside
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code.erase
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Code.normalized
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.column_bill
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Good
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.stack
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.width
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.enough
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Modes.actual
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Modes.independent
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Modes.gram
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep.data
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep.one
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep.word_action
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep.poly_action
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep.convert_rows
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.nominal
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.success
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.failure
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.complete
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.amps
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.full
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.occupied
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.unscaled
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.DenseRows
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.HardRep
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.simultaneous
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.word
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.evalPoly
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.embed
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.relabel
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.unite
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.Accurate
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.uniform
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.row
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.at_row
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.other
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.diag
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.row_norm
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.coords_inner
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.out
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.out_support
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.in_chart
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.amp
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.seen
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.reserve_empty
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.slice_entry
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.original
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.cross
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.pair
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.branch
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.reduced
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.word_apply
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.filter_apply
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.filter_at
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.finite_support
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.finite_mix
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.mixedWord
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.mixed
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.word_real
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.common
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.degree
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.bill
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.filterRow
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.bill_pos
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.filter_bound
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.applyWord_eq
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.vacuum_control
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.mem_layer
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.layer_sum
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.mass_le
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.exhaust
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.tail
#print axioms SixBirdsBH.Replica.Gravitational.HardFilter.mass_on
