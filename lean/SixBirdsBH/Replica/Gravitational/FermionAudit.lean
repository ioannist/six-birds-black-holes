import SixBirdsBH.Replica.Gravitational.FermionPhase
import SixBirdsBH.Replica.Gravitational.FermionGrade
import SixBirdsBH.Replica.Gravitational.FermionProducts
import SixBirdsBH.Replica.Gravitational.FermionMarker
import SixBirdsBH.Replica.Gravitational.FermionSign
import SixBirdsBH.Replica.Gravitational.FermionTrace
import SixBirdsBH.Replica.Gravitational.FermionSelector
import SixBirdsBH.Replica.Gravitational.FermionHalf
import SixBirdsBH.Replica.Gravitational.FermionMidpoint
import SixBirdsBH.Replica.Gravitational.FermionCarrier
import SixBirdsBH.Replica.Gravitational.FermionBlend
import SixBirdsBH.Replica.Gravitational.FermionGrid
import SixBirdsBH.Replica.Gravitational.FermionIncidence
import SixBirdsBH.Replica.Gravitational.FermionExchange
import SixBirdsBH.Replica.Gravitational.FermionReduce
import SixBirdsBH.Replica.Gravitational.FermionExact
import SixBirdsBH.Replica.Gravitational.FermionLinear
import SixBirdsBH.Replica.Gravitational.FermionBank
import SixBirdsBH.Replica.Gravitational.FermionConvex
import SixBirdsBH.Replica.Gravitational.FermionIntegrate
import SixBirdsBH.Replica.Gravitational.FermionMoments
import SixBirdsBH.Replica.Gravitational.FermionSelect
import SixBirdsBH.Replica.Gravitational.FermionPhysical
import SixBirdsBH.Replica.Gravitational.FermionQuench
import SixBirdsBH.Replica.Gravitational.FermionSizes
import SixBirdsBH.Replica.Gravitational.FermionSupport

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.generator
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.swap_sign
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.word_grade
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.pair_sign
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.exchange
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.mixed_ok
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.mixed_symm
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.supported
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.fixed_raw
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.sizes
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.row_size
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.private_slot
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.freeze
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.normalized
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.enough
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.dense
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.slow
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.finite_mem
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.target_mem
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.word_integrable
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.conditional_mem
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.order_mem
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.phase
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.hermitian
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.square
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.convex
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.finite_spin
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.sample
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.anti
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.word_comm
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.zero_marker
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.expand
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.distribute
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.linear
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.separate
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.untouched
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.single
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.real_trace
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.exact_spin
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.move
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.flip
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.fixed
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.fixed_span
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.reduce
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.isolated
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.attach
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.selfAdjoint
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.smaller
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.strips
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.same_key
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.overlap
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.share
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.average
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.marker
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.compressed
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.half
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.apart
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.cover
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.sector
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.blend_grade
#print axioms SixBirdsBH.Replica.Gravitational.Fermion.balance
