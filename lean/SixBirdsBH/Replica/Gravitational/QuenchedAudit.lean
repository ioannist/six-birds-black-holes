import SixBirdsBH.Replica.Gravitational.QuenchedBasis
import SixBirdsBH.Replica.Gravitational.QuenchedRotate
import SixBirdsBH.Replica.Gravitational.QuenchedRaw
import SixBirdsBH.Replica.Gravitational.QuenchedCauchy
import SixBirdsBH.Replica.Gravitational.QuenchedGrowth
import SixBirdsBH.Replica.Gravitational.QuenchedTail
import SixBirdsBH.Replica.Gravitational.QuenchedSpectral
import SixBirdsBH.Replica.Gravitational.QuenchedClip
import SixBirdsBH.Replica.Gravitational.QuenchedWords
import SixBirdsBH.Replica.Gravitational.QuenchedTelescope
import SixBirdsBH.Replica.Gravitational.QuenchedSequence
import SixBirdsBH.Replica.Gravitational.QuenchedSection
import SixBirdsBH.Replica.Gravitational.QuenchedPassage
import SixBirdsBH.Replica.Gravitational.QuenchedVacuum
import SixBirdsBH.Replica.Gravitational.QuenchedDiagonal
import SixBirdsBH.Replica.Gravitational.QuenchedCalculus
import SixBirdsBH.Replica.Gravitational.QuenchedSections
import SixBirdsBH.Replica.Gravitational.QuenchedProducts
import SixBirdsBH.Replica.Gravitational.QuenchedWitness
import SixBirdsBH.Replica.Gravitational.QuenchedSelection
import SixBirdsBH.Replica.Gravitational.QuenchedReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.word_cost
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.word_norm
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.discrepancy
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.consistent
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.recorded
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.populations
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.select
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.original
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.assign
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.dimensions
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.actual
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.grid
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.source
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.all_probes
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.Represents
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.words
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.rows_return
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.clip_cost
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.clip_norm
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.real_scalar
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.real_field
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.in_algebra
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.encode
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.first
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.second
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.eval_le
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.continuousPart
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.continuous_section
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.coordinate
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.member
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.calculus
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.Vacuum.apply
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.gen_pass
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.rot_mul
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.rot_avg
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.raw_basis
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.dimension
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.sorted
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.shift_trace
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.decompose
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.Passing.add
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.Passing.scale
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.extend_words
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.avgbound
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.closed
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.increasing
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.physical
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.ordered
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.one_change
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.mixed_limit
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.clip_limit
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.price
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.boundary_pos
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.growth
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.power_limit
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.same_law
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.raw_star
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.initial
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.clipped_star
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.cut_spectral
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.diag_pow
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.diag_error
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.squared
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.cost_prod
#print axioms SixBirdsBH.Replica.Gravitational.Quenched.cauchy
