import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryKernel
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTransform
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDispersion
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEnvelope
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryGaps
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryFactor
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryProfile
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTail
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDiagonal
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryRow
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryShort
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryMemory
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEquation
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryStrip
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTrial
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryProjection
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryCancel
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryPowers
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryVacuum
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryPlancherel
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryGraph
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryLoss
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTest
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryCoherence
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEntropy
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryClock
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryOrdinary
import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryReturn
import SixBirdsBH.Replica.Gravitational.ThermalOrdinarySpectral

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.hit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.conditional
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.energy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.strength
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.gap_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.gap_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.gap_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.gap_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.strength_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.real_strength
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.drift
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.budget
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.cancel
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.slope_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.amplitude
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.energy_measure
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.spectral
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.signed
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.project
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.trial_density
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.one_bit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.z
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.ξ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.ζ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.normZ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.normξ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.normζ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.normN
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.raw
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.move
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.clean
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.slope
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.raw_d
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.clean_d
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.raw_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.cost
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary.vacuum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary.coherence
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary.vacuum_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary.cross_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Ordinary.eigen_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.clock
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.law
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.initial
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.contraction
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Trial.diagonal_mass
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.threshold
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rare
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.costs
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rare_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.leakage
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.leakage_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.stripAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.strip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.strip_price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.short_strip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.remoteAtom
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.remote
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.entropy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.slope_log
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.bit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.charge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.sigma
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.sigma_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.equation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.approximation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.slice_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Cross
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Cross.pairing
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Cross.off
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.vacuumLeak
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.hardLeak
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Probe
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Probe.separate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Probe.test
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.step
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.short
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.kept
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.free
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.kept_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.free_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.compare
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.bad
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.inverseCount
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Split
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Split.good
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Split.discarded
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.M
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.D
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.M_eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.terminal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.contract
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.unit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.velocity
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.derivative
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.out
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.out_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.Graph
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.Graph.pull_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.Graph.energy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.real_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.thermal_coefficient
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.diagProb
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.half
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.around_countable
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.diagonal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.soft
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.soft_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.square_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.square_eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.count
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.low_frequency
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.force
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.Row.soft_count
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.price_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.scale_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.limit_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.A
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.candidate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.weight_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.A_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.candidate_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.squared_cost
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.population
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.survival
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.envelope
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.envelope_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rate_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.exp_pair
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rate_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rate_flat
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.profile
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.profile_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.shift
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.gap_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.qscale
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.width
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.duration
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.error
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.vanish
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.final_span
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.strip_scaled
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.scaled
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.error_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ratio
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.coeff
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.poly3
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.diff
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.factor
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ratio_bounds
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.diffCap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.diff_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.coeff_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.integrand
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.J
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.freq_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.freq_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.J_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.J_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.inversion
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.symmetric
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.J_real
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.density
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.signal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.signal_ind
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.signal_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.signal_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.causal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.transform
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.phase
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ohm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.phase_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ohm_ne
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ohm_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.rescale
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ohm_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.ohm_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.memory
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.tail
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.weight_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.toll
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.toll_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.weighted
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.weighted_norm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalOrdinary.cutoff
