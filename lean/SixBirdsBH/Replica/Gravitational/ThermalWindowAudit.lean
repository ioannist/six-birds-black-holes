import SixBirdsBH.Replica.Gravitational.ThermalWindowQuartet
import SixBirdsBH.Replica.Gravitational.ThermalWindowNormalization
import SixBirdsBH.Replica.Gravitational.ThermalWindowFamily
import SixBirdsBH.Replica.Gravitational.ThermalWindowCost
import SixBirdsBH.Replica.Gravitational.ThermalWindowStrip
import SixBirdsBH.Replica.Gravitational.ThermalWindowDensities
import SixBirdsBH.Replica.Gravitational.ThermalWindowExponent
import SixBirdsBH.Replica.Gravitational.ThermalWindowPhysical
import SixBirdsBH.Replica.Gravitational.ThermalWindowFloor
import SixBirdsBH.Replica.Gravitational.ThermalWindowResponse
import SixBirdsBH.Replica.Gravitational.ThermalWindowMidpoint
import SixBirdsBH.Replica.Gravitational.ThermalWindowDetuning
import SixBirdsBH.Replica.Gravitational.ThermalWindowBorn
import SixBirdsBH.Replica.Gravitational.ThermalWindowSchedule
import SixBirdsBH.Replica.Gravitational.ThermalWindowBudget
import SixBirdsBH.Replica.Gravitational.ThermalWindowDomain
import SixBirdsBH.Replica.Gravitational.ThermalWindowExact
import SixBirdsBH.Replica.Gravitational.ThermalWindowAllPhotons
import SixBirdsBH.Replica.Gravitational.ThermalWindowMeter
import SixBirdsBH.Replica.Gravitational.ThermalWindowSpectrum
import SixBirdsBH.Replica.Gravitational.ThermalWindowHartleHawking
import SixBirdsBH.Replica.Gravitational.ThermalWindowSectors
import SixBirdsBH.Replica.Gravitational.ThermalWindowCatalogue
import SixBirdsBH.Replica.Gravitational.ThermalWindowMatched
import SixBirdsBH.Replica.Gravitational.ThermalWindowWork
import SixBirdsBH.Replica.Gravitational.ThermalWindowCharged
import SixBirdsBH.Replica.Gravitational.ThermalWindowDecoder
import SixBirdsBH.Replica.Gravitational.ThermalWindowReflection
import SixBirdsBH.Replica.Gravitational.ThermalWindowVacuum
import SixBirdsBH.Replica.Gravitational.ThermalWindowEarly
import SixBirdsBH.Replica.Gravitational.ThermalWindowConstant
import SixBirdsBH.Replica.Gravitational.ThermalWindowReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.side
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.plus
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.minus
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.response
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.side_meas
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.detailed
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.response_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.normalized
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.orth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.same
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.energy_cross
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.bounds
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.Spectrum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.single
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.hh_energy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.joint
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.down
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.up
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.W
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.both
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.kms
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.real_gap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.mid_cost
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.gaps
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.identify
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.test
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.signal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.amplitude
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.signal_eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.base
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.price_exact
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.base_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.weight_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.on_strip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.ceiling
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.ceiling_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.independent
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.heat
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.measure_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Meter.residual
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.overlap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.early
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.at_cooling
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.access
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.amp_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.basis_price
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.C_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.constant
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.signed_delta
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.contract
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.first_input
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.second_input
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.coupling
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.single
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.bell
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.sign
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Decoder.self
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.Loss
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.charged
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.rate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.rate_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.born
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.first
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.one_more
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.remainder
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.decay
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.literal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.bump
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.extra
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.exponent
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.cg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.cg_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.smear
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Work
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Work.dominate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.price_tail
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.transfer
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.compare
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.early
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.term
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Flow.duhamel
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.q
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.clock
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.q_eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.clock_eq
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.q_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.clock_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.at_date
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.date_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.at_least
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.paid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.rho
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.sigma
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.core
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.jacobian
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.rho_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.sigma_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.quartet_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.core_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.match_inner
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.unit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.pair
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.floor
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.high
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.low
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.mid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.window
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.mid_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.in_window
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.strip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.a
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.b
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.rest
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.ψ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.cancels
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.circle
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.rest_orth
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.rest_unit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Seeds.rest_pair
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.phase
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.pulse
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.centered
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.real_pulse
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.quadratic
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.capture
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.G
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.quartet
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.evenG
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.exchange
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.sinh_big
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.sinh_small
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.diff_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.sum_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.phi
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.eps
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.amp
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.C
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.Cstar
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.Z
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.cγ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.r
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.C_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.Z_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.r_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.omega_mean
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.born_ge
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.unitEnergy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.Family.first
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.norm_profile
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.vertical
#print axioms SixBirdsBH.Replica.Gravitational.ThermalWindow.quartet_eq
