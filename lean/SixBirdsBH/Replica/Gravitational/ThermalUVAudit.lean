import SixBirdsBH.Replica.Gravitational.ThermalUVModes
import SixBirdsBH.Replica.Gravitational.ThermalUVDensity
import SixBirdsBH.Replica.Gravitational.ThermalUVEnvelope
import SixBirdsBH.Replica.Gravitational.ThermalUVAngle
import SixBirdsBH.Replica.Gravitational.ThermalUVWindow
import SixBirdsBH.Replica.Gravitational.ThermalUVRegulated
import SixBirdsBH.Replica.Gravitational.ThermalUVNormalization
import SixBirdsBH.Replica.Gravitational.ThermalUVPointwise
import SixBirdsBH.Replica.Gravitational.ThermalUVPositive
import SixBirdsBH.Replica.Gravitational.ThermalUVPrior
import SixBirdsBH.Replica.Gravitational.ThermalUVKernel
import SixBirdsBH.Replica.Gravitational.ThermalUVContinuum
import SixBirdsBH.Replica.Gravitational.ThermalUVStep
import SixBirdsBH.Replica.Gravitational.ThermalUVLaw
import SixBirdsBH.Replica.Gravitational.ThermalUVProcess
import SixBirdsBH.Replica.Gravitational.ThermalUVMass
import SixBirdsBH.Replica.Gravitational.ThermalUVBounds
import SixBirdsBH.Replica.Gravitational.ThermalUVConservation
import SixBirdsBH.Replica.Gravitational.ThermalUVChart
import SixBirdsBH.Replica.Gravitational.ThermalUVMemory
import SixBirdsBH.Replica.Gravitational.ThermalUVTransport
import SixBirdsBH.Replica.Gravitational.ThermalUVIdentify
import SixBirdsBH.Replica.Gravitational.ThermalUVIntegrate
import SixBirdsBH.Replica.Gravitational.ThermalUVRows
import SixBirdsBH.Replica.Gravitational.ThermalUVClock
import SixBirdsBH.Replica.Gravitational.ThermalUVVarying
import SixBirdsBH.Replica.Gravitational.ThermalUVRun
import SixBirdsBH.Replica.Gravitational.ThermalUVSeries
import SixBirdsBH.Replica.Gravitational.ThermalUVIntegrateSeries
import SixBirdsBH.Replica.Gravitational.ThermalUVPositivity
import SixBirdsBH.Replica.Gravitational.ThermalUVMissing
import SixBirdsBH.Replica.Gravitational.ThermalUVFamily
import SixBirdsBH.Replica.Gravitational.ThermalUVFinite
import SixBirdsBH.Replica.Gravitational.ThermalUVAll
import SixBirdsBH.Replica.Gravitational.ThermalUVCompact
import SixBirdsBH.Replica.Gravitational.ThermalUVFrequency
import SixBirdsBH.Replica.Gravitational.ThermalUVReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.comparison
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.classical_series
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.gamma_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.gamma_lim
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.hazard
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.hazard_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.positive
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.stay_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.stay_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.row_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.integrand
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.row_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.scale
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.slot
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.bounded
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.stay_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.recorded
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.populations
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.frequency
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.row_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.hazard_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.compact
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.uniform
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.dominated
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.row_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.probability
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.complete
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.match_head
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.oldTerm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.term
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.identify
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.old_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.old_value
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.calibrated_count
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.finite
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.oldHead
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.probe
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.probeRow
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.write
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.transport_row
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.density_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cap
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cap_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.arm
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.valid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Family.time_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.insert
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.start
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.exported
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.unclip
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.angle_covers
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.missing
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.monotone
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.upward
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.change
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.change_hazard
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.compare
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.subordinate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.geometric
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.no_explosion
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.conservation
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.term_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.prefix_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_absolute
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.domination
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.run_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.run_one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.mass_law
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.unit_history
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.series
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.prefix_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.angle_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.en_angle
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.energy_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.density_meas
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.angle_integral
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass_succ
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.tail_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.tail_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass_sum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_cont
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.iterate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.tail
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.mass
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.next
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.advance
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.run
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.densityRate
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.continuous_rates
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.continuum
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.limit_drop
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.uniform_rates
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.rho_pos
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.upper
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.envelope_int
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal_bound
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.mark_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.run_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_mono
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_zero
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_sub
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_smul
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates.step_one
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.step_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.slope
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.reassemble
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.numerator
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.density_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.density_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.energy_lower
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.q_continuous
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.Rates
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cut
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.native_formula
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.physical_rates
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cut_drop
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.eventually_inside
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.band_ae
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.density
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal_lim
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.calibrated
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.normalized
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.inside
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal_meas
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.thermal_le
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.angle_factor
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.energy_nn
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cuts
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.interior_point
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.interior_of_admitted
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.energy
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.en_continuous
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.atom_avoid
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.average_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.cap_limit
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.law
#print axioms SixBirdsBH.Replica.Gravitational.ThermalUV.prior_limit
