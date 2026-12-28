import SixBirdsBH.Replica.Gravitational.FullLeadSignedDensity
import SixBirdsBH.Replica.Gravitational.FullLeadFullMemory
import SixBirdsBH.Replica.Gravitational.FullLeadSpectralRate
import SixBirdsBH.Replica.Gravitational.FullLeadVolterra
import SixBirdsBH.Replica.Gravitational.FullLeadAtomicLegs
import SixBirdsBH.Replica.Gravitational.FullLeadVacuumEvolution
import SixBirdsBH.Replica.Gravitational.FullLeadSpinPhase
import SixBirdsBH.Replica.Gravitational.FullLeadShortPair
import SixBirdsBH.Replica.Gravitational.FullLeadInsertion
import SixBirdsBH.Replica.Gravitational.FullLeadCrossing
import SixBirdsBH.Replica.Gravitational.FullLeadDelayIntegral
import SixBirdsBH.Replica.Gravitational.FullLeadExactField
import SixBirdsBH.Replica.Gravitational.FullLeadKernelError
import SixBirdsBH.Replica.Gravitational.FullLeadScalarLimit
import SixBirdsBH.Replica.Gravitational.FullLeadProfile
import SixBirdsBH.Replica.Gravitational.FullLeadSaturation
import SixBirdsBH.Replica.Gravitational.FullLeadSchwartzProbe
import SixBirdsBH.Replica.Gravitational.FullLeadResonantCoordinate
import SixBirdsBH.Replica.Gravitational.FullLeadInsertedIntegral
import SixBirdsBH.Replica.Gravitational.FullLeadWindowTest
import SixBirdsBH.Replica.Gravitational.FullLeadPhysicalWindow
import SixBirdsBH.Replica.Gravitational.FullLeadBandDistance
import SixBirdsBH.Replica.Gravitational.FullLeadOnePhoton
import SixBirdsBH.Replica.Gravitational.FullLeadWaveReturn
import SixBirdsBH.Replica.Gravitational.FullLeadCommonColumns
import SixBirdsBH.Replica.Gravitational.FullLeadAllSectors
import SixBirdsBH.Replica.Gravitational.FullLeadColumnMap
import SixBirdsBH.Replica.Gravitational.FullLeadBarePicture
import SixBirdsBH.Replica.Gravitational.FullLeadPhysicalCode

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.vac_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.bra_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.part_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.bra_leg
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.spin_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.vacuum_row
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.creation_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.power_id
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.power_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.power_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.transform
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.mirror
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.correlation_all
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.transform_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.kernel_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.shift
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.fold
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.kernel_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.inverse
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.paired
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.read_packet
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.Field
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.retime
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.evolution
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.majorant
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.expand
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.remain_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.defect
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.vanish
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.to_scalar
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.diagonal
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.inserted
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.weakCoupling
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.predicted_small
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.emitted
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.dates
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.visit_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.line_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.amp_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.amp_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.plain
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.initial
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.lowering
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.signal_dist
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wave_return
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.exact_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.send_empty
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.separate
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wanted_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.survives
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.overlap
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.whole
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.square_int
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.square_id
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.atBand
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.is_contraction
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.lift_small
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.lift_dist
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.recovered
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.golden
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.damping
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.shift_integral
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.shift_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.image_on
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.image_power
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.image_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.Sector
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.raw_eq
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.scalar_scale
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.detected
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.Bare
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.release_small
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.reattached
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.identify
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.coeff_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.uniform
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.admits
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.detects
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.action
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.on_atom
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.orthogonal_sum
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.assemble_le
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.exact_has_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.at_code
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.inserted_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.inserted_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.inserted_int
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wave_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wave_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wave_limit
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.moving
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.spinning
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.visiting
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.measured
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.Schrödinger
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.speed_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.short
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.profile_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.pulse_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.pulse_two
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.profile_mass
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.arrival_mass
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.width_pos
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.center
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.band_pos
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.home
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.retains
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.support_meas
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.resonant
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.norm_coeff
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.probability
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.packet_mass
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.exhausted
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.term_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.across_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.delay_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.collision
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.survival_norm
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.survival_le
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.survival_cont
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.tilted_deriv
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.integrated
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.short_spin
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.short_sum
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.pole_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.symbol_bound
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.symbol_mem
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.rate
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.opposed
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.twice
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.decay
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.ground
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Gap.excited
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.spin
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.visit
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.ordered
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.amp
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.kernel
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.supportAt
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.pulse
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.raw
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.physicalAmp
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.packet
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.physical
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.actual
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.predicted
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.wanted
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.line
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.delay
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.integralAt
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.test
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.part
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.born
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.tangent
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.image
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.lift
#print axioms SixBirdsBH.Replica.Gravitational.FullLead.Flow.release
