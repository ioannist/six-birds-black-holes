import SixBirdsBH.Replica.Gravitational.LaunchHierarchy
import SixBirdsBH.Replica.Gravitational.LaunchPrices
import SixBirdsBH.Replica.Gravitational.LaunchDrift
import SixBirdsBH.Replica.Gravitational.LaunchEdges
import SixBirdsBH.Replica.Gravitational.LaunchTelescope
import SixBirdsBH.Replica.Gravitational.LaunchWeights
import SixBirdsBH.Replica.Gravitational.LaunchColumns
import SixBirdsBH.Replica.Gravitational.LaunchWord
import SixBirdsBH.Replica.Gravitational.LaunchOccupied
import SixBirdsBH.Replica.Gravitational.LaunchBodyTrace
import SixBirdsBH.Replica.Gravitational.LaunchPropagation
import SixBirdsBH.Replica.Gravitational.LaunchReceiving
import SixBirdsBH.Replica.Gravitational.LaunchClocks
import SixBirdsBH.Replica.Gravitational.LaunchFlagSlots
import SixBirdsBH.Replica.Gravitational.LaunchDecode
import SixBirdsBH.Replica.Gravitational.LaunchTerminal

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.inverse
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.Flight
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.PacketTail
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.inverse_le
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.flight
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.terminal
#print axioms SixBirdsBH.Replica.Gravitational.Launch.positive
#print axioms SixBirdsBH.Replica.Gravitational.Launch.lastBit
#print axioms SixBirdsBH.Replica.Gravitational.Launch.no_hole
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.final_read
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.success
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.failure
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.succeeded
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.failed
#print axioms SixBirdsBH.Replica.Gravitational.Launch.slice
#print axioms SixBirdsBH.Replica.Gravitational.Launch.dummy
#print axioms SixBirdsBH.Replica.Gravitational.Launch.replace_ref
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.stage
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.stage_trace
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.wrong
#print axioms SixBirdsBH.Replica.Gravitational.Launch.launch
#print axioms SixBirdsBH.Replica.Gravitational.Launch.prefixChart
#print axioms SixBirdsBH.Replica.Gravitational.Launch.edges
#print axioms SixBirdsBH.Replica.Gravitational.Launch.nearest
#print axioms SixBirdsBH.Replica.Gravitational.Launch.chart_local
#print axioms SixBirdsBH.Replica.Gravitational.Launch.incoming
#print axioms SixBirdsBH.Replica.Gravitational.Launch.zero_once
#print axioms SixBirdsBH.Replica.Gravitational.Launch.native_series
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Blocks
#print axioms SixBirdsBH.Replica.Gravitational.Launch.scalar
#print axioms SixBirdsBH.Replica.Gravitational.Launch.physical
#print axioms SixBirdsBH.Replica.Gravitational.Launch.liftCol
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Local
#print axioms SixBirdsBH.Replica.Gravitational.Launch.one_step
#print axioms SixBirdsBH.Replica.Gravitational.Launch.powers
#print axioms SixBirdsBH.Replica.Gravitational.Launch.full_series
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.ψ
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.weight
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.mass
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.miss
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.admissible
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Sectors.weights
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Run
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Run.source
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Run.accumulated
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Run.At
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Run.whole
#print axioms SixBirdsBH.Replica.Gravitational.Launch.arrange
#print axioms SixBirdsBH.Replica.Gravitational.Launch.deposit
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.receiving
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.raw
#print axioms SixBirdsBH.Replica.Gravitational.Launch.joint
#print axioms SixBirdsBH.Replica.Gravitational.Launch.on_body
#print axioms SixBirdsBH.Replica.Gravitational.Launch.off_body
#print axioms SixBirdsBH.Replica.Gravitational.Launch.reduce
#print axioms SixBirdsBH.Replica.Gravitational.Launch.erased
#print axioms SixBirdsBH.Replica.Gravitational.Launch.traced
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.share
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.all_shares
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.choose
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.tick
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.length
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.increasing
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.start
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.power
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.legal
#print axioms SixBirdsBH.Replica.Gravitational.Launch.phase
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.entrance
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.propagated
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.transport
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.clockMatrix
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.complete
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.block
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Spectrum.inverse
#print axioms SixBirdsBH.Replica.Gravitational.Launch.drift
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.segment
#print axioms SixBirdsBH.Replica.Gravitational.Launch.ray
#print axioms SixBirdsBH.Replica.Gravitational.Launch.coord
#print axioms SixBirdsBH.Replica.Gravitational.Launch.unit_ray
#print axioms SixBirdsBH.Replica.Gravitational.Launch.coord_scale
#print axioms SixBirdsBH.Replica.Gravitational.Launch.no_loss
#print axioms SixBirdsBH.Replica.Gravitational.Launch.readColumn
#print axioms SixBirdsBH.Replica.Gravitational.Launch.read_all
#print axioms SixBirdsBH.Replica.Gravitational.Launch.dyad
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.lengths
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.emit_small
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.aged
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.premature
#print axioms SixBirdsBH.Replica.Gravitational.Launch.Design.three
