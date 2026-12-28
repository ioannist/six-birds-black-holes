import SixBirdsBH.Replica.Gravitational.ControlledMMRotation
import SixBirdsBH.Replica.Gravitational.ControlledMMBlocks
import SixBirdsBH.Replica.Gravitational.ControlledMMCounterdrive
import SixBirdsBH.Replica.Gravitational.ControlledMMSuffix
import SixBirdsBH.Replica.Gravitational.ControlledMMModes
import SixBirdsBH.Replica.Gravitational.ControlledMMDrivenWord
import SixBirdsBH.Replica.Gravitational.ControlledMMSewing
import SixBirdsBH.Replica.Gravitational.ControlledMMPhysicalFrame
import SixBirdsBH.Replica.Gravitational.ControlledMMEmptySector
import SixBirdsBH.Replica.Gravitational.ControlledMMWavepacket
import SixBirdsBH.Replica.Gravitational.ControlledMMSwitch
import SixBirdsBH.Replica.Gravitational.ControlledMMComplete

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.free_star
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.mark
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.pulse_clock
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.controlled
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Column
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.species
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.count
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.onLead
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.applyTo
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.product
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.pack
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.native
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.read
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.agreement
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.remove
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.empty
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Frame.real_pulse
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.driven
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.exitAt
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.exact_pulse
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.chain
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.prefix_eq
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.reached
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.at_cut
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Modes
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.inlet
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.photon
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.spare
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.active
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.spare_left
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.spare_right
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.free
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.vacuum
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.packet
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.surviving
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.tail_placement
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.untouched
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.next_bit
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.quarter
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.propagator
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.transfer
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.programmed
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.same_support
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.program
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.J
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.P
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.K
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.drive
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.swap
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.jump
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.supported
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.generator
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.reduce
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.both
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.scalar_exp
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.eigen
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.turn
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.selfadjoint
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.Pair.switch
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.work
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.g
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.h
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.g_sq
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.expand
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.polynomials
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.packet_moments
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.evolving
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.outgoing
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.open_at
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.terminal
#print axioms SixBirdsBH.Replica.Gravitational.ControlledMM.driven_terminal
