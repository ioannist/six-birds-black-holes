import SixBirdsBH.Replica.Gravitational.PinchSuffix
import SixBirdsBH.Replica.Gravitational.PinchPass
import SixBirdsBH.Replica.Gravitational.PinchStack
import SixBirdsBH.Replica.Gravitational.PinchCompress
import SixBirdsBH.Replica.Gravitational.PinchPlain
import SixBirdsBH.Replica.Gravitational.PinchSandwich
import SixBirdsBH.Replica.Gravitational.PinchPartner
import SixBirdsBH.Replica.Gravitational.PinchPatterns
import SixBirdsBH.Replica.Gravitational.PinchRestricted
import SixBirdsBH.Replica.Gravitational.PinchWeights
import SixBirdsBH.Replica.Gravitational.PinchSplit
import SixBirdsBH.Replica.Gravitational.PinchMarks
import SixBirdsBH.Replica.Gravitational.PinchColours
import SixBirdsBH.Replica.Gravitational.PinchRecolour
import SixBirdsBH.Replica.Gravitational.PinchExchange
import SixBirdsBH.Replica.Gravitational.PinchCenter
import SixBirdsBH.Replica.Gravitational.PinchSymmetry
import SixBirdsBH.Replica.Gravitational.PinchNested
import SixBirdsBH.Replica.Gravitational.PinchFilter
import SixBirdsBH.Replica.Gravitational.PinchObserve
import SixBirdsBH.Replica.Gravitational.PinchMajorant
import SixBirdsBH.Replica.Gravitational.PinchCircle
import SixBirdsBH.Replica.Gravitational.PinchQuadratic
import SixBirdsBH.Replica.Gravitational.PinchDenominator
import SixBirdsBH.Replica.Gravitational.PinchKernel
import SixBirdsBH.Replica.Gravitational.PinchMarginal
import SixBirdsBH.Replica.Gravitational.PinchFoldPair
import SixBirdsBH.Replica.Gravitational.PinchTwoPoint
import SixBirdsBH.Replica.Gravitational.PinchPowers
import SixBirdsBH.Replica.Gravitational.PinchInsertion
import SixBirdsBH.Replica.Gravitational.PinchSeparation
import SixBirdsBH.Replica.Gravitational.PinchProjection
import SixBirdsBH.Replica.Gravitational.PinchShared
import SixBirdsBH.Replica.Gravitational.PinchJointMeasure
import SixBirdsBH.Replica.Gravitational.PinchTransport
import SixBirdsBH.Replica.Gravitational.PinchDiffuse
import SixBirdsBH.Replica.Gravitational.PinchDecay
import SixBirdsBH.Replica.Gravitational.PinchBounds

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.close
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.cross
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.basis_induction
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.recolour_sym
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.recolour_word
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.colour_law
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.monomial_integral
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.marginal
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.field_fades
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.centered_fades
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.numerator
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.kernel
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.propagated
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.vanish
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.four_rule
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.off_diagonal
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.multiplier_cont
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.contract
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.radius_quotient
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.denom
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.dif_cont
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.test_int
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.delta_T
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.step_T
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.unseen
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.single
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.cast_prod
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.unit_pair
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.quadratic
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.evaluated
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.joint_measure
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.fold
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.angle_surjective
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.angle_neg
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.haar_fold
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.coord_cont
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.coord_angle
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.coord_cast
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.wgt_cast
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.wgt_cont
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.weight_cont
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.swap_integrals
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.dominated
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.bound
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.single_field
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.symmetry
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.by_tests
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.project_eq
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.gradient
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.movement
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.repeat_step
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.squared
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.combo
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.approx
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.separate
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.move_gap
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.move
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.move_all
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.square
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.pair_int
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.power_left
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.insertion
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.evaluate
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.nesting
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.heat_ok
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.powers
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.legal
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.symm
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.cyclic
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.positive
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.identical
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.onA_star
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.both_star
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.double
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.bank_cast
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.scan_pair
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.turn
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.left
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.other_left
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.center
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.join
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.read
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.stack
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.fold_pair
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.swap
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.exchange_A
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.exchange_plain
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.partner
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.footprint
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.marked_four
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.mark_eval
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.poly
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.present
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.scalar
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.outside
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.accepts_all
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.restrict_four
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.routes
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.unmarked
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.forget
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.twice
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.different
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.matched
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.four_list
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.Pair
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.sandwich
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.decompose
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.split
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.compressed
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.remove_power
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.dye
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.plain
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.Project
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.majorant
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.form
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.reduce
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.power
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.step
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.shared
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.rate
#print axioms SixBirdsBH.Replica.Gravitational.Pinch.fades
