import SixBirdsBH.Closure.Smoothness.JTFloorAngle
import SixBirdsBH.Closure.Smoothness.JTFloorPolynomial
import SixBirdsBH.Closure.Smoothness.JTFloorUniform
import SixBirdsBH.Closure.Smoothness.JTFloorWire
import SixBirdsBH.Closure.Smoothness.JTFloorPrimitive
import SixBirdsBH.Closure.Smoothness.JTFloorSides
import SixBirdsBH.Closure.Smoothness.JTFloorGreen
import SixBirdsBH.Closure.Smoothness.JTFloorCoefficient
import SixBirdsBH.Closure.Smoothness.JTFloorReturn
import SixBirdsBH.Closure.Smoothness.JTFloorClock

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.action
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.form
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.velocity
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.spatial
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.square
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.reserve
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Reference.euler
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.cost
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.energy
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.charges
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.numerator
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.square
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.eliminate
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.c₀
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.rate
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.wire
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.normalized
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.alpha
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.arch
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.adjusted
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.span
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.integral
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.left
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.right
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.exact_green
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.coefficient
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.margin
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.ns
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.ns_charge
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.source
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.root
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.angle
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.factor
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.line
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.residual
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.pos
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.diff
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.bottom
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.lower
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.side
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.S
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.radial
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.uniform
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.size
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.green
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.opening
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.mass
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.price
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.primitive
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.derivative
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.endpoints
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.weighted
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.apply_source
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.continuation
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.lowR
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.lowS
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.loss
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.k_bound
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.polynomial
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.domain
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.totals
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.sl
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.sr
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.U
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.Q
#print axioms SixBirdsBH.Closure.Smoothness.JTCollector.Floor.chart
