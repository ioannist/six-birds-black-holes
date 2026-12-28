import SixBirdsBH.Replica.Gravitational.WallEndpointEven
import SixBirdsBH.Replica.Gravitational.WallEndpointVariation
import SixBirdsBH.Replica.Gravitational.WallEndpointTurn
import SixBirdsBH.Replica.Gravitational.WallEndpointDominant
import SixBirdsBH.Replica.Gravitational.WallEndpointBessel
import SixBirdsBH.Replica.Gravitational.WallEndpointLipschitz
import SixBirdsBH.Replica.Gravitational.WallEndpointChamber
import SixBirdsBH.Replica.Gravitational.WallEndpointIntegral
import SixBirdsBH.Replica.Gravitational.WallEndpointPositive
import SixBirdsBH.Replica.Gravitational.WallEndpointRadial
import SixBirdsBH.Replica.Gravitational.WallEndpointRadialPrice
import SixBirdsBH.Replica.Gravitational.WallEndpointImage
import SixBirdsBH.Replica.Gravitational.WallEndpointTails
import SixBirdsBH.Replica.Gravitational.WallEndpointAngle
import SixBirdsBH.Replica.Gravitational.WallEndpointImagePrice
import SixBirdsBH.Replica.Gravitational.WallEndpointNormalization
import SixBirdsBH.Replica.Gravitational.WallEndpointCoefficients
import SixBirdsBH.Replica.Gravitational.WallEndpointBudget
import SixBirdsBH.Replica.Gravitational.WallEndpointIdentity
import SixBirdsBH.Replica.Gravitational.WallEndpointReturn

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.enlarge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.PairLip.scale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pair_integral
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.segment_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.besselA_move
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.effective
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chamber
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.effective_budget
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.effective_distance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageBudgetConstant
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.native_winding_control
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.height
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.argument
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radialTerm
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.height_lower
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.argument_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_drop
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.left_turn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ordered_turn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.phase_motion
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_radius
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.geometric_winding
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.evenPhase
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.phase_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.phase_neg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.phase_size
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sinh_slope
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.phase_budget
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.besselA
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.measurable_param
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.evenPhase_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.segment_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.besselA_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.segment_integrable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.besselA_size
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dominator
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.dominator_integral
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.segment
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.majorize
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.segment_size
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cylinderBound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageScale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.windingFactor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sourceImage
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cylinder_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_exact
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageScale_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.GridLimit.same_ae
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_eq_source
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.source_grids
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.winding_return
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.difference_squares
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cosine_turn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.hyperbolic_delta
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.hyperbolic_turn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tailWeight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageSum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageFactor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.reflected
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ray_formula
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageFactor_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ray_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chamber_fits
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chamber_large
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chamber_positive
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.effective_fits
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pointPrice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pointPrice_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.endpoint
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.endpoint_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.endpoint_motion
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tail_charge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageConstant
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageConstant_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.image_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageSum_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.endpoint_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radialTerm_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_inner_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.angular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.angular_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radialPrice
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radialPrice_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.angular_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.leg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.nativeGamma
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.kernelInverse
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.leg_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patch_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inverse_exact
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gamma_positive
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inverse_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inverse_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.density
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageKernel
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.waveKernel
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.density_nonneg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.density_price
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageKernel_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.waveKernel_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.waveKernel_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.imageKernel_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.two_endpoints
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_term_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.radial_bound
