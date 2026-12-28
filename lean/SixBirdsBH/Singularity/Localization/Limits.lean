import SixBirdsBH.Singularity.Localization.BalancedFrame
import SixBirdsBH.Singularity.Localization.UnionFrame
import SixBirdsBH.Singularity.Completion.History

/-! Literal analytic joins for the ACTUAL frame-derived capacities and
localization of the independently constructed source spaces. The depth shift
is the same j+2 used by the original padded process family. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsBH.Singularity.Completion.Model

theorem shifted_balanced_actual_capacity_limit :
    Tendsto (fun j => symmetricCapacity (balancedFrame (cellCount (resolutionDepth j)))
      (cellCount (resolutionDepth j))) atTop (𝓝 0) := by
  simpa [balanced_actual_symmetric_capacity,balanced_capacity_exact,delta,div_eq_mul_inv] using
    route_delta_limit.const_mul (2 : ℝ)

theorem shifted_balanced_localization_limit :
    Tendsto (fun j => localizationIndex (balancedSpace (cellCount (resolutionDepth j)))
      (gridCell (cellCount (resolutionDepth j)))) atTop (𝓝 0) := by
  simpa [balanced_localization_exact,delta,one_div] using route_delta_limit

theorem shifted_union_actual_capacity_limit :
    Tendsto (fun j => symmetricCapacity (unionFrame (resolutionDepth j))
      (cellCount (resolutionDepth j))) atTop (𝓝 1) := by
  have hlinear := route_delta_limit.const_mul (2 : ℝ)
  have hsqrt := ((tendsto_const_nhds (x := (1 : ℝ))).sub route_delta_limit).sqrt
  simpa [union_actual_symmetric_capacity,delta,div_eq_mul_inv] using hlinear.add hsqrt

end SixBirdsBH.Singularity.Localization
