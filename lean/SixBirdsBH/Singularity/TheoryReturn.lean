import SixBirdsBH.Singularity.Finite
import SixBirdsBH.Singularity.Localization.Subspace
import SixBirdsBH.Singularity.Localization.Limits
import SixBirdsBH.Singularity.Localization.UnionLedger
import SixBirdsBH.Singularity.Localization.Closeness
import SixBirdsBH.Singularity.Localization.Mixture
import SixBirdsBH.Singularity.Localization.Ladder
import SixBirdsBH.Singularity.Completion.Validity
import SixBirdsBH.Singularity.Crowding

/-! Assembled finite T9 returns. The operational lifetime, quantum route
family and independent Markov crowding control retain their actual carriers.
The product-data completion is not a normalized quantum-state completion.
Curvature, a spacetime clock and physical witness recognition remain separate. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsBH.Singularity
open Localization Completion.Model Completion.Core

theorem actual_finite_theory_return :
    lastAnyTarget Controls.maximalRun Controls.Cap.area Controls.target=some 2 ∧
    (∀ j plus,symmetricCapacity (routeFrame (resolutionDepth j) plus)
      (cellCount (resolutionDepth j))<1) ∧
    (∀ plus : Bool,Tendsto (fun j =>
      localizationIndex (routeSpace (resolutionDepth j) plus)
        (routeCell (resolutionDepth j))) atTop (𝓝 0)) ∧
    (∀ j,localizationIndex (routeUnion (resolutionDepth j))
      (routeCell (resolutionDepth j))=1) ∧
    Tendsto (fun j => energy (routeVector (resolutionDepth j) true-
      routeVector (resolutionDepth j) false)) atTop (𝓝 0) ∧
    (∀ p j,(Matrix.trace ((finiteDensity p j).matrix*populationObservable j)).re=target p) ∧
    ¬TargetLimitCompleted ell target ∧
    TargetLimitCompleted (singularPathRepairQuotient ell target) target ∧
    ¬IsClosed {f : Nat → ℝ | Completion.Validity.FiniteNormalizedField f} ∧
    Crowding.dobrushin Crowding.averagingKernel=1/2 :=
  ⟨Controls.last_any_exact_two,shifted_strict_route_capacity,
    shifted_route_localization_limit,same_source_coherent_union_failure.2,
    same_source_routes_near,same_source_density_target,raw_not_completed,
    target_preserving_repair.2,Completion.Validity.normalized_field_validity_not_closed,
    Crowding.averaging_dobrushin⟩

end SixBirdsBH.Singularity
