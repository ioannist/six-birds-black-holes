import SixBirdsBH.Singularity.Localization.RouteCapacity
import SixBirdsBH.Singularity.Localization.Union
import SixBirdsBH.Singularity.Completion.Density

/-! SAME-source T9/F36 join. The variable finite complex route carriers have
vanishing original symmetric capacity, while their coherent span retains a
needle. The actual finite pure densities and population observables generate
the target whose product-limit data fail descent. Product-limit zero data are
not a normalized density; no continuum/geometric completion is identified. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter
open SixBirdsBH.Singularity.Completion.Model

theorem shifted_route_capacity_limit (plus : Bool) :
    Tendsto (fun j => symmetricCapacity (routeFrame (resolutionDepth j) plus)
      (cellCount (resolutionDepth j))) atTop (𝓝 0) := by
  have hh : Tendsto (fun j => 4/(cellCount (resolutionDepth j) : ℝ)) atTop (𝓝 0) := by
    simpa [delta,div_eq_mul_inv] using route_delta_limit.const_mul 4
  apply squeeze_zero _ _ hh
  · intro j
    unfold symmetricCapacity
    positivity
  · intro j
    exact route_capacity_vanishing_upper _ plus (shifted_cell_count_lower j)

theorem shifted_route_localization_limit (plus : Bool) :
    Tendsto (fun j => localizationIndex (routeSpace (resolutionDepth j) plus)
      (routeCell (resolutionDepth j))) atTop (𝓝 0) := by
  apply vanishing_capacity_squeeze _ _
    (fun j => localization_nonneg _ _) _ (shifted_route_capacity_limit plus)
  intro j
  exact (route_actual_clipped_capacity _ plus).trans (min_le_right _ _)

theorem shifted_uniform_route_anti_localization :
    ∀ε>0,∀ᶠj in atTop,∀plus : Bool,
      localizationIndex (routeSpace (resolutionDepth j) plus) (routeCell (resolutionDepth j))<ε := by
  have hh : Tendsto (fun j => 4/(cellCount (resolutionDepth j) : ℝ)) atTop (𝓝 0) := by
    simpa [delta,div_eq_mul_inv] using route_delta_limit.const_mul 4
  apply uniform_route_vanishing _ _ _ hh
  intro j plus
  exact ((route_actual_clipped_capacity _ plus).trans (min_le_right _ _)).trans
    (route_capacity_vanishing_upper _ plus (shifted_cell_count_lower j))

theorem shifted_strict_route_capacity (j : Nat) (plus : Bool) :
    symmetricCapacity (routeFrame (resolutionDepth j) plus) (cellCount (resolutionDepth j))<1 :=
  lt_of_le_of_lt (route_capacity_strict _ plus (shifted_cell_count_lower j)) (by norm_num)

/-- The original F36 source chart returns an actual member of the very
complex route line whose capacity and all-direction localization were proved. -/
theorem padded_source_in_actual_route (j : Nat) (plus : Bool) :
    (fun p : Sites (resolutionDepth j) =>
      (paddedRoute j plus (siteChart (resolutionDepth j) p).val : ℂ))∈
      routeSpace (resolutionDepth j) plus := by
  simp_rw [padded_route_chart]
  exact normalized_route_in_actual_carrier _ plus

theorem actual_route_density_chart (j : Nat) (plus : Bool)
    (p q : Sites (resolutionDepth j)) :
    (routeDensity j plus).matrix p q=
      routeVector (resolutionDepth j) plus p*star (routeVector (resolutionDepth j) plus q) := rfl

/-- Coherent span is not controlled by the individual-route limits. -/
theorem same_source_coherent_union_failure :
    (∀plus : Bool,Tendsto (fun j => localizationIndex (routeSpace (resolutionDepth j) plus)
      (routeCell (resolutionDepth j))) atTop (𝓝 0)) ∧
    (∀j,localizationIndex (routeUnion (resolutionDepth j)) (routeCell (resolutionDepth j))=1) :=
  ⟨shifted_route_localization_limit,fun j => actual_coherent_localization _⟩

/-- The signed value is an actual density-observable trace, not an appended
source label. This identity holds at every finite resolution. -/
theorem same_source_density_target (p : Process) (j : Nat) :
    (Matrix.trace ((finiteDensity p j).matrix*populationObservable j)).re=target p := by
  rw [actual_density_signature_return,population_probe_return,target_return]

/-- Original-target failure is retained; the existing F36 joint repair does
not replace the signed target by its lossy square. -/
theorem same_source_target_obstruction :
    (∀plus : Bool,Tendsto (fun j => localizationIndex (routeSpace (resolutionDepth j) plus)
      (routeCell (resolutionDepth j))) atTop (𝓝 0)) ∧
    (¬∃bar : Bool → ℝ,bar ∘ ell=target) ∧
    (∀p j,(Matrix.trace ((finiteDensity p j).matrix*populationObservable j)).re=target p) :=
  ⟨shifted_route_localization_limit,raw_no_full_factor,same_source_density_target⟩

end SixBirdsBH.Singularity.Localization
