import SixBirdsBH.Singularity.Completion.Density

/-! The actual normalized finite source fields escape to zero in the product
interface. The validity predicate is not closed in that topology. This is a
countercontrol to an unearned normalized-witness/AOR return, not a no-go for
all possible quantum completions or for curvature. -/
noncomputable section
open Filter Topology
open scoped BigOperators
namespace SixBirdsBH.Singularity.Completion.Validity
open SixBirdsBH.Singularity.Localization SixBirdsBH.Singularity.Completion.Model

def FiniteNormalizedField (f : Nat → ℝ) : Prop :=
  ∃N : Nat,(∀n,N≤n → f n=0) ∧ (∑n∈Finset.range N,(f n)^2)=1

theorem padded_is_normalized_finite (j : Nat) (plus : Bool) :
    FiniteNormalizedField (paddedRoute j plus) := by
  refine ⟨cellCount (resolutionDepth j)*2,?_,?_⟩
  · intro n hn
    exact padded_support j plus n hn
  · have h := actual_finite_unit_norm j plus
    have he := (siteChart (resolutionDepth j)).sum_comp
      (fun p : Fin (cellCount (resolutionDepth j)*2) => (paddedRoute j plus p.val)^2)
    have hf : (∑p : Fin (cellCount (resolutionDepth j)*2),(paddedRoute j plus p.val)^2)=1 :=
      he.symm.trans h
    exact (Fin.sum_univ_eq_sum_range (fun n => (paddedRoute j plus n)^2)
      (cellCount (resolutionDepth j)*2)).symm.trans hf

theorem zero_is_invalid : ¬FiniteNormalizedField (0 : Nat → ℝ) := by
  rintro ⟨N,_,h⟩
  simpa using h

theorem actual_zero_in_validity_closure :
    (0 : Nat → ℝ)∈closure {f | FiniteNormalizedField f} := by
  have hlim : Tendsto (paddedRoute · true) atTop (𝓝 (0 : Nat → ℝ)) := by
    simpa [history,ell,limitChart] using actual_full_limit Process.plus
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall (fun j => padded_is_normalized_finite j true))

theorem normalized_field_validity_not_closed :
    ¬IsClosed {f : Nat → ℝ | FiniteNormalizedField f} := by
  intro hclosed
  exact zero_is_invalid (hclosed.closure_subset actual_zero_in_validity_closure)

/-- Any typed validity predicate which retains these actual sources and
excludes zero fails the closed-validity premise at THIS product interface. -/
theorem retained_source_validity_not_closed
    (Valid : (Nat → ℝ) → Prop)
    (hSource : ∀j,Valid (paddedRoute j true)) (hZero : ¬Valid 0) :
    ¬IsClosed {f | Valid f} := by
  intro hclosed
  have hlim : Tendsto (paddedRoute · true) atTop (𝓝 (0 : Nat → ℝ)) := by
    simpa [history,ell,limitChart] using actual_full_limit Process.plus
  exact hZero (hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hSource))

end SixBirdsBH.Singularity.Completion.Validity
