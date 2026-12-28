import SixBirdsBH.Singularity.JordanFormationBand

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

/-- Extend the speed with constant values outside the chart, then
integrate. This never changes the ray on the physical calendar. -/
theorem extend_speed {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt u (v t) t) (hv : ContinuousOn v (Icc a b)) :
    ∃ U : ℝ → ℝ, Differentiable ℝ U ∧ EqOn U u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt U (v t) t := by
  let f (t : ℝ) := v (projIcc a b hab t)
  have hc : Continuous f := hv.comp_continuous continuous_projIcc.subtype_val
    fun t => (projIcc a b hab t).property
  have he (t : ℝ) (ht : t ∈ Icc a b) : f t = v t := by
    simp [f,projIcc_of_mem hab ht]
  let F (t : ℝ) := (∫ x in a..t, f x) + u a
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _
  refine ⟨F,fun t => (hd t).differentiableAt,?_,fun t ht => he t ht ▸ hd t⟩
  intro t ht
  have hm : ∀ s ∈ uIcc a t, HasDerivAt u (f s) s := by
    rw [uIcc_of_le ht.1]
    intro s hs
    have hh := (Icc_subset_Icc_right ht.2) hs
    rw [he _ hh]
    exact h _ hh
  unfold F
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hm (hc.intervalIntegrable a t),sub_add_cancel]

#print axioms extend_speed
end SixBirdsBH.Singularity.Formation
