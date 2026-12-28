import SixBirdsBH.Replica.Gravitational.WallGaussianMoments

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open ProbabilityTheory
open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {D r u p q z : ℝ} {v : ℝ≥0} {X : W → ℝ}

variable (h : PairMarginal μ D r u p v X)

variable {Y : W → ℝ} {a : ℝ≥0} {s : ℝ}
  (k : PairMarginal μ D r s q a Y)

omit [IsProbabilityMeasure μ] in
theorem compare_field {f g b : W → ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (hb : Integrable b μ) (hc : ∀ w, |f w - g w| ≤ b w) :
    Integrable f μ ∧ |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤ ∫ w, b w ∂μ := by
  have ht : Integrable (fun w => f w - g w) μ := by
    refine hb.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) ?_
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hc w
  have hi : Integrable f μ := by
    simpa only [Pi.add_def,sub_add_cancel] using ht.add hg
  refine ⟨hi,?_⟩
  rw [← integral_sub hi hg,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hb (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hc w)

include h

omit [IsProbabilityMeasure μ] in
theorem PairMarginal.field_measurable : Measurable (squareField D u p v X) := by
  have := h.meas
  unfold squareField
  fun_prop

theorem PairMarginal.single_mean :
    Integrable (squareField D u p v X) μ ∧
    |(∫ w, squareField D u p v X w ∂μ) - (1+2*u)| ≤ 100*r^2 := by
  have t := compare_field h.field_measurable
    ((integrable_const 1).add h.linear_integrable) (h.ticket_integrable.const_mul 20)
    h.residual
  refine ⟨t.1,?_⟩
  have ht := t.2
  simp only [Pi.add_def,integral_add (integrable_const _) h.linear_integrable,
    integral_const,probReal_univ,one_smul,h.centering,integral_const_mul] at ht
  exact ht.trans (by linarith [h.price])

include k in
theorem PairMarginal.double_mean :
    Integrable (fun w => squareField D u p v X w * squareField D s q a Y w) μ ∧
    |(∫ w, squareField D u p v X w * squareField D s q a Y w ∂μ) -
      (1+2*u+2*s)| ≤ 8700*r^2 := by
  have hi := (integrable_const 1).add h.linear_integrable
  have t := compare_field (h.field_measurable.mul k.field_measurable)
    (hi.add k.linear_integrable)
    ((h.ticket_integrable.add k.ticket_integrable).const_mul 870) (h.joint k)
  refine ⟨t.1,?_⟩
  have ht := t.2
  change |(∫ w, squareField D u p v X w * squareField D s q a Y w ∂μ) -
    ∫ w, 1 + linearField D u X w + linearField D s Y w ∂μ| ≤
    ∫ w, 870*(ticket r D X w + ticket r D Y w) ∂μ at ht
  rw [integral_add (f := fun w => 1 + linearField D u X w) hi k.linear_integrable,
    integral_add (integrable_const _) h.linear_integrable,integral_const,probReal_univ,
    one_smul,h.centering,k.centering,integral_const_mul,
    integral_add h.ticket_integrable k.ticket_integrable] at ht
  exact ht.trans (by linarith [h.price,k.price])

#print axioms compare_field
#print axioms PairMarginal.field_measurable
#print axioms PairMarginal.single_mean
#print axioms PairMarginal.double_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
