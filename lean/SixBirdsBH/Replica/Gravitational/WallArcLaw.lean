import SixBirdsBH.Replica.Gravitational.BohrBeyPotential

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

def arc (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal π)⁻¹ • (volume.restrict (Ioc (0 : ℝ) π)).map (fun θ => a * cos θ)

instance (a : ℝ) : IsProbabilityMeasure (arc a) := by
  constructor
  rw [arc,Measure.smul_apply,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul,
    ENNReal.inv_mul_cancel (by exact ne_of_gt (ENNReal.ofReal_pos.mpr pi_pos))
      ENNReal.ofReal_ne_top]

theorem arc_eval (a : ℝ) (hf : Continuous f) :
    (∫ x, f x ∂arc a) = π⁻¹ * ∫ θ in (0:ℝ)..π, f (a*cos θ) := by
  rw [arc,integral_smul_measure,integral_map (by fun_prop) hf.aestronglyMeasurable,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,smul_eq_mul,
    intervalIntegral.integral_of_le pi_pos.le]

theorem arc_ae (a : ℝ) : ∀ᵐ x ∂arc a, |x| ≤ |a| := by
  unfold arc
  apply ae_smul_measure
  rw [ae_map_iff (by fun_prop) (by exact measurableSet_le (by fun_prop) measurable_const)]
  exact ae_of_all _ fun θ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

def W (a x : ℝ) := a^2 - x^2

/-- Smooth angular integration by parts. The boundary term vanishes
at each endpoint before any random matrix limit. -/
theorem arc_stein (a : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    ∫ x, (W a x * f' x - x * f x) ∂arc a = 0 := by
  have ht : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hp (θ : ℝ) :
      HasDerivAt (fun z => -(a*sin z)*f (a*cos z))
        (W a (a*cos θ) * f' (a*cos θ) - a*cos θ * f (a*cos θ)) θ := by
    convert (((hasDerivAt_sin θ).const_mul a).neg.mul
      ((hf _).comp θ ((hasDerivAt_cos θ).const_mul a))) using 1
    simp only [W,Function.comp_apply,Pi.neg_apply]
    linear_combination -(a^2*f' (a*cos θ)) * Real.sin_sq_add_cos_sq θ
  rw [arc_eval a (by unfold W; fun_prop)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hp θ)
    (Continuous.intervalIntegrable (by unfold W; fun_prop) _ _)]
  simp

#print axioms arc
#print axioms arc_eval
#print axioms arc_ae
#print axioms W
#print axioms arc_stein
end SixBirdsBH.Replica.Gravitational.WallInverse
