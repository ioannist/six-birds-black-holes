import SixBirdsBH.Replica.Gravitational.WallEndpointDominant

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
variable {W : Type*} [MeasurableSpace W]

/-- Real integral presentation of z K_(2 i k)(z) for k²=u. -/
def besselA (u z : ℝ) := ∫ t in Ioi 0, segment u z t

theorem measurable_param (μ : Measure ℝ) [SFinite μ] (f : W → ℝ → ℝ)
    (hf : Measurable (fun p : W × ℝ => f p.1 p.2)) :
    Measurable (fun w => ∫ t, f w t ∂μ) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

@[fun_prop] theorem evenPhase_meas {f g : W → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w => evenPhase (f w) (g w)) := by
  unfold evenPhase
  exact Measurable.ite (measurableSet_le measurable_const hf)
    (Real.continuous_cos.measurable.comp ((measurable_const.mul hf.sqrt).mul hg))
    (Real.continuous_cosh.measurable.comp ((measurable_const.mul hf.neg.sqrt).mul hg))

@[fun_prop] theorem segment_meas {f g h : W → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun w => segment (f w) (g w) (h w)) := by
  exact (hg.mul (Real.continuous_exp.measurable.comp
    (hg.mul (Real.continuous_cosh.measurable.comp hh)).neg)).mul (evenPhase_meas hf hh)

@[fun_prop] theorem besselA_meas {f g : W → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w => besselA (f w) (g w)) :=
  measurable_param (volume.restrict (Ioi 0)) (fun w t => segment (f w) (g w) t)
    (segment_meas (hf.comp measurable_fst) (hg.comp measurable_fst) measurable_snd)

theorem segment_integrable (hu : -(9/64) ≤ u) (hz : 0 < z) :
    IntegrableOn (segment u z) (Ioi 0) := by
  refine (dominator_integral hz).1.mono'
    (segment_meas measurable_const measurable_const measurable_id).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => segment_size hu hz (le_of_lt ht)

theorem besselA_size (hu : -(9/64) ≤ u) (hz : 0 < z) : |besselA u z| ≤ 1 := by
  rw [besselA,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (dominator_integral hz).1
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
      segment_size hu hz (le_of_lt ht))).trans_eq (dominator_integral hz).2

#print axioms besselA
#print axioms measurable_param
#print axioms evenPhase_meas
#print axioms segment_meas
#print axioms besselA_meas
#print axioms segment_integrable
#print axioms besselA_size
end SixBirdsBH.Replica.Gravitational.WallInverse
