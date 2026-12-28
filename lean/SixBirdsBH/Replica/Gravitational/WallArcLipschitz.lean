import SixBirdsBH.Replica.Gravitational.WallArcDouble

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {b K : ℝ}

theorem line_mem (hx : |x| ≤ b) (hy : |y| ≤ b) (ht : t ∈ Ioc 0 1) :
    |line x y t| ≤ b :=
  abs_le.mpr ((convex_Icc (𝕜 := ℝ) (-b) b) (abs_le.mp hx) (abs_le.mp hy)
    (sub_nonneg.mpr ht.2) ht.1.le (by ring))

theorem lip_diff (hf : ∀ x, HasDerivAt f (f' x) x)
    (hk : ∀ x, |x| ≤ b → |f' x| ≤ K) : Lip b K f := by
  intro x hx y hy
  exact (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (fun z _ => (hf z).hasDerivWithinAt)
    (fun z hz => hk z (abs_le.mpr hz)) (abs_le.mp hy) (abs_le.mp hx)

theorem lip_of_smooth (b : ℝ) (hf : ContDiff ℝ 1 f) : ∃ K : ℝ, 0 ≤ K ∧ Lip b K f := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  exact ⟨max K 0,le_max_right _ _,lip_diff (fun x =>
    (hf.differentiable one_ne_zero x).hasDerivAt) (fun x hx =>
      (hK x (abs_le.mp hx)).trans (le_max_left _ _))⟩

theorem mean_lip {p : ℝ → ℝ} (hp : Continuous p) (hw : ∀ t ∈ Ioc 0 1, |p t| ≤ 1)
    (hf : Continuous f) (hk : 0 ≤ K) (h : Lip b K f) (z : ℝ) (hz : |z| ≤ b) :
    Lip b K (mean p f z) := by
  intro x hx y hy
  have hi (u : ℝ) : Integrable (fun t => p t*f (line z u t)) seg :=
    on_seg.int (by unfold line;fun_prop)
  rw [mean,mean,←integral_sub (hi x) (hi y),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := K*|x-y|) ?_).trans_eq (by rw [probReal_univ,mul_one])
  filter_upwards [show ∀ᵐ t ∂seg, t ∈ Ioc 0 1 from ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hw t ht)).trans
    ((h _ (line_mem hz hx ht) _ (line_mem hz hy ht)).trans
      (mul_le_mul_of_nonneg_left ?_ hk))
  rw [show line z x t - line z y t = t*(x-y) by unfold line;ring,
    abs_mul,abs_of_pos ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

#print axioms line_mem
#print axioms lip_diff
#print axioms lip_of_smooth
#print axioms mean_lip
end SixBirdsBH.Replica.Gravitational.WallInverse
