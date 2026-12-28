import SixBirdsBH.Replica.Gravitational.WallRampReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

abbrev Plane := ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : ℝ → Plane → V} {R : ℝ} {a : ℕ → ℝ} {n : ℕ}

structure LocalSeries (R : ℝ) (P : ℝ → Plane → V) : Prop where
  center : ∀ z, P 0 z = 0
  cut : ∀ u z, R < ‖z‖ → P u z = 0

def sectionD (P : ℝ → Plane → V) (u : ℝ) := fderiv ℝ (P u)

theorem LocalSeries.deriv (h : LocalSeries R P) : LocalSeries R (sectionD P) := by
  constructor
  · intro z
    rw [sectionD,show P 0 = Function.const Plane 0 from funext h.center,fderiv_const];rfl
  · intro u z hz
    have hu : P u =ᶠ[𝓝 z] Function.const Plane 0 := by
      filter_upwards [(continuous_norm.continuousAt (x := z)).eventually (lt_mem_nhds hz)]
        with y hy
      exact h.cut u y hy
    rw [sectionD,hu.fderiv_eq,fderiv_const];rfl

theorem section_regular (h : ContDiff ℝ (n+1 : ℕ) (Function.uncurry P)) :
    ContDiff ℝ n (Function.uncurry (sectionD P)) := by
  rw [Nat.cast_succ] at h
  have hc : ContDiff ℝ ((n : WithTop ℕ∞)+1)
      (Function.uncurry (fun u : ℝ × Plane => P u.1)) :=
    h.comp (show ContDiff ℝ _ (fun z : (ℝ × Plane) × Plane => (z.1.1,z.2)) by fun_prop)
  exact hc.fderiv contDiff_snd le_rfl

theorem LocalSeries.bound (h : LocalSeries R P)
    (hc : ContDiff ℝ 1 (Function.uncurry P)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ z, ‖P u z‖ ≤ B*u := by
  let S := (Icc (0:ℝ) 1) ×ˢ Metric.closedBall (0:Plane) R
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (hc.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun u hu z => ?_⟩
  rcases le_or_gt ‖z‖ R with hz|hz
  · have hm : z ∈ Metric.closedBall (0:Plane) R := by simpa using hz
    have hf := he.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable one_ne_zero x)
      (fun x hx => (hB x hx).trans (le_max_left B 0))
      (show ((0:ℝ),z) ∈ S from ⟨left_mem_Icc.mpr zero_le_one,hm⟩)
      (show (u,z) ∈ S from ⟨hu,hm⟩)
    simpa [Function.uncurry,h.center,Prod.norm_def,Real.norm_of_nonneg hu.1,
      max_eq_left hu.1] using hf
  · rw [h.cut _ _ hz,norm_zero]
    exact mul_nonneg (le_max_right _ _) hu.1

#print axioms Plane
#print axioms LocalSeries
#print axioms sectionD
#print axioms LocalSeries.deriv
#print axioms section_regular
#print axioms LocalSeries.bound
end SixBirdsBH.Replica.Gravitational.WallInverse
