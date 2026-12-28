import SixBirdsBH.Replica.Gravitational.WallMehlerUniform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : ℝ → Plane → V} {R : ℝ} {a : ℕ → ℝ} {n : ℕ}

variable (h : LocalSeries R P) (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hs : Summable a)
  (hc : ContDiff ℝ (n+1 : ℕ) (Function.uncurry P))

variable [CompleteSpace V]

include h ha hs hc

theorem LocalSeries.converges (z : Plane) : Summable fun i => P (a i) z := by
  obtain ⟨B,hb,hp⟩ := h.bound (hc.of_le (by exact_mod_cast n.succ_pos))
  exact .of_norm_bounded (hs.mul_left B) fun i => hp _ (ha i) z

theorem LocalSeries.smooth : ContDiff ℝ n (fun z => ∑' i, P (a i) z) := by
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    obtain ⟨B,hb,hp⟩ := h.bound (hc.of_le (by norm_num))
    exact continuous_tsum (fun i => hc.continuous.comp (continuous_const.prodMk continuous_id))
      (hs.mul_left B) (fun i z => hp _ (ha i) z)
  | succ n ih =>
    have hu := section_regular hc
    obtain ⟨B,hb,hp⟩ := h.deriv.bound (hu.of_le (by exact_mod_cast n.succ_pos))
    have hj (i : ℕ) : Differentiable ℝ (P (a i)) :=
      (hc.differentiable (by simp)).comp
        (differentiable_const (a i) |>.prodMk differentiable_id)
    have hd := hasFDerivAt_tsum (f := fun i z => P (a i) z)
      (f' := fun i => sectionD P (a i)) (hs.mul_left B)
      (fun i z => (hj i z).hasFDerivAt) (fun i z => hp _ (ha i) z)
      (h.converges ha hs hc 0)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hd z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun z => ∑' i, P (a i) z) =
      fun z => ∑' i, sectionD P (a i) z from funext fun z => (hd z).fderiv]
    exact ih h.deriv hu

#print axioms LocalSeries.converges
#print axioms LocalSeries.smooth
end SixBirdsBH.Replica.Gravitational.WallInverse
