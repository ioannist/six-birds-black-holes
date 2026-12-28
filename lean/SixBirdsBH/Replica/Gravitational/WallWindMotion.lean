import SixBirdsBH.Replica.Gravitational.WallWindMode

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

variable {P : ℕ → ℝ} (h : WindControl lam b R P)
  (hx : |x| ≤ b) (hy : |y| ≤ b)

include hl h

theorem WindControl.spatial (X : Fin D → ℝ) :
    PairLip b (grain D (windPrice lam P)) (wind lam R X) := by
  have hp := h.pos hl
  refine ⟨by unfold grain bohrLatentScale;positivity,fun _ ha _ hb => h.size hl ha hb X,?_⟩
  intro x hx y hy x' hx' y' hy'
  have t := h.converges hl hx hy X
  have s := h.converges hl hx' hy' X
  rw [wind,wind,←mul_sub,← t.tsum_sub s,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹),
    ←wind_scale (lam := lam) (P := P) D,mul_assoc,←tsum_mul_right,←Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_tsum_le_tsum_norm (t.sub s).norm).trans
    ((t.sub s).norm.tsum_le_tsum ?_ ((h.threshold_sum D).mul_right _))
  intro n
  simp only [Real.norm_eq_abs,windTerm]
  rw [←sub_mul,abs_mul]
  have ht := (h.bound n).nn
  refine (mul_le_mul ((h.bound n).move x hx y hy x' hx' y' hy')
    (clip_bound hl n) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

omit hl in
theorem WindControl.measurable (d : ℕ) {f g : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun X => wind lam R X (f X) (g X)) := by
  apply Measurable.const_mul
  refine countable_measurable_sum (fun n X => windTerm lam R (f X) (g X) n X) (fun n => ?_)
  exact ((h.meas n).comp (hf.prodMk hg)).mul (clip_cont n lam d).measurable

#print axioms WindControl.spatial
#print axioms WindControl.measurable
end SixBirdsBH.Replica.Gravitational.WallInverse
