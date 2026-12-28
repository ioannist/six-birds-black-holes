import SixBirdsBH.Replica.Gravitational.WallWindMotion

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

include hl h hx hy

theorem WindControl.series (hD : 2 ≤ D) :
    HasSum (fun n => ∫ X, windTerm lam R x y n X ∂law lam D)
      (∫ X, ∑' n, windTerm lam R x y n X ∂law lam D) := by
  haveI := probability hl hD
  exact hasSum_integral_of_dominated_convergence
    (fun n (_ : Fin D → ℝ) => P n * threshold lam D n)
    (fun n => (continuous_const.mul (clip_cont n lam D)).aestronglyMeasurable)
    (fun n => Eventually.of_forall (h.term_cost hl hx hy n))
    (Eventually.of_forall fun _ => h.threshold_sum D)
    (integrable_const _) (Eventually.of_forall fun X => (h.converges hl hx hy X).hasSum)

theorem WindControl.mean (hD : 2 ≤ D) :
    |∫ X, wind lam R X x y ∂law lam D| ≤
      (D:ℝ)⁻¹ * (latentBill hl D * windPrice lam P) := by
  have he := h.series hl hx hy hD
  unfold wind windPrice
  rw [integral_const_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←he.tsum_eq,←Real.norm_eq_abs,←tsum_mul_left]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans
    (he.summable.norm.tsum_le_tsum ?_ (h.prices.mul_left _))
  intro n
  unfold windTerm
  rw [integral_const_mul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul ((h.bound n).size x hx y hy) (clip_mean hl n hD)
    (abs_nonneg _) (h.bound n).nn).trans_eq (by unfold level;ring)

#print axioms WindControl.series
#print axioms WindControl.mean
end SixBirdsBH.Replica.Gravitational.WallInverse
