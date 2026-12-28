import SixBirdsBH.Replica.Gravitational.WallWindEnvelope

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

def windPrice (lam : ℝ) (P : ℕ → ℝ) := ∑' n, P n * level lam n

include hl h

theorem WindControl.pos : 0 ≤ windPrice lam P :=
  tsum_nonneg fun n => mul_nonneg (h.bound n).nn (level_pos n hl).le

omit hl in
theorem WindControl.threshold_sum (d : ℕ) :
    Summable (fun n => P n * threshold lam d n) := by
  convert h.prices.mul_left ((d:ℝ)^(1/8:ℝ)) using 1
  funext n
  unfold threshold level
  ring

omit hl h in
theorem wind_scale (d : ℕ) :
    (d:ℝ)⁻¹ * ∑' n, P n * threshold lam d n = grain d (windPrice lam P) := by
  have he (n : ℕ) : P n * threshold lam d n =
      (d:ℝ)^(1/8:ℝ) * (P n*level lam n) := by unfold threshold level;ring
  simp_rw [he,tsum_mul_left,grain,bohrLatentScale,windPrice]
  ring

include hx hy

theorem WindControl.term_cost (n : ℕ) (X : Fin D → ℝ) :
    ‖windTerm lam R x y n X‖ ≤ P n * threshold lam D n := by
  rw [Real.norm_eq_abs,windTerm,abs_mul]
  exact mul_le_mul ((h.bound n).size x hx y hy) (clip_bound hl n)
    (abs_nonneg _) (h.bound n).nn

theorem WindControl.converges (X : Fin D → ℝ) :
    Summable (fun n => windTerm lam R x y n X) :=
  Summable.of_norm_bounded (h.threshold_sum D) fun n => h.term_cost hl hx hy n X

theorem WindControl.size (X : Fin D → ℝ) :
    |wind lam R X x y| ≤ grain D (windPrice lam P) := by
  rw [wind,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹),
    ←wind_scale (lam := lam) (P := P) D,←Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm (h.converges hl hx hy X).norm).trans
      ((h.converges hl hx hy X).norm.tsum_le_tsum (fun n => h.term_cost hl hx hy n X)
        (h.threshold_sum D))) (by positivity)

#print axioms windPrice
#print axioms WindControl.pos
#print axioms WindControl.threshold_sum
#print axioms wind_scale
#print axioms WindControl.term_cost
#print axioms WindControl.converges
#print axioms WindControl.size
end SixBirdsBH.Replica.Gravitational.WallInverse
