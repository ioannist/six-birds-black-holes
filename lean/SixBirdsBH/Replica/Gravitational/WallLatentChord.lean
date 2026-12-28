import SixBirdsBH.Replica.Gravitational.WallLatentSpatial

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))


include hr in
theorem slope_near (hx : |x| ≤ b) (hz : |z| ≤ b) :
    |chord f x z - deriv f x| ≤ K * |z-x| := by
  have he := mean_lip (p := fun _ => 1) continuous_const (fun t _ => by simp)
    hr.cont hr.nn hr.lip x hx z hz x hx
  have hh (t : ℝ) : mean (fun _ => 1) (deriv f) x t = chord f x t := by simp [mean,chord]
  rwa [hh,hh,chord_diag] at he

include hf hr in
theorem point_shift (hx : |x| ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b)
    {r u w : ℝ} (hn : 0 ≤ r) (ha : |z-x| ≤ 2*r) (hu : |u| ≤ r)
    (hc : |z-x-u| ≤ r^2) (hw : |u-w| ≤ r*|x-y|) :
    |f z - f x - deriv f y*w| ≤ 6*K*(r^2 + |x-y|^2) := by
  have hk := hr.nn
  have he : f z - f x - deriv f y*w =
      ((z-x)*(chord f x z-deriv f x) + (z-x-u)*deriv f x) +
      (u*(deriv f x-deriv f y) + (u-w)*deriv f y) := by
    rw [←chord_mul (first hf) z x,chord_symm (first hf) z x]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  have h₁ := (slope_near hr hx hz).trans (mul_le_mul_of_nonneg_left ha hk)
  refine (add_le_add (add_le_add (mul_le_mul ha h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul hc (hr.size _ hx) (abs_nonneg _) (sq_nonneg _)))
    (add_le_add (mul_le_mul hu (hr.lip x hx y hy) (abs_nonneg _) hn)
    (mul_le_mul hw (hr.size _ hy) (abs_nonneg _) (by positivity)))).trans ?_
  nlinarith [mul_nonneg hk (sq_nonneg (r-|x-y|)),mul_nonneg hk (sq_nonneg |x-y|)]

#print axioms slope_near
#print axioms point_shift
end SixBirdsBH.Replica.Gravitational.WallInverse
