import SixBirdsBH.Replica.Gravitational.WallLatentCenter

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


def latentBill (D : ℕ) := (D:ℝ)^(15/8:ℝ)*secondCost hl D

theorem latent_nn : 0 ≤ latentBill hl D := mul_nonneg (by positivity) (cost_nn hl)

theorem clip_mean (hD : 2 ≤ D) :
    |∫ X, clipped lam m X ∂law lam D| ≤
      latentBill hl D * ((m+1:ℝ)^2*bohrWardModeClipPrice lam m) := by
  haveI := probability hl hD
  have hd : (0:ℝ) < D := by
    have : 0 < D := by omega
    positivity
  have hp := clip_price_pos hl m
  have he (X : Fin D → ℝ) : clipped lam m X =
      bohrScalarModeClip (threshold lam D m)
        (traceGap hl X m - ∫ Y, traceGap hl Y m ∂law lam D) := by
    unfold clipped
    rw [gap_center hl m hD]
  have hi := wall_int hl hD (gap_cont hl m D)
  have hj := wall_int hl hD ((gap_cont hl m D).pow 2)
  have ha : (D:ℝ)^(1/8:ℝ) * bohrWardModeClipPrice lam m ≤ threshold lam D m :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by simp))) hp.le
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)^(1/8:ℝ)*bohrWardModeClipPrice lam m by positivity)
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  simp_rw [he]
  refine (clip_center hi hj (by unfold threshold;positivity)).trans
    ((gap_square hl m hD).trans ?_)
  refine le_trans (b := ((D:ℝ)*bohrWardModeClipPrice lam m)^2*secondCost hl D*(m+1:ℝ)^2)
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (cost_nn hl))
      (one_le_pow₀ (by simp))) ?_
  have hw : (D:ℝ)^(1/8:ℝ)*(D:ℝ)^(15/8:ℝ) = (D:ℝ)^2 := by
    rw [←rpow_add hd,show (1/8:ℝ)+15/8 = (2:ℕ) by norm_num,rpow_natCast]
  unfold latentBill
  apply le_of_eq
  linear_combination - (bohrWardModeClipPrice lam m)^2 * secondCost hl D * (m+1:ℝ)^2 * hw

#print axioms latentBill
#print axioms latent_nn
#print axioms clip_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
