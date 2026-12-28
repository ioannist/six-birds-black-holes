import SixBirdsBH.Replica.CanonicalQBankScan
import SixBirdsBH.Replica.CanonicalQMehlerEigen
import Mathlib.Algebra.Ring.GeomSum

/-! The Jacobi recurrence of the physical one-bank coordinate and its
vacuum moments on the same q-Hermite probability carrier. -/
noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalQBankCoordinate {T : ℝ} (lam : ℝ) (θ : AddCircle T) : ℂ :=
  canonicalCircleQPosition θ/(Real.sqrt (1-canonicalHeatQ lam) : ℂ)

def canonicalQScaledHermite {T : ℝ} (lam : ℝ) (n : ℕ) (θ : AddCircle T) : ℂ :=
  canonicalCircleQHermite lam n θ/(Real.sqrt (1-canonicalHeatQ lam) : ℂ)^n

private theorem q_bank_scale_pos (lam : ℝ) (hlam : 0 < lam) : 0 < Real.sqrt (1-canonicalHeatQ lam) :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem canonical_q_bank_coordinate_norm {T : ℝ} (lam : ℝ) (hlam : 0 < lam) (θ : AddCircle T) :
    ‖canonicalQBankCoordinate lam θ‖ ≤ 2/Real.sqrt (1-canonicalHeatQ lam) := by
  have h := norm_add_le (fourier 1 θ) (fourier (-1) θ)
  have hn (j : ℤ) : ‖fourier j θ‖ = 1 := Circle.norm_coe _
  simp only [hn] at h
  simpa only [canonicalQBankCoordinate,canonicalCircleQPosition,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (q_bank_scale_pos lam hlam),show (2 : ℝ) = 1+1 by norm_num] using
    div_le_div_of_nonneg_right h (q_bank_scale_pos lam hlam).le

theorem canonical_q_scaled_hermite_zero {T : ℝ} (lam : ℝ) (θ : AddCircle T) :
    canonicalQScaledHermite lam 0 θ = 1 := by
  simp [canonicalQScaledHermite,canonical_q_hermite_circle_zero]

theorem canonical_q_scaled_hermite_recurrence {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (θ : AddCircle T) (n : ℕ) :
    canonicalQBankCoordinate lam θ*canonicalQScaledHermite lam n θ =
      canonicalQBankStep (canonicalHeatQ lam : ℂ) (fun h => canonicalQScaledHermite lam h θ) n := by
  let a := (canonicalHeatQ lam : ℂ)
  let D := (Real.sqrt (1-canonicalHeatQ lam) : ℂ)
  let H (h : ℕ) := canonicalCircleQHermite lam h θ
  let X := canonicalCircleQPosition θ
  have hD₀ : D ≠ 0 := by
    change (Real.sqrt (1-canonicalHeatQ lam) : ℂ) ≠ 0
    exact_mod_cast (q_bank_scale_pos lam hlam).ne'
  have hD : D^2 = 1-a := by
    unfold D a
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : -lam ≤ 0)))
  cases n with
  | zero =>
    simp [canonicalQBankStep,canonicalQBankCoordinate,canonicalQScaledHermite,
      canonical_q_hermite_circle_zero,canonical_q_hermite_circle_one lam hlam]
  | succ n =>
    have hG := geom_sum_mul_neg a (n+1)
    rw [← hD] at hG
    have hH : X*H (n+1) = H (n+2)+(1-a^(n+1))*H n :=
      canonical_q_hermite_circle_recurrence lam hlam θ n
    change (X/D)*(H (n+1)/D^(n+1)) = H (n+2)/D^(n+2)+(∑ j ∈ range (n+1), a^j)*(H n/D^(n+1-1))
    rw [← hG] at hH
    rw [show n+1-1=n by omega,pow_add D n 1,pow_one,pow_add D n 2]
    field_simp [hD₀]
    rw [hH]
    ring

theorem canonical_q_bank_coordinate_continuous {T : ℝ} (lam : ℝ) :
    Continuous (canonicalQBankCoordinate (T := T) lam) :=
  ((fourier 1).continuous.add (fourier (-1)).continuous).div_const _

theorem canonical_q_scaled_hermite_continuous {T : ℝ} (lam : ℝ) (n : ℕ) :
    Continuous (canonicalQScaledHermite (T := T) lam n) := by
  unfold canonicalQScaledHermite canonicalCircleQHermite
  exact (continuous_finset_sum _ (fun j _ => continuous_const.mul (fourier _).continuous)).div_const _

private theorem q_scaled_hermite_mean {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * canonicalQScaledHermite lam n θ ∂haarAddCircle) =
      if n=0 then 1 else 0 := by
  unfold canonicalQScaledHermite
  simp_rw [← mul_div_assoc]
  rw [integral_div,canonical_q_hermite_circle_mean lam hlam n]
  split_ifs with h
  · simp [h]
  · exact zero_div _

private theorem q_bank_lift_step {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam)
    (f : AddCircle T → ℂ) (hf : Continuous f) (n : ℕ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * canonicalQScaledHermite lam n θ *
      (canonicalQBankCoordinate lam θ*f θ) ∂haarAddCircle) =
      canonicalQBankStep (canonicalHeatQ lam : ℂ)
        (fun h => ∫ θ : AddCircle T, canonicalQCircleWeight lam θ*canonicalQScaledHermite lam h θ*f θ ∂haarAddCircle) n := by
  let W := canonicalQCircleWeight (T := T) lam
  let H := canonicalQScaledHermite (T := T) lam
  let A := canonicalQBankCoordinate (T := T) lam
  let g (h : ℕ) (θ : AddCircle T) := W θ*H h θ*f θ
  let C := ∑ j ∈ range n, (canonicalHeatQ lam : ℂ)^j
  have hInt (h : ℕ) : Integrable (g h) haarAddCircle := by
    have hcont : Continuous (g h) :=
      ((canonical_q_circle_weight_continuous lam hlam).mul (canonical_q_scaled_hermite_continuous lam h)).mul hf
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ θ, W θ*H n θ*(A θ*f θ) ∂haarAddCircle) =
    (∫ θ, g (n+1) θ ∂haarAddCircle) + C*(∫ θ, g (n-1) θ ∂haarAddCircle)
  rw [← integral_const_mul,← integral_add (hInt _) ((hInt _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [show W θ*H n θ*(A θ*f θ) = W θ*(A θ*H n θ)*f θ by ring]
  have h := canonical_q_scaled_hermite_recurrence lam hlam θ n
  change A θ*H n θ = H (n+1) θ+C*H (n-1) θ at h
  rw [h]
  unfold g
  ring

/-- Every fixed vacuum moment equals the one-colour Wick height
transfer on the literal finite-q spectral weight. -/
theorem canonical_q_bank_tail_spectral {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (n h : ℕ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * canonicalQScaledHermite lam h θ *
      (canonicalQBankCoordinate lam θ)^n ∂haarAddCircle) = canonicalQBankTail (canonicalHeatQ lam : ℂ) n h := by
  induction n generalizing h with
  | zero => simpa [canonicalQBankTail] using q_scaled_hermite_mean (T := T) lam hlam h
  | succ n ih =>
    simp_rw [pow_succ']
    rw [q_bank_lift_step lam hlam _ ((canonical_q_bank_coordinate_continuous lam).pow n)]
    have ht : canonicalQBankTail (canonicalHeatQ lam : ℂ) (n+1) =
        canonicalQBankStep (canonicalHeatQ lam : ℂ) (canonicalQBankTail (canonicalHeatQ lam : ℂ) n) := by
      unfold canonicalQBankTail
      rw [Function.iterate_succ_apply']
    rw [ht,funext ih]

#print axioms canonical_q_bank_coordinate_norm
#print axioms canonical_q_scaled_hermite_recurrence
#print axioms canonical_q_bank_tail_spectral

end SixBirdsBH.Replica
