import SixBirdsBH.Replica.Gravitational.WallWidthMass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

theorem power_width (ht : 0 ≤ t) (hc : 0 < c) (hJ : 0 < J)
    (h : c*(t*√t) ≤ J⁻¹) : t ≤ (c⁻¹)^(2/3:ℝ) * J^((-2:ℝ)/3) := by
  have hh : t*√t ≤ c⁻¹ * J⁻¹ := (le_inv_mul_iff₀ hc).mpr h
  have he : (t*√t)^(2/3:ℝ) = t := by
    rcases ht.eq_or_lt with h0|h0
    · simp [←h0,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    · rw [Real.sqrt_eq_rpow]
      rw [show t*t^(1/2:ℝ) = t^(1+1/2:ℝ) by rw [Real.rpow_add h0,Real.rpow_one],
        ←Real.rpow_mul ht,show (1+1/2:ℝ)*(2/3) = 1 by norm_num,rpow_one]
  have hw := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 2/3)
  rw [he,Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hJ.le,
    ←Real.rpow_neg hJ.le,←neg_div] at hw
  exact hw

include hl hm hf hx hy

theorem inverse_width (hJ : 0 < J)
    (h : |cumulative lam y - cumulative lam x| ≤ J⁻¹) :
    |y-x| ≤ ((lowerScale lam m)⁻¹)^(2/3:ℝ) * J^((-2:ℝ)/3) := by
  have he := lowerScale_pos hl hm
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact power_width (sub_nonneg.mpr hxy) he hJ
      ((quantile_mass hl hm hf hx hy hxy).trans (le_trans (le_abs_self _) h))
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [abs_sub_comm] at h
    exact power_width (sub_nonneg.mpr hyx) he hJ
      ((quantile_mass hl hm hf hy hx hyx).trans (le_trans (le_abs_self _) h))

#print axioms power_width
#print axioms inverse_width
end SixBirdsBH.Replica.Gravitational.WallInverse
