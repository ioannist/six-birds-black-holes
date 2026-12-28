import SixBirdsBH.Limits.OptimizedBudget.OriginalTails
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The scalar bridge from an earned logarithmic mean rate to the actual
finite optimized-budget inequalities. No profile or probability limit is
assumed by these estimates. The subsequent volume-rate consumer must earn
the logarithmic mean hypothesis from the physical size/time regime. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

def volumeMean (N t z b : ℕ) : ℝ :=
  (2 : ℝ)^z * (volume N t b : ℝ) / ((4 : ℝ)^N-1)

theorem volumeMean_eq_nat (N t z b : ℕ) :
    volumeMean N t z b = ((2^z : ℕ) : ℝ)*(volume N t b : ℝ)/
      ((4^N-1 : ℕ) : ℝ) := by
  unfold volumeMean
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

/-- A negative normalized logarithmic mean forces the mean itself to zero. -/
theorem mean_zero_of_negative_log_rate (N : ℕ→ℕ) (mu : ℕ→ℝ) (gamma : ℝ)
    (hN : Tendsto N atTop atTop) (hmu : ∀j,0 < mu j)
    (hr : Tendsto (fun j=>Real.log (mu j)/(N j : ℝ)) atTop (𝓝 gamma))
    (hg : gamma<0) : Tendsto mu atTop (𝓝 0) := by
  have hn : Tendsto (fun j=>(N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hl : Tendsto (fun j=>Real.log (mu j)) atTop atBot := by
    apply (hn.atTop_mul_neg hg hr).congr'
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hz : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    field_simp
  exact (Real.tendsto_exp_atBot.comp hl).congr (fun j=>Real.exp_log (hmu j))

/-- A positive normalized logarithmic mean forces the mean to infinity. -/
theorem mean_top_of_positive_log_rate (N : ℕ→ℕ) (mu : ℕ→ℝ) (gamma : ℝ)
    (hN : Tendsto N atTop atTop) (hmu : ∀j,0 < mu j)
    (hr : Tendsto (fun j=>Real.log (mu j)/(N j : ℝ)) atTop (𝓝 gamma))
    (hg : 0<gamma) : Tendsto mu atTop atTop := by
  have hn : Tendsto (fun j=>(N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hl : Tendsto (fun j=>Real.log (mu j)) atTop atTop := by
    apply (hn.atTop_mul_pos hg hr).congr'
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hz : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    field_simp
  exact (Real.tendsto_exp_atTop.comp hl).congr (fun j=>Real.exp_log (hmu j))

/-- The exact dimension correction in the original second-moment tail
vanishes for every growing physical size sequence. -/
theorem finite_size_error_limit (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j=>3/((4 : ℝ)^(N j)-4)) atTop (𝓝 0) := by
  have hp : Tendsto (fun j=>(4 : ℝ)^(N j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<4)).comp hN
  have hd : Tendsto (fun j=>(4 : ℝ)^(N j)-4) atTop atTop := by
    simpa only [sub_eq_add_neg] using hp.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(-4 : ℝ)) atTop (𝓝 (-4)))
  simpa only [div_eq_mul_inv,mul_zero,sub_eq_add_neg] using
    (tendsto_inv_atTop_zero.comp hd).const_mul 3

end SixBirdsBH.Limits.OptimizedBudget
