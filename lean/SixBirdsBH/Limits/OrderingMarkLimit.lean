import SixBirdsBH.Limits.OrderingJointFinite
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact normalization and large-size limit of the earned finite diary-mark
factor. The size tends to infinity; the radiation rank is fixed. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OrderingMarkLimit
open SixBirdsBH.Limits.OrderingJointFinite

theorem markGain_bounds (N r : ℕ) (hN : 0 < N) (hr : r ≤ N) :
    0 ≤ markGain N r ∧ markGain N r ≤ 1 := by
  have hp : 1 < (2 : ℝ)^N := one_lt_pow₀ (by norm_num) hN.ne'
  have hh : (2 : ℝ)^(N-r) ≤ (2 : ℝ)^N :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h1 : 1 ≤ (2 : ℝ)^(N-r) := one_le_pow₀ (by norm_num)
  unfold markGain
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

theorem markGain_normalized (N r : ℕ) (hr : r ≤ N) :
    markGain N r = (1-(2 : ℝ)⁻¹^r)/(1-(2 : ℝ)⁻¹^N) := by
  by_cases hN : N = 0
  · subst N
    have hr0 : r = 0 := by omega
    subst r
    norm_num [markGain]
  have hden : (2 : ℝ)^N-1 ≠ 0 := by
    have hp : 1 < (2 : ℝ)^N := one_lt_pow₀ (by norm_num) hN
    linarith
  have hn : 1-(2 : ℝ)⁻¹^N ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hN))
  have hpr : (2 : ℝ)^r ≠ 0 := by positivity
  have hpq : (2 : ℝ)^(N-r) ≠ 0 := by positivity
  have hp : (2 : ℝ)^N = (2 : ℝ)^(N-r)*(2 : ℝ)^r := by
    rw [←pow_add,Nat.sub_add_cancel hr]
  unfold markGain
  apply (div_eq_div_iff hden hn).mpr
  simp only [inv_pow]
  rw [hp]
  field_simp [hpr,hpq]

theorem markGain_limit (r : ℕ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun M : ℕ => markGain (N M) r) atTop (𝓝 (1-(2 : ℝ)⁻¹^r)) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).comp hN
  have h := (tendsto_const_nhds (x:=1-(2 : ℝ)⁻¹^r)).div
    ((tendsto_const_nhds (x:=(1 : ℝ))).sub hp) (by norm_num : (1 : ℝ)-0 ≠ 0)
  simp only [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop r)] with M hr
  exact (markGain_normalized (N M) r hr).symm

#print axioms markGain_bounds
#print axioms markGain_normalized
#print axioms markGain_limit

end SixBirdsBH.Limits.OrderingMarkLimit
