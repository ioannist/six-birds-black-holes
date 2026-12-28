import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! The explicit strict-window failure bill vanishes, and the declared
logarithmic row-window width is sublinear. These are scalar limit theorems;
source applicability is the separate native high-moment construction. -/

noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Limits.Hiddenness.NativeWindowRates

def failureBill (N : ℕ) : ℝ :=
  8 * ((N : ℝ)+1) * (2/(N : ℝ))^N +
    2 * ((N : ℝ)+1) * (1/8 : ℝ)^N

theorem failureBill_nonneg (N : ℕ) : 0 ≤ failureBill N := by
  unfold failureBill
  positivity

theorem failureBill_geometric (N : ℕ) (hN : 4 ≤ N) :
    failureBill N ≤
      8 * ((N : ℝ)+1) * (1/2 : ℝ)^N +
        2 * ((N : ℝ)+1) * (1/8 : ℝ)^N := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : 2/(N : ℝ) ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))).mpr
    linarith
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2/(N : ℝ)) hdiv N
  have hm := mul_le_mul_of_nonneg_left hp
    (by positivity : (0 : ℝ) ≤ 8*((N : ℝ)+1))
  unfold failureBill
  linarith

private theorem linear_geometric_limit (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N : ℝ)+1)*r^N) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one hr hr1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
  simpa only [add_mul, one_mul, add_zero] using h

theorem failureBill_limit : Tendsto failureBill atTop (𝓝 0) := by
  have hhalf := (linear_geometric_limit (1/2) (by norm_num) (by norm_num)).const_mul 8
  have heighth := (linear_geometric_limit (1/8) (by norm_num) (by norm_num)).const_mul 2
  have hu : Tendsto (fun N : ℕ =>
      8*((N : ℝ)+1)*(1/2 : ℝ)^N + 2*((N : ℝ)+1)*(1/8 : ℝ)^N) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero, add_zero] using hhalf.add heighth
  exact squeeze_zero' (Eventually.of_forall failureBill_nonneg)
    (by filter_upwards [eventually_ge_atTop 4] with N hN using failureBill_geometric N hN) hu

def logWindow (c N : ℕ) : ℕ := ⌈Real.log (N : ℝ)/Real.log 2⌉₊ + c

def widthBill (m c N : ℕ) : ℝ :=
  (2*(logWindow c N : ℝ)+(m : ℝ)+3)/(N : ℝ)

theorem logWindow_upper (c N : ℕ) (hN : 1 ≤ N) :
    (logWindow c N : ℝ) ≤ Real.log (N : ℝ)/Real.log 2 + 1 + (c : ℝ) := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ)/Real.log 2 :=
    div_nonneg (Real.log_nonneg hNR) (Real.log_pos (by norm_num)).le
  have hh := Nat.ceil_lt_add_one hx
  simp only [logWindow, Nat.cast_add]
  linarith

theorem widthBill_nonneg (m c N : ℕ) : 0 ≤ widthBill m c N := by
  unfold widthBill
  positivity

theorem widthBill_limit (m c : ℕ) : Tendsto (widthBill m c) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)/(N : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ =>
      2/Real.log 2*(Real.log (N : ℝ)/(N : ℝ)) +
        (2+2*(c : ℝ)+(m : ℝ)+3)*(N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hlog.const_mul (2/Real.log 2)).add
        (hinv.const_mul (2+2*(c : ℝ)+(m : ℝ)+3))
  apply squeeze_zero' (Eventually.of_forall (widthBill_nonneg m c)) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw := logWindow_upper c N hN
  have hcomp : widthBill m c N ≤
      (2*(Real.log (N : ℝ)/Real.log 2+1+(c : ℝ))+(m : ℝ)+3)/(N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNR.le
    linarith
  convert hcomp using 1 <;> simp only [div_eq_mul_inv] <;> ring

#print axioms failureBill_nonneg
#print axioms failureBill_geometric
#print axioms failureBill_limit
#print axioms logWindow_upper
#print axioms widthBill_nonneg
#print axioms widthBill_limit

end SixBirdsBH.Limits.Hiddenness.NativeWindowRates
