import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! The cutoff is fixed before the source is drawn. It pays the
manuscript's explicit uniform tail and has sublinear entropy cost. -/
noncomputable section
open Filter
open scoped Topology

namespace SixBirdsBH.Replica

def physicalTaylorDegree (N : ℕ) (c2 : ℝ) : ℕ :=
  max 1 (max ⌈8*c2⌉₊ ⌈8*Real.log (N : ℝ)/Real.log (Real.log (N : ℝ))⌉₊)

theorem physical_taylor_degree_nonzero (N : ℕ) (c2 : ℝ) : 1 ≤ physicalTaylorDegree N c2 :=
  le_max_left _ _

theorem physical_taylor_degree_price (N : ℕ) (c2 : ℝ) : 8*c2 ≤ physicalTaylorDegree N c2 := by
  have h : ⌈8*c2⌉₊ ≤ physicalTaylorDegree N c2 := (le_max_left _ _).trans (le_max_right _ _)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

private theorem physical_log_log_atTop :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- For the stated ceiling degree, the explicit error price is eventually
at most four times the inverse fourth power of the smaller Majorana count. -/
theorem physical_taylor_degree_tail (c2 : ℝ) (hc : 0 ≤ c2) :
    ∀ᶠ N : ℕ in atTop,
      4*(2*(Real.exp 1)^2*c2/(physicalTaylorDegree N c2+1))^(physicalTaylorDegree N c2+1) ≤
        4/(N : ℝ)^4 := by
  by_cases h0 : c2 = 0
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [h0, mul_zero, zero_div, zero_pow (by omega : physicalTaylorDegree N 0 + 1 ≠ 0), mul_zero]
    positivity
  let C := 2*(Real.exp 1)^2*c2
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall' : ∀ᶠ N : ℕ in atTop, Real.log (Real.log (Real.log (N : ℝ))) /
      Real.log (Real.log (N : ℝ)) < 1/4 :=
    (hsmall.comp physical_log_log_atTop).eventually (gt_mem_nhds (by norm_num))
  have hlarg : ∀ᶠ N : ℕ in atTop, max 1 (4*(Real.log C-Real.log 8)) ≤
      Real.log (Real.log (N : ℝ)) := physical_log_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall', hlarg, eventually_gt_atTop (1 : ℕ)] with N hs hl hN
  let x := Real.log (N : ℝ)
  let y := Real.log x
  let L := physicalTaylorDegree N c2
  let m := L+1
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := Real.log_pos (by exact_mod_cast hN)
  have hy : 0 < y := zero_lt_one.trans_le ((le_max_left _ _).trans hl)
  have hym : (8*x/y) ≤ (m : ℝ) := by
    have hceil : ⌈8*x/y⌉₊ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8*x/y⌉₊ ≤ m from hceil.trans (Nat.le_succ _)))
  have hm : (0 : ℝ) < m := by dsimp [m]; positivity
  have hlogL : Real.log (8*x/y) ≤ Real.log (m : ℝ) :=
    (Real.log_le_log_iff (by positivity) hm).2 hym
  rw [Real.log_div (by positivity : 8*x ≠ 0) hy.ne', Real.log_mul (by norm_num) hx.ne'] at hlogL
  have hlogY : Real.log y ≤ y/4 := by
    have h := (div_lt_iff₀ hy).1 hs
    linarith
  have hC' : Real.log C - Real.log 8 ≤ y/4 := by
    linarith [(le_max_right (1 : ℝ) (4*(Real.log C - Real.log 8))).trans hl]
  have hlogQ : Real.log (C/(m : ℝ)) ≤ -y/2 := by
    rw [Real.log_div hC.ne' hm.ne']
    change Real.log 8 + y - Real.log y ≤ Real.log (m : ℝ) at hlogL
    linarith
  have hprod : 8*x ≤ (m : ℝ)*y := (div_le_iff₀ hy).1 hym
  have hp : Real.log ((C/(m : ℝ))^m) ≤ -4*x := by
    rw [Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hlogQ hm.le]
  have htail : (C/(m : ℝ))^m ≤ ((N : ℝ)^4)⁻¹ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_inv]
    conv_rhs => rw [Real.log_pow]
    simpa [x, neg_mul] using hp
  change 4*(C/(↑L+1))^(L+1) ≤ _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [m, Nat.cast_add, Nat.cast_one] using htail) (by norm_num)

#print axioms physical_taylor_degree_tail

theorem physical_taylor_degree_cost (c2 : ℝ) :
    ∀ᶠ N : ℕ in atTop, (physicalTaylorDegree N c2 : ℝ) ≤
      9*Real.log (N : ℝ)/Real.log (Real.log (N : ℝ)) := by
  let K := max 1 (⌈8*c2⌉₊ : ℕ)
  have hK : 0 < (K : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 (⌈8*c2⌉₊ : ℕ)))
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall' : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) < (K : ℝ)⁻¹ :=
    (hsmall.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (inv_pos.mpr hK))
  filter_upwards [hsmall', physical_log_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℕ)] with N hsmall hx' hN
  let x := Real.log (N : ℝ)
  let y := Real.log x
  have hx : 0 < x := Real.log_pos (by exact_mod_cast hN)
  have hy : 0 < y := zero_lt_one.trans_le hx'
  have hKxy : (K : ℝ) ≤ x/y := by
    apply (le_div_iff₀ hy).2
    have hs := (div_lt_iff₀ hx).1 hsmall
    have hs' := mul_lt_mul_of_pos_left hs hK
    rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hs'
    exact hs'.le
  have h1 : (1 : ℝ) ≤ x/y := (by exact_mod_cast (le_max_left 1 (⌈8*c2⌉₊ : ℕ)) :
    (1 : ℝ) ≤ K).trans hKxy
  have h2 : (⌈8*c2⌉₊ : ℝ) ≤ x/y :=
    (by exact_mod_cast (le_max_right 1 (⌈8*c2⌉₊ : ℕ)) : (⌈8*c2⌉₊ : ℝ) ≤ K).trans hKxy
  have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*x/y)).le
  change ((max 1 (max ⌈8*c2⌉₊ ⌈8*x/y⌉₊) : ℕ) : ℝ) ≤ 9*x/y
  push_cast
  rw [max_le_iff, max_le_iff]
  have hrw : 9*x/y = 9*(x/y) := mul_div_assoc _ _ _
  constructor
  · rw [hrw]
    linarith
  · have hrw8 : 8*x/y = 8*(x/y) := mul_div_assoc _ _ _
    constructor <;> rw [hrw] <;> linarith

#print axioms physical_taylor_degree_cost

end SixBirdsBH.Replica
