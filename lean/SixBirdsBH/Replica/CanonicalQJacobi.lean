import SixBirdsBH.Replica.CanonicalQJacobiFinite
import SixBirdsBH.Replica.CanonicalHeatSource
import Mathlib.Analysis.Normed.Group.Tannery

/-! The bilateral q-product on the outer spectral annulus, with a summable
majorant uniform in the degree of the finite product. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def canonicalComplexQPochhammer (q : ℝ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1-z*(q : ℂ)^j)

theorem canonical_complex_q_multipliable {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (z : ℂ) :
    Multipliable (fun j : ℕ => 1-z*(q : ℂ)^j) := by
  have hs : Summable (fun j : ℕ => ‖-(z*(q : ℂ)^j)‖) := by
    simp only [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (summable_geometric_of_lt_one h₀ h₁).mul_left _
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs

theorem canonical_q_pochhammer_prefix_tendsto (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (canonicalQPochhammerPrefix (canonicalHeatQ lam)) atTop (𝓝 (canonicalHeatPochhammer lam)) := by
  let q := canonicalHeatQ lam
  have h₀ : 0 ≤ q := (Real.exp_pos _).le
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun j : ℕ => -(q^(j+1))) := by
    simpa only [pow_succ] using ((summable_geometric_of_lt_one h₀ h₁).mul_right q).neg
  have hm : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs
  exact hm.hasProd.tendsto_prod_nat

theorem canonical_q_pochhammer_prefix_bounds (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    canonicalHeatPochhammer lam ≤ canonicalQPochhammerPrefix (canonicalHeatQ lam) n ∧
      canonicalQPochhammerPrefix (canonicalHeatQ lam) n ≤ 1 := by
  let q := canonicalHeatQ lam
  have h₀ : 0 ≤ q := (Real.exp_pos _).le
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb (j : ℕ) : 1-q^(j+1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ h₀ h₁.le), sub_le_self _ (pow_nonneg h₀ _)⟩
  refine ⟨?_,prod_le_one (fun j _ => (hb j).1) (fun j _ => (hb j).2)⟩
  apply le_of_tendsto (canonical_q_pochhammer_prefix_tendsto lam hlam)
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  change (∏ j ∈ range (n+d), (1-q^(j+1))) ≤ ∏ j ∈ range n, (1-q^(j+1))
  rw [prod_range_add]
  exact mul_le_of_le_one_right (prod_nonneg fun j _ => (hb j).1)
    (prod_le_one (fun j _ => (hb (n+j)).1) (fun j _ => (hb (n+j)).2))

theorem canonical_q_choose_bounds (lam : ℝ) (hlam : 0 < lam) (n k : ℕ) :
    canonicalQChoose (canonicalHeatQ lam) n k ∈ Set.Icc (0 : ℝ) ((canonicalHeatPochhammer lam)^2)⁻¹ := by
  let q := canonicalHeatQ lam
  let B := canonicalHeatPochhammer lam
  have hB := (canonical_heat_pochhammer_range lam hlam).1
  have h (n : ℕ) := canonical_q_pochhammer_prefix_bounds lam hlam n
  by_cases hk : k ≤ n
  · have hD : 0 < canonicalQPochhammerPrefix q k * canonicalQPochhammerPrefix q (n-k) :=
      mul_pos (hB.trans_le (h k).1) (hB.trans_le (h (n-k)).1)
    have hD' : B^2 ≤ canonicalQPochhammerPrefix q k * canonicalQPochhammerPrefix q (n-k) := by
      rw [pow_two]
      exact mul_le_mul (h k).1 (h (n-k)).1 hB.le (hB.le.trans (h k).1)
    rw [canonicalQChoose,if_pos hk]
    exact ⟨div_nonneg (hB.le.trans (h n).1) hD.le,
      (div_le_div_of_nonneg_right (h n).2 hD.le).trans (by
        rw [← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hD')⟩
  · rw [canonicalQChoose,if_neg hk]
    exact ⟨le_rfl,inv_nonneg.mpr (sq_nonneg _)⟩

def canonicalQJacobiExponent (m : ℤ) : ℤ := m*(m-1)/2

private theorem bilateral_exponent_lower (m : ℤ) : (m.natAbs : ℤ)-1 ≤ canonicalQJacobiExponent m := by
  rw [Int.natCast_natAbs]
  unfold canonicalQJacobiExponent
  by_cases hm : 0 ≤ m
  · rw [abs_of_nonneg hm]
    by_cases h : 2 ≤ m
    · have hp := mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m-2 by omega)
      have he : 2*(m-1) ≤ m*(m-1) := by nlinarith
      omega
    · interval_cases m <;> decide
  · rw [abs_of_nonpos (by omega)]
    have hp := mul_nonneg (show 0 ≤ -m by omega) (show 0 ≤ -m-1 by omega)
    have he : 2*(-m-1) ≤ m*(m-1) := by nlinarith
    omega

theorem canonical_q_jacobi_exponent_summable (lam : ℝ) (hlam : 0 < lam) :
    Summable (fun m : ℤ => (canonicalHeatQ lam)^(canonicalQJacobiExponent m)) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun m : ℤ => q^m.natAbs) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_,?_⟩
    · simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hq₀.le hq₁
    · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using summable_geometric_of_lt_one hq₀.le hq₁
  apply (hs.mul_right q⁻¹).of_nonneg_of_le (fun _ => zpow_nonneg hq₀.le _)
  intro m
  have h := zpow_le_zpow_right_of_le_one₀ hq₀ hq₁.le (bilateral_exponent_lower m)
  simpa only [zpow_sub_one₀ hq₀.ne', zpow_natCast, div_eq_mul_inv] using h

private theorem qchoose_bilateral_tendsto (lam : ℝ) (hlam : 0 < lam) (m : ℤ) :
    Tendsto (fun n : ℕ => canonicalQChoose (canonicalHeatQ lam) (2*n) (m+(n : ℤ)).toNat)
      atTop (𝓝 (canonicalHeatPochhammer lam)⁻¹) := by
  let k (n : ℕ) := (m+(n : ℤ)).toNat
  have hleft : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+m.natAbs)] with n hn
    have h := Int.natCast_natAbs m
    have h' := neg_abs_le m
    change b ≤ (m+(n : ℤ)).toNat
    omega
  have hright : Tendsto (fun n => 2*n-k n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+m.natAbs)] with n hn
    have h := Int.natCast_natAbs m
    have h' := le_abs_self m
    change b ≤ 2*n-(m+(n : ℤ)).toNat
    omega
  have htotal : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop b).mono (fun n hn => by omega)
  have hP := canonical_q_pochhammer_prefix_tendsto lam hlam
  have hB := (canonical_heat_pochhammer_range lam hlam).1.ne'
  have h := (hP.comp htotal).div ((hP.comp hleft).mul (hP.comp hright)) (mul_ne_zero hB hB)
  have hnorm (x : ℝ) (hx : x ≠ 0) : x/(x*x) = x⁻¹ := by field_simp
  rw [hnorm _ hB] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn
  have hm := Int.natCast_natAbs m
  have hm' := le_abs_self m
  have hk : k n ≤ 2*n := by dsimp [k]; omega
  change _ = canonicalQChoose (canonicalHeatQ lam) (2*n) (k n)
  rw [canonicalQChoose,if_pos hk]
  rfl

private def bilateralFiniteTerm (q : ℝ) (z : ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  if -(n : ℤ) ≤ m ∧ m ≤ n then
    (-z)^m * (q : ℂ)^(canonicalQJacobiExponent m) *
      (canonicalQChoose q (2*n) (m+(n : ℤ)).toNat : ℂ)
  else 0

private theorem finite_term_sum (q : ℝ) (z : ℂ) (n : ℕ) :
    (∑' m : ℤ, bilateralFiniteTerm q z n m) =
      ∑ k ∈ range (2*n+1), (-z)^((k : ℤ)-n) * (q : ℂ)^(((k : ℤ)-n)*((k : ℤ)-n-1)/2) *
        (canonicalQChoose q (2*n) k : ℂ) := by
  rw [tsum_eq_sum (s := Icc (-(n : ℤ)) n) (fun m hm => by
    have he : ¬(-(n : ℤ) ≤ m ∧ m ≤ n) := by simpa using hm
    simp [bilateralFiniteTerm,he])]
  symm
  apply sum_bij' (fun (k : ℕ) _ => (k : ℤ)-n) (fun (m : ℤ) _ => (m+(n : ℤ)).toNat)
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_Icc]
    omega
  · intro m hm
    simp only [mem_Icc] at hm
    simp only [mem_range]
    omega
  · intro k _
    omega
  · intro m hm
    simp only [mem_Icc] at hm
    omega
  · intro k hk
    have h₁ : -(n : ℤ) ≤ (k : ℤ)-n := by omega
    have h₂ : (k : ℤ)-n ≤ n := by simp only [mem_range] at hk; omega
    simp [bilateralFiniteTerm,canonicalQJacobiExponent,h₁,h₂]

/-- Jacobi product throughout the outer half of the spectral annulus, including the unit circle. -/
theorem canonical_q_jacobi_annulus (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : 1 ≤ ‖z‖)
    (hr : canonicalHeatQ lam*‖z‖ < 1) :
    (canonicalHeatPochhammer lam : ℂ)*canonicalComplexQPochhammer (canonicalHeatQ lam) z *
      canonicalComplexQPochhammer (canonicalHeatQ lam) (z⁻¹*(canonicalHeatQ lam : ℂ)) =
      ∑' m : ℤ, (-z)^m*(canonicalHeatQ lam : ℂ)^(canonicalQJacobiExponent m) := by
  let q := canonicalHeatQ lam
  let B := canonicalHeatPochhammer lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hlam).1
  have hz₀ : z ≠ 0 := by intro he; simpa [he] using lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hz
  have hC : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  let R := q*‖z‖
  have hR : 0 ≤ R := mul_nonneg hq₀.le (norm_nonneg _)
  have hs₀ : Summable (fun m : ℤ => R^m.natAbs) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_,?_⟩
    · simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hR hr
    · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using summable_geometric_of_lt_one hR hr
  have hpow (m : ℤ) : ‖z‖^m ≤ ‖z‖^m.natAbs := by
    rw [← zpow_natCast]
    apply zpow_right_mono₀ hz
    simpa using le_abs_self m
  have hs := hs₀.mul_right (q⁻¹*((B^2)⁻¹))
  have hlim (m : ℤ) : Tendsto (fun n => bilateralFiniteTerm q z n m) atTop
      (𝓝 ((-z)^m*(q : ℂ)^(canonicalQJacobiExponent m)*(B⁻¹ : ℝ))) := by
    have h := (Complex.continuous_ofReal.tendsto (B⁻¹)).comp (qchoose_bilateral_tendsto lam hlam m)
    apply (h.const_mul ((-z)^m*(q : ℂ)^(canonicalQJacobiExponent m))).congr'
    filter_upwards [eventually_ge_atTop m.natAbs] with n hn
    have hm := Int.natCast_natAbs m
    have hm₀ := neg_abs_le m
    have hm₁ := le_abs_self m
    have hmem : -(n : ℤ) ≤ m ∧ m ≤ n := by omega
    simp [bilateralFiniteTerm,hmem,q]
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
      ‖bilateralFiniteTerm q z n m‖ ≤ R^m.natAbs*(q⁻¹*((B^2)⁻¹)) := by
    apply Eventually.of_forall
    intro n m
    have hM : 0 ≤ R^m.natAbs*(q⁻¹*((B^2)⁻¹)) := by positivity
    by_cases hm : -(n : ℤ) ≤ m ∧ m ≤ n
    · have hc : canonicalQChoose q (2*n) (m+(n : ℤ)).toNat ∈ Set.Icc (0 : ℝ) ((B^2)⁻¹) :=
        canonical_q_choose_bounds lam hlam (2*n) (m+(n : ℤ)).toNat
      have he := zpow_le_zpow_right_of_le_one₀ hq₀ hq₁.le (bilateral_exponent_lower m)
      rw [zpow_sub_one₀ hq₀.ne', zpow_natCast] at he
      simp only [bilateralFiniteTerm,if_pos hm,norm_mul,norm_zpow,norm_neg,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq₀.le,abs_of_nonneg hc.1]
      calc
        _ ≤ (‖z‖^m.natAbs * (q^m.natAbs/q))*((B^2)⁻¹) :=
          mul_le_mul (mul_le_mul (hpow m) he (zpow_nonneg hq₀.le _) (by positivity))
            hc.2 hc.1 (by positivity)
        _ = _ := by dsimp [R]; rw [mul_pow]; ring
    · simpa [bilateralFiniteTerm,hm] using hM
  have hT := tendsto_tsum_of_dominated_convergence hs hlim hbound
  have hleft := (canonical_complex_q_multipliable hq₀.le hq₁ z).hasProd
  have hright := (canonical_complex_q_multipliable hq₀.le hq₁ (z⁻¹*(q : ℂ))).hasProd
  have hP : Tendsto (fun n => ∏ j ∈ range n, (1-z*(q : ℂ)^j)*(1-z⁻¹*(q : ℂ)^(j+1)))
      atTop (𝓝 (canonicalComplexQPochhammer q z * canonicalComplexQPochhammer q (z⁻¹*(q : ℂ)))) := by
    simpa only [canonicalComplexQPochhammer,pow_succ,mul_assoc,mul_comm (q : ℂ)] using
      (hleft.mul hright).tendsto_prod_nat
  have hEq : canonicalComplexQPochhammer q z * canonicalComplexQPochhammer q (z⁻¹*(q : ℂ)) =
      ∑' m : ℤ, (-z)^m*(q : ℂ)^(canonicalQJacobiExponent m)*(B⁻¹ : ℝ) := by
    apply tendsto_nhds_unique hP
    apply hT.congr
    intro n
    rw [finite_term_sum]
    exact (canonical_q_jacobi_finite hq₀ hq₁ n z hz₀).symm
  change _ = _
  rw [mul_assoc, hEq, tsum_mul_right]
  push_cast
  rw [mul_comm (B : ℂ),mul_assoc,inv_mul_cancel₀ hC,mul_one]

/-- Jacobi's bilateral product at the physical q regulator and on the
unit circle. This identifies the Fourier coefficients of the product
defining the one-bank spectral density. -/
theorem canonical_q_jacobi_unit (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ = 1) :
    (canonicalHeatPochhammer lam : ℂ)*canonicalComplexQPochhammer (canonicalHeatQ lam) z *
      canonicalComplexQPochhammer (canonicalHeatQ lam) (z⁻¹*(canonicalHeatQ lam : ℂ)) =
      ∑' m : ℤ, (-z)^m*(canonicalHeatQ lam : ℂ)^(canonicalQJacobiExponent m) := by
  exact canonical_q_jacobi_annulus lam hlam z hz.ge
    (by rw [hz,mul_one]; exact Real.exp_lt_one_iff.mpr (by linarith))

#print axioms canonical_q_jacobi_annulus
#print axioms canonical_q_pochhammer_prefix_tendsto
#print axioms canonical_q_pochhammer_prefix_bounds
#print axioms canonical_q_jacobi_unit

end SixBirdsBH.Replica
