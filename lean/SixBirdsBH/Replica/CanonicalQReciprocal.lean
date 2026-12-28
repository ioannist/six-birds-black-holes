import SixBirdsBH.Replica.CanonicalQJacobi

/-! The inverse q-Pochhammer generating function inside the open
unit disk. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def canonicalQSeriesTerm (lam : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  z^n/(canonicalQPochhammerPrefix (canonicalHeatQ lam) n : ℂ)

def canonicalQReciprocal (lam : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, canonicalQSeriesTerm lam z n

private theorem q_reciprocal_norm (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (n : ℕ) :
    ‖canonicalQSeriesTerm lam z n‖ ≤ ‖z‖^n/(canonicalHeatPochhammer lam) := by
  have hB := (canonical_heat_pochhammer_range lam hlam).1
  have hP := (canonical_q_pochhammer_prefix_bounds lam hlam n).1
  unfold canonicalQSeriesTerm
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hB.trans_le hP)]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hB hP

theorem canonical_q_reciprocal_summable (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (canonicalQSeriesTerm lam z) :=
  ((summable_geometric_of_lt_one (norm_nonneg z) hz).div_const _).of_norm_bounded
    (q_reciprocal_norm lam hlam z)

private theorem q_reciprocal_shift (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    (1-z)*canonicalQReciprocal lam z = canonicalQReciprocal lam ((canonicalHeatQ lam : ℂ)*z) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hzn : ‖(q : ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq₁.le).trans_lt hz
  have ha := canonical_q_reciprocal_summable lam hlam z hz
  have hb := canonical_q_reciprocal_summable lam hlam ((q : ℂ)*z) hzn
  have hP (n : ℕ) : (canonicalQPochhammerPrefix q n : ℂ) ≠ 0 := by
    exact_mod_cast (canonical_q_pochhammer_prefix_pos hq₀ hq₁ n).ne'
  have hq (n : ℕ) : 1-(q : ℂ)^(n+1) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ (by omega : n+1 ≠ 0))).ne'
  have hstep (n : ℕ) : canonicalQSeriesTerm lam z (n+1) -
      canonicalQSeriesTerm lam ((q : ℂ)*z) (n+1) = z*canonicalQSeriesTerm lam z n := by
    unfold canonicalQSeriesTerm
    change z^(n+1)/(canonicalQPochhammerPrefix q (n+1) : ℂ) -
      ((q : ℂ)*z)^(n+1)/(canonicalQPochhammerPrefix q (n+1) : ℂ) =
      z*(z^n/(canonicalQPochhammerPrefix q n : ℂ))
    rw [canonical_q_pochhammer_prefix_succ]
    push_cast
    rw [mul_pow]
    field_simp [hP,hq]
    ring
  have hzero (x : ℂ) : canonicalQSeriesTerm lam x 0 = 1 := by
    simp [canonicalQSeriesTerm,canonicalQPochhammerPrefix]
  have hdiff : canonicalQReciprocal lam z-canonicalQReciprocal lam ((q : ℂ)*z) =
      z*canonicalQReciprocal lam z := by
    unfold canonicalQReciprocal
    rw [← ha.tsum_sub hb,(ha.sub hb).tsum_eq_zero_add]
    simp_rw [hzero,sub_self,zero_add,hstep,tsum_mul_left]
  linear_combination hdiff

private theorem q_reciprocal_small_tendsto (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => canonicalQReciprocal lam ((canonicalHeatQ lam : ℂ)^n*z)) atTop (𝓝 1) := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq₀] : ‖(q : ℂ)‖ < 1)).mul_const z
  rw [zero_mul] at h
  have hlim (j : ℕ) : Tendsto (fun n : ℕ => canonicalQSeriesTerm lam ((q : ℂ)^n*z) j) atTop
      (𝓝 (if j=0 then (1 : ℂ) else 0)) := by
    have ht := (h.pow j).div_const (canonicalQPochhammerPrefix q j : ℂ)
    cases j
    · simpa only [canonicalQSeriesTerm,canonicalQPochhammerPrefix,range_zero,prod_empty,
        pow_zero,Complex.ofReal_one,div_one,if_pos rfl] using ht
    · simpa [canonicalQSeriesTerm] using ht
  have hs := (summable_geometric_of_lt_one (norm_nonneg z) hz).div_const (canonicalHeatPochhammer lam)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ j, ‖canonicalQSeriesTerm lam ((q : ℂ)^n*z) j‖ ≤
      ‖z‖^j/(canonicalHeatPochhammer lam) := by
    apply Eventually.of_forall
    intro n j
    refine (q_reciprocal_norm lam hlam _ _).trans (div_le_div_of_nonneg_right ?_
      (canonical_heat_pochhammer_range lam hlam).1.le)
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq₀]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq₀ hq₁.le)
  have ht := tendsto_tsum_of_dominated_convergence hs hlim hbound
  rw [tsum_eq_single 0 (fun j hj => if_neg hj),if_pos rfl] at ht
  exact ht

theorem canonical_q_reciprocal_product (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    canonicalComplexQPochhammer (canonicalHeatQ lam) z * canonicalQReciprocal lam z = 1 := by
  let q := canonicalHeatQ lam
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc (n : ℕ) : (∏ j ∈ range n, (1-z*(q : ℂ)^j))*canonicalQReciprocal lam z =
      canonicalQReciprocal lam ((q : ℂ)^n*z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,mul_right_comm,ih,mul_comm z]
      have h := q_reciprocal_shift lam hlam ((q : ℂ)^n*z) (by
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq₀]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq₀ hq₁.le)).trans_lt hz)
      simpa only [q,pow_succ',mul_assoc,mul_comm (canonicalQReciprocal lam ((q : ℂ)^n*z))] using h
  have hP := ((canonical_complex_q_multipliable hq₀ hq₁ z).hasProd.tendsto_prod_nat).mul_const
    (canonicalQReciprocal lam z)
  exact tendsto_nhds_unique hP ((q_reciprocal_small_tendsto lam hlam z hz).congr (fun n => (hc n).symm))

theorem canonical_q_reciprocal_eq_inv (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    canonicalQReciprocal lam z = (canonicalComplexQPochhammer (canonicalHeatQ lam) z)⁻¹ := by
  have hp := canonical_q_reciprocal_product lam hlam z hz
  exact eq_inv_of_mul_eq_one_right hp

theorem canonical_q_reciprocal_continuous_comp {X : Type*} [TopologicalSpace X]
    (lam : ℝ) (hlam : 0 < lam) (f : X → ℂ) (hf : Continuous f) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hbound : ∀ x, ‖f x‖ ≤ r) :
    Continuous (fun x => (canonicalComplexQPochhammer (canonicalHeatQ lam) (f x))⁻¹) := by
  simp_rw [← fun x => canonical_q_reciprocal_eq_inv lam hlam (f x) ((hbound x).trans_lt hr₁)]
  unfold canonicalQReciprocal
  apply continuous_tsum (u := fun n => r^n/(canonicalHeatPochhammer lam))
  · intro j
    exact (hf.pow j).div_const _
  · exact (summable_geometric_of_lt_one hr₀ hr₁).div_const _
  · intro j x
    exact (q_reciprocal_norm lam hlam _ _).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound x) _)
        (canonical_heat_pochhammer_range lam hlam).1.le)

#print axioms canonical_q_reciprocal_summable
#print axioms canonical_q_reciprocal_product
#print axioms canonical_q_reciprocal_eq_inv

end SixBirdsBH.Replica
