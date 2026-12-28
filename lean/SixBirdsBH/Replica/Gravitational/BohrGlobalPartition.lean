import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! A bounded ordered box pays the positive-mass part of the global
partition condition for a continuous potential at every positive size. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

theorem global_raw_partition_ne_zero {D : ℕ} (hD : 0 < D)
    {V : ℝ → ℝ} (hV : Continuous V) : bohrGlobalRawWeight D V univ ≠ 0 := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hV.continuousOn
  have box := bohr_raw_partition_lower hD V (zero_lt_one : (0 : ℝ) < 1)
    (fun y hy => hx hy)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : 0 < bohrRawPartition D V 0 1 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (pow_pos (by positivity) _))).trans_le box
  apply ne_of_gt
  refine hp.trans_le ?_
  rw [bohrGlobalRawWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) (fun _ => le_rfl)

open BohrThermalEmissionContinuumReturn Filter

private theorem vandermonde_bound {D : ℕ} (x : Fin D → ℝ) :
    bohrRawVandermonde x ≤ Real.exp (D * ∑ i, x i ^ 2) := by
  let s := (Finset.univ : Finset (Fin D)).offDiag
  let q (p : Fin D × Fin D) := (x p.1 ^ 2 + x p.2 ^ 2) / 2
  calc
    _ ≤ ∏ p ∈ s, Real.exp (q p) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro p _
      apply le_trans _ (Real.add_one_le_exp (q p))
      dsimp [q]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (x p.1+1),sq_nonneg (x p.1-1),
        sq_nonneg (x p.2+1),sq_nonneg (x p.2-1)]
    _ = Real.exp (∑ p ∈ s, q p) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (∑ p : Fin D × Fin D, q p) := by
      apply Real.exp_le_exp.mpr
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => by dsimp [q]; positivity)
    _ = _ := by
      congr 1
      unfold q
      rw [← Finset.sum_div]
      simp [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem global_raw_partition_ne_top {D : ℕ} (hD : 0 < D)
    {V : ℝ → ℝ} {M : ℝ} (hM : ∀ t, 2 * t^2 - M ≤ V t) :
    bohrGlobalRawWeight D V univ ≠ ⊤ := by
  let g (t : ℝ) := Real.exp (-(D : ℝ) * t^2)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hg : Integrable (fun x : Fin D → ℝ => ∏ i, g (x i)) volume :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hD')
  have bound (x : Fin D → ℝ) : bohrRawDensityWeight V x ≤
      Real.exp ((D : ℝ)^2 * M) * ∏ i, g (x i) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin D) _ => hM (x i))
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    unfold bohrRawDensityWeight
    refine (mul_le_mul_of_nonneg_left (vandermonde_bound x) (Real.exp_pos _).le).trans ?_
    dsimp [g]
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hs hD'.le]
  rw [bohrGlobalRawWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply ne_top_of_le_ne_top (hg.const_mul (Real.exp ((D : ℝ)^2*M))).lintegral_lt_top.ne
  apply lintegral_mono' Measure.restrict_le_self
  exact fun x => ENNReal.ofReal_le_ofReal (bound x)

theorem selected_quadratic_lower {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    ∃ M, ∀ t, 3 * t^2 - M ≤ bohrC4GlobalPotential (canonicalHeatQ lam) c t := by
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let V := bohrC4GlobalPotential q c
  let W := bohrC4GlobalPotential q (c/2)
  have props := bohr_c4_global_potential_properties hlam hc
  have half := bohr_c4_global_potential_properties hlam (half_pos hc)
  let f (x : ℝ) := V x - 3*x^2
  have top : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono' atTop _ half.2.2.2.2.1
    filter_upwards [eventually_ge_atTop (b + max 1 (max b (24/c)))] with x hx
    let t := x - b
    have ht : 1 ≤ t := by dsimp [t]; linarith [le_max_left 1 (max b (24/c))]
    have htb : b ≤ t := by dsimp [t]; linarith [(le_max_left b (24/c)).trans (le_max_right 1 _)]
    have htc : 24/c ≤ t := by dsimp [t]; linarith [(le_max_right b (24/c)).trans (le_max_right 1 _)]
    have hpow : t^3 ≤ t^6 := pow_le_pow_right₀ ht (by decide)
    have hbudget := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp htc) (sq_nonneg t)
    have hb : 0 < b := (bohr_raw_radius_lt_wall hlam).1.trans (bohr_raw_radius_lt_wall hlam).2.1
    have hsq : x^2 ≤ (2*t)^2 := by
      apply pow_le_pow_left₀ (by dsimp [t] at ht; linarith) _ 2
      dsimp [t] at htb ⊢
      linarith
    have hxt : b < x := by dsimp [t] at ht; linarith
    dsimp only [f,V,bohrC4GlobalPotential]
    change (if b < x then _ else _) ≤ (if b < x then _ else _) - 3*x^2
    rw [if_pos hxt, if_pos hxt]
    change _ + c/2*t^6 ≤ _ + c*t^6 - 3*x^2
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  have bot : Tendsto f atBot atTop := by
    refine (top.comp tendsto_neg_atBot_atTop).congr (fun x => ?_)
    simp [f, V, q, props.2.1]
  have hcont : Continuous f := props.1.continuous.sub (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨z,hz⟩ := hcont.exists_forall_le (by simpa [cocompact_eq_atBot_atTop] using bot.sup top)
  exact ⟨-f z, fun t => by have h := hz t; dsimp [f,V,q] at h ⊢; linarith⟩

/-- Both normalizers of the selected global beta-two law at the original size. -/
theorem selected_global_raw_partition {D : ℕ} (hD : 0 < D)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    let V := bohrC4GlobalPotential (canonicalHeatQ lam) c
    bohrGlobalRawWeight D V univ ≠ 0 ∧ bohrGlobalRawWeight D V univ ≠ ⊤ := by
  obtain ⟨M,hM⟩ := selected_quadratic_lower hlam hc
  exact ⟨global_raw_partition_ne_zero hD (bohr_c4_global_potential_properties hlam hc).1.continuous,
    global_raw_partition_ne_top hD (fun x => le_trans (by nlinarith [sq_nonneg x]) (hM x))⟩

#print axioms global_raw_partition_ne_zero
#print axioms global_raw_partition_ne_top
#print axioms selected_global_raw_partition
end SixBirdsBH.Replica.Gravitational
