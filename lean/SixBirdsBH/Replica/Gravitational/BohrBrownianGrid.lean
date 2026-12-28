import SixBirdsBH.Replica.Gravitational.BohrBrownianContinuity
import Mathlib.Order.Interval.Finset.Nat

/-! Return the continuous dyadic limit to the increments on an ordered grid.
The sum uses the exact cells of the chosen interpolation level. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

/-- The nonnegative dyadic time given by the ordered cell index. -/
def dyadicTime (n k : ℕ) : ℝ := k/(2:ℝ)^n

/-- Starting at zero, accumulate the disjoint increments below a grid time. -/
def dyadicGridValue (n k : ℕ) (w : DyadicNoise) : ℝ :=
  ∑ j ∈ Finset.range k, dyadicIncrement n ((dyadicCellIndex n).symm j) w

private theorem interpolation_grid {R n k : ℕ} (hk : k ≤ R*2^n) (w : DyadicNoise) :
    dyadicInterpolation R n w (dyadicTime n k) = dyadicGridValue n k w := by
  have hscale : (2:ℝ)^n * dyadicTime n k = k := by
    unfold dyadicTime
    field_simp [pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)]
  have hramp (j : ℕ) : dyadicRamp ((k:ℝ)-j) = if j < k then 1 else 0 := by
    by_cases h : j < k
    · have h' : (1:ℝ) ≤ k-j := by
        have : (j:ℝ)+1 ≤ k := by exact_mod_cast h
        linarith
      simp [dyadicRamp, h, min_eq_left (h'.trans (le_max_right _ _))]
    · have h' : (k:ℝ)-j ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)
      simp [dyadicRamp, h, max_eq_left h']
  unfold dyadicInterpolation dyadicGridValue
  simp only [hscale, hramp, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have he : (Finset.range (R*2^n)).filter (· < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hk,h⟩⟩
  rw [he]

private theorem interpolation_at_old_grid (R n k : ℕ) (w : DyadicNoise) :
    dyadicInterpolation R (n+1) w (dyadicTime n k) = dyadicInterpolation R n w (dyadicTime n k) := by
  apply sub_eq_zero.mp
  rw [dyadicInterpolation_refine]
  have hscale : (2:ℝ)^n * dyadicTime n k = k := by
    unfold dyadicTime
    field_simp [pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hscale]
  have hHat : dyadicHat ((k:ℝ)-j) = 0 := by
    by_cases hj : j < k
    · have hj' : (1:ℝ) ≤ k-j := by
        have : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
        linarith
      have h₂ : (1:ℝ) ≤ 2*((k:ℝ)-j) := by linarith
      have h₃ : (1:ℝ) ≤ 2*((k:ℝ)-j)-1 := by linarith
      simp [dyadicHat, dyadicRamp, min_eq_left (h₂.trans (le_max_right _ _)),
        min_eq_left (h₃.trans (le_max_right _ _))]
    · have hj' : (k:ℝ)-j ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hj)
      have h₂ : 2*((k:ℝ)-j) ≤ 0 := by linarith
      have h₃ : 2*((k:ℝ)-j)-1 ≤ 0 := by linarith
      simp [dyadicHat, dyadicRamp, max_eq_left h₂, max_eq_left h₃]
  simp [hHat]

private theorem repeat_dyadicTime (n k l : ℕ) :
    dyadicTime (n+l) (k*2^l) = dyadicTime n k := by
  unfold dyadicTime
  push_cast
  rw [pow_add]
  field_simp [pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0), pow_ne_zero l (by norm_num : (2:ℝ) ≠ 0)]

private theorem interpolations_agree_at_grid (R n k l : ℕ) (w : DyadicNoise) :
    dyadicInterpolation R (n+l) w (dyadicTime n k) = dyadicInterpolation R n w (dyadicTime n k) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih, Nat.add_succ]
    have h := interpolation_at_old_grid R (n+l) (k*2^l) w
    rwa [repeat_dyadicTime] at h

/-- Every good draw returns the very same finite-grid partial sum at a dyadic
knot. Later refinements preserve that value exactly. -/
theorem dyadicWienerPath_grid {w : DyadicNoise} (hw : w ∈ dyadicGood) (n k : ℕ) :
    dyadicWienerPath (dyadicTime n k) w = dyadicGridValue n k w := by
  let R := k+1
  have hR : k ≤ R*2^n := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right R (by positivity))
  have hTime : dyadicTime n k ≤ (R:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast hR
  have hL := (dyadicWienerPath_limit hw R).tendsto_at (show dyadicTime n k ∈ Iic (R:ℝ) from hTime)
  have hC : (fun l => dyadicInterpolation R l w (dyadicTime n k)) =ᶠ[atTop]
      (fun _ => dyadicGridValue n k w) := by
    filter_upwards [eventually_ge_atTop n] with l hl
    have he := interpolations_agree_at_grid R n k (l-n) w
    rw [Nat.add_sub_of_le hl, interpolation_grid hR w] at he
    exact he
  exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' hC.symm)

private theorem gaussian_disjoint_sums {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0}
    (X : I → Ω → ℝ) (hX : iIndepFun X μ) (hLaw : ∀ i, μ.map (X i) = gaussianReal 0 v)
    (S : J → Finset I) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    let Y (j : J) (w : Ω) := ∑ i ∈ S j, X i w
    iIndepFun Y μ ∧ ∀ j, μ.map (Y j) = gaussianReal 0 ((S j).card*v) := by
  classical
  intro Y
  have hG i : HasGaussianLaw (X i) μ := ⟨by rw [hLaw]; infer_instance⟩
  have hMean i : ∫ ω, X i ω ∂μ = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := v), ← hLaw i,
      integral_map (hG i).aemeasurable (by fun_prop)]
  have hCov (i j : I) : cov[X i, X j; μ] = if i = j then (v : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, covariance_self (hG i).aemeasurable,
        ← variance_id_map (hG i).aemeasurable, hLaw i, variance_id_gaussianReal]
    · rw [if_neg h]
      exact (hX.indepFun h).covariance_eq_zero (hG i).memLp_two (hG j).memLp_two
  let L : (I → ℝ) →L[ℝ] J → ℝ := ContinuousLinearMap.pi fun j =>
    ∑ i ∈ S j, ContinuousLinearMap.proj i
  have hJoint : HasGaussianLaw (fun w j => Y j w) μ := by
    have h := (hX.hasGaussianLaw hG).map_fun L
    have he : (fun w => L (fun i => X i w)) = fun w j => Y j w := by
      funext w j
      simp [L,Y]
    rwa [he] at h
  have hC (a b : J) : cov[Y a, Y b; μ] =
      ∑ i ∈ S a, ∑ j ∈ S b, (if i = j then (v:ℝ) else 0) := by
    change cov[fun w => ∑ i ∈ S a, X i w, fun w => ∑ j ∈ S b, X j w; μ] = _
    rw [covariance_fun_sum_fun_sum' (fun i _ => (hG i).memLp_two) (fun i _ => (hG i).memLp_two)]
    simp only [hCov]
  refine ⟨hJoint.iIndepFun_of_covariance_eq_zero ?_, fun j => ?_⟩
  · intro a b hab
    rw [hC]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp (hS hab) hi) (by rwa [h])
    exact if_neg hij
  · have hJ := hJoint.eval j
    have hm : (∫ x, x ∂μ.map (Y j)) = 0 := by
      rw [integral_map hJ.aemeasurable (by fun_prop)]
      change (∫ w, ∑ i ∈ S j, X i w ∂μ) = 0
      rw [integral_finset_sum _ (fun i _ => (hG i).integrable)]
      simp only [hMean, Finset.sum_const_zero]
    have hv : Var[Y j; μ] = (S j).card * (v:ℝ) := by
      rw [← covariance_self hJ.aemeasurable, hC]
      have hsum (i : I) (hi : i ∈ S j) : (∑ l ∈ S j, if i = l then (v:ℝ) else 0) = v := by
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro l _ hl; simp [hl.symm]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
    rw [hJ.isGaussian_map.eq_gaussianReal, variance_id_map hJ.aemeasurable, hv]
    simp only [id_eq, hm]
    congr 1
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (by positivity : 0 ≤ (S j).card * (v:ℝ))]

/-- On every ordered dyadic grid the continuous limit has independent Gaussian
increments with the exact grid spacings as variances. -/
theorem dyadicWienerPath_grid_law (n : ℕ) {m : ℕ} (k : Fin (m+1) → ℕ) (hk : Monotone k) :
    let X (i : Fin m) (w : DyadicNoise) :=
      dyadicWienerPath (dyadicTime n (k i.succ)) w - dyadicWienerPath (dyadicTime n (k i.castSucc)) w
    iIndepFun X dyadicWienerMeasure ∧ ∀ i,
      dyadicWienerMeasure.map (X i) = gaussianReal 0
        (Real.toNNReal (dyadicTime n (k i.succ) - dyadicTime n (k i.castSucc))) := by
  classical
  intro X
  let K := k (Fin.last m)
  let Z (i : Fin K) := dyadicIncrement n ((dyadicCellIndex n).symm i.val)
  have hZ : iIndepFun Z dyadicWienerMeasure :=
    iIndepFun.precomp (g := fun i : Fin K => (dyadicCellIndex n).symm i.val)
      ((dyadicCellIndex n).symm.injective.comp Fin.val_injective) (dyadic_increment_law n).1
  let S (i : Fin m) := (Finset.univ : Finset (Fin K)).filter
    (fun j => k i.castSucc ≤ j.val ∧ j.val < k i.succ)
  have hDisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (hj.1.trans' (hk (show i.succ ≤ j.castSucc from h)))) hi.2
    · exact (not_lt_of_ge (hi.1.trans' (hk (show j.succ ≤ i.castSucc from h)))) hj.2
  let Y (i : Fin m) (w : DyadicNoise) := ∑ j ∈ S i, Z j w
  have hout : iIndepFun Y dyadicWienerMeasure ∧ ∀ i,
      dyadicWienerMeasure.map (Y i) = gaussianReal 0 ((S i).card * dyadicLength n) :=
    gaussian_disjoint_sums Z hZ (fun i => (dyadic_increment_law n).2 _) S hDisj
  have hImg (i : Fin m) : (S i).image Fin.val = Finset.Ico (k i.castSucc) (k i.succ) := by
    ext j
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · intro hj
      exact ⟨⟨j,hj.2.trans_le (hk (Fin.le_last _))⟩,hj,rfl⟩
  have he (i : Fin m) : X i =ᵐ[dyadicWienerMeasure] Y i := by
    filter_upwards [dyadicGood_ae] with w hw
    change dyadicWienerPath (dyadicTime n (k i.succ)) w -
        dyadicWienerPath (dyadicTime n (k i.castSucc)) w = Y i w
    rw [dyadicWienerPath_grid hw, dyadicWienerPath_grid hw]
    unfold dyadicGridValue
    rw [← Finset.sum_Ico_eq_sub _ (hk (Fin.castSucc_le_succ i)), ← hImg i,
      Finset.sum_image Fin.val_injective.injOn]
  refine ⟨hout.1.congr (fun i => (he i).symm), fun i => ?_⟩
  rw [Measure.map_congr (he i),hout.2 i]
  congr 1
  rw [← Finset.card_image_of_injective (S i) Fin.val_injective, hImg, Nat.card_Ico]
  apply NNReal.coe_injective
  have hi : k i.castSucc ≤ k i.succ := hk (Fin.castSucc_le_succ i)
  have hpos : 0 < (2:ℝ)^n := by positivity
  have hd : (0:ℝ) ≤ (k i.succ : ℝ) - k i.castSucc := sub_nonneg.mpr (by exact_mod_cast hi)
  rw [dyadicTime, dyadicTime, ← sub_div, Real.coe_toNNReal _ (div_nonneg hd hpos.le),
    NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
  simp [dyadicLength, div_eq_mul_inv, inv_pow]

#print axioms dyadicWienerPath_grid
#print axioms dyadicWienerPath_grid_law

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
