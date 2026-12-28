import SixBirdsBH.Singularity.BondiRetirement
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The derivative and integrated loss of the same (2140) stock mass used
in `fractional_bondi_mass_retirement`. The geometric flux identification
is the separate Einstein equation on the matched exterior. -/

open Filter MeasureTheory Set Topology
noncomputable section

namespace SixBirdsBH.Singularity

private def stockMass (b a tubeMass : ℝ) (cutoff sat density : ℝ → ℝ) (v : ℝ) : ℝ :=
  sat v * tubeMass + ∫ r in Ioi b, sat (v * retirementRadialWeight b a cutoff r) * density r

private def stockMassDerivative (b a tubeMass : ℝ) (cutoff sat' density : ℝ → ℝ)
    (v : ℝ) : ℝ :=
  sat' v * tubeMass + ∫ r in Ioi b,
    sat' (v * retirementRadialWeight b a cutoff r) * retirementRadialWeight b a cutoff r * density r

private theorem stock_mass_derivative {b a tubeMass : ℝ}
    {cutoff sat sat' density : ℝ → ℝ} (hA : Measurable (retirementRadialWeight b a cutoff))
    (hdensity : Measurable density)
    (hstock : IntegrableOn (fun r => retirementRadialWeight b a cutoff r * density r) (Ioi b))
    (hsat : ∀ v, HasDerivAt sat (sat' v) v) (hsat' : Continuous sat')
    (hlinear : ∀ v ∈ Icc (0 : ℝ) (1/2), sat v = v)
    (hSatRange : ∀ v ≥ 0, sat v ∈ Icc (0 : ℝ) 1)
    {K : ℝ} (hK : ∀ v, |sat' v| ≤ K) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (stockMass b a tubeMass cutoff sat density)
      (stockMassDerivative b a tubeMass cutoff sat' density v) v := by
  let A := retirementRadialWeight b a cutoff
  let μ := volume.restrict (Ioi b)
  let F (x r : ℝ) := sat (x * A r) * density r
  let F' (x r : ℝ) := sat' (x * A r) * A r * density r
  have hsatc : Continuous sat := continuous_iff_continuousAt.mpr fun x => (hsat x).continuousAt
  have hInt : Integrable (F v) μ := by
    refine (hstock.norm.const_mul (2*v)).mono'
      ((hsatc.measurable.comp (hA.const_mul v)).mul hdensity).aestronglyMeasurable ?_
    refine Eventually.of_forall fun r => ?_
    have hAr : 0 < A r := Real.exp_pos _
    have hb := saturation_le_twice hlinear hSatRange (mul_nonneg hv.le hAr.le)
    change ‖F v r‖ ≤ (2*v)*‖A r * density r‖
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hAr.le]
    calc
      sat (v * A r) * |density r| ≤ (2 * (v * A r)) * |density r| :=
        mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
      _ = _ := by ring
  have hdiff : HasDerivAt (fun x => ∫ r, F x r ∂μ) (∫ r, F' v r ∂μ) v := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (bound := fun r => K * |A r * density r|) univ_mem ?_ hInt ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun x =>
        ((hsatc.measurable.comp (hA.const_mul x)).mul hdensity).aestronglyMeasurable
    · exact (((hsat'.measurable.comp (hA.const_mul v)).mul hA).mul hdensity).aestronglyMeasurable
    · refine Eventually.of_forall fun r x _ => ?_
      simp only [F', Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hK (x * A r)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [Real.norm_eq_abs] using hstock.norm.const_mul K
    · refine Eventually.of_forall fun r x _ => ?_
      simpa only [F, F', id_eq, one_mul, Function.comp_apply] using
        (((hsat (x * A r)).comp x ((hasDerivAt_id x).mul_const (A r))).mul_const (density r))
  exact ((hsat v).mul_const tubeMass).add hdiff

private theorem saturation_data {sat sat' : ℝ → ℝ}
    (hsat : ∀ v, HasDerivAt sat (sat' v) v) (hsat' : Continuous sat')
    (hleft : ∀ v ≤ 1/2, sat v = v) (hright : ∀ v ≥ 1, sat v = 1)
    (hstrict : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < sat' v) :
    (∀ v ≥ 0, sat v ∈ Icc (0 : ℝ) 1) ∧ (∀ v > 0, 0 < sat v) ∧
      (∀ v, 0 ≤ sat' v) ∧ sat' 0 = 1 ∧ ∃ K : ℝ, ∀ v, |sat' v| ≤ K := by
  have hleft' v (hv : v < 1 / 2) : sat' v = 1 := by
    have heq : sat =ᶠ[𝓝 v] id := (eventually_lt_nhds hv).mono fun w hw => hleft w hw.le
    exact (hsat v).unique ((hasDerivAt_id v).congr_of_eventuallyEq heq)
  have hright' v (hv : 1 ≤ v) : sat' v = 0 := by
    have hzero : HasDerivWithinAt sat 0 (Ici v) v :=
      (hasDerivAt_const v (1 : ℝ)).hasDerivWithinAt.congr
        (fun w hw => hright w (hv.trans hw)) (hright v hv)
    rw [← hzero.derivWithin (uniqueDiffWithinAt_Ici v),
      (hsat v).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici v)]
  have hnonneg v : 0 ≤ sat' v := by
    by_cases h : v < 1/2
    · rw [hleft' v h]
      exact zero_le_one
    · by_cases hv : 1 ≤ v
      · exact (hright' v hv).ge
      · exact (hstrict v ⟨by linarith [le_of_not_gt h], lt_of_not_ge hv⟩).le
  have hmon : Monotone sat := monotone_of_deriv_nonneg
    (fun v => (hsat v).differentiableAt) (fun v => (hsat v).deriv.symm ▸ hnonneg v)
  have hsat₀ : sat 0 = 0 := hleft 0 (by norm_num)
  have hsat₁ : sat 1 = 1 := hright 1 le_rfl
  have hsatHalf : sat (1/2) = 1/2 := hleft _ le_rfl
  refine ⟨?_, ?_, hnonneg, hleft' 0 (by norm_num), ?_⟩
  · intro v hv
    refine ⟨hsat₀ ▸ hmon hv, ?_⟩
    by_cases hv₁ : v ≤ 1
    · exact hsat₁ ▸ hmon hv₁
    · exact (hright v (le_of_not_ge hv₁)).le
  · intro v hv
    by_cases h : v ≤ 1/2
    · rwa [hleft v h]
    · exact (show (0:ℝ) < 1/2 by norm_num).trans_le (hsatHalf ▸ hmon (le_of_not_ge h))
  · have hb : BddAbove ((fun v => |sat' v|) '' Icc (1/2 : ℝ) 1) :=
      isCompact_Icc.bddAbove_image hsat'.abs.continuousOn
    obtain ⟨K,hK⟩ := hb
    refine ⟨max 1 K, fun v => ?_⟩
    by_cases hl : v < 1/2
    · simpa only [hleft' v hl, abs_one] using le_max_left (1:ℝ) K
    by_cases hr : 1 ≤ v
    · rw [hright' v hr, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
    exact (hK ⟨v, ⟨le_of_not_gt hl, (lt_of_not_ge hr).le⟩, rfl⟩).trans (le_max_right _ _)

/-- On one fractional-retirement stock, the exact sourced-mass rate follows
by differentiating its full exterior integral. If the old loss or the new
loss is active at each late date, the rate is positive and its integral is
the entire mass on each such cut. -/
theorem fractional_bondi_balance {b a k C tubeMass u₀ lamStar : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hak : a < k) (htube : 0 < tubeMass) (hlamStar : 0 < lamStar)
    {cutoff sat sat' density q q' lam lam' : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (hcutoffOne : ∀ x, cutoff x ≤ 1)
    (hdensity : Measurable density)
    (htail : ∀ r ∈ Ioi b, 0 ≤ density r ∧ density r ≤ C * r ^ (-1 - k))
    (hsat : ∀ v, HasDerivAt sat (sat' v) v) (hsat' : Continuous sat')
    (hleft : ∀ v ≤ 1/2, sat v = v) (hright : ∀ v ≥ 1, sat v = 1)
    (hSatStrict : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < sat' v)
    (hq : ∀ u, 0 < q u) (hqZero : Tendsto q atTop (𝓝 0))
    (hlamLimit : Tendsto lam atTop (𝓝 lamStar))
    (hqDiff : ∀ u ≥ u₀, HasDerivAt q (q' u) u)
    (hlamDiff : ∀ u ≥ u₀, HasDerivAt lam (lam' u) u)
    (hlam : ∀ u ≥ u₀, 0 < lam u)
    (hNonPos : ∀ u ≥ u₀, q' u ≤ 0 ∧ lam' u ≤ 0)
    (hActive : ∀ u ≥ u₀, lam' u < 0 ∨ (q u < 1 ∧ q' u < 0)) :
    let M := fun u => fractionalBondiMass b a tubeMass cutoff sat density (q u) (lam u)
    let L := fun u => -lam' u * stockMass b a tubeMass cutoff sat density (q u) +
      lam u * (-q' u) * stockMassDerivative b a tubeMass cutoff sat' density (q u)
    let MStar := tubeMass + ∫ r in Ioi b, retirementRadialWeight b a cutoff r * density r
    (∀ u ≥ u₀, HasDerivAt M (-L u) u ∧ 0 < L u) ∧ Tendsto M atTop (𝓝 0) ∧
      (∀ u ≥ u₀, IntegrableOn L (Ioi u) ∧ (∫ v in Ioi u, L v) = M u) ∧
      ((∀ᶠ u in atTop, lam u = lamStar ∧ lam' u = 0 ∧ q' u < 0) →
        Tendsto (fun u => L u / (-q' u)) atTop (𝓝 (lamStar * MStar))) := by
  intro M L MStar
  obtain ⟨hSatRange, hSatPos, hSatInc, hSatOne, ⟨K,hK⟩⟩ :=
    saturation_data hsat hsat' hleft hright hSatStrict
  have hlinear v (hv : v ∈ Icc (0 : ℝ) (1/2)) : sat v = v := hleft v hv.2
  let A := retirementRadialWeight b a cutoff
  have hAcont : Continuous A := retirementWeight_continuous hb hcutoff
  have hA r : 0 < A r := Real.exp_pos _
  have hstock := fractional_retirement_weighted_stock hb ha hak hcutoff hcutoffOne hdensity htail
  have hsatm := (continuous_iff_continuousAt.mpr fun x => (hsat x).continuousAt).measurable
  have hderiv u (hu : u₀ ≤ u) : HasDerivAt M (-L u) u := by
    have hF := stock_mass_derivative (tubeMass := tubeMass) hAcont.measurable hdensity hstock hsat hsat'
      hlinear hSatRange hK (hq u)
    have h := (hlamDiff u hu).mul (hF.comp u (hqDiff u hu))
    convert h using 1
    dsimp only [L, Function.comp_apply]
    ring
  have hpos u (hu : u₀ ≤ u) : 0 < L u := by
    have hI : 0 ≤ ∫ r in Ioi b, sat (q u * A r) * density r := by
      apply setIntegral_nonneg measurableSet_Ioi
      exact fun r hr => mul_nonneg (hSatRange _ (mul_pos (hq u) (hA r)).le).1 (htail r hr).1
    have hI' : 0 ≤ ∫ r in Ioi b, sat' (q u * A r) * A r * density r := by
      apply setIntegral_nonneg measurableSet_Ioi
      exact fun r hr => mul_nonneg (mul_nonneg (hSatInc _) (hA r).le)
        (htail r hr).1
    have hF : 0 < stockMass b a tubeMass cutoff sat density (q u) :=
      add_pos_of_pos_of_nonneg (mul_pos (hSatPos _ (hq u)) htube) hI
    have hF' : 0 ≤ stockMassDerivative b a tubeMass cutoff sat' density (q u) :=
      add_nonneg (mul_nonneg (hSatInc _) htube.le) hI'
    obtain ⟨hq'np, hlam'np⟩ := hNonPos u hu
    change 0 < -lam' u * stockMass b a tubeMass cutoff sat density (q u) +
      lam u * (-q' u) * stockMassDerivative b a tubeMass cutoff sat' density (q u)
    rcases hActive u hu with hOld | ⟨hqLt,hNew⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hOld) hF)
        (mul_nonneg (mul_nonneg (hlam u hu).le (neg_nonneg.mpr hq'np)) hF')
    · have hF'pos : 0 < stockMassDerivative b a tubeMass cutoff sat' density (q u) :=
        add_pos_of_pos_of_nonneg (mul_pos (hSatStrict _ ⟨hq u,hqLt⟩) htube) hI'
      exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_nonneg.mpr hlam'np) hF.le)
        (mul_pos (mul_pos (hlam u hu) (neg_pos.mpr hNew)) hF'pos)
  have hZero : Tendsto M atTop (𝓝 0) := by
    simpa [M] using (fractional_bondi_mass_retirement hb ha hak htube (scale := 1)
      one_pos hlamStar hcutoff hcutoffOne hsatm hlinear hSatRange hdensity htail hq hqZero hlamLimit).2.2
  refine ⟨fun u hu => ⟨hderiv u hu, hpos u hu⟩, hZero, ?_, ?_⟩
  · intro u hu
    have hneg v (hv : v ∈ Ici u) : HasDerivAt (fun x => -M x) (L v) v := by
      simpa using (hderiv v (hu.trans hv)).neg
    have hnonneg v (hv : v ∈ Ioi u) : 0 ≤ L v := (hpos v (hu.trans (mem_Ioi.mp hv).le)).le
    have hnegZero : Tendsto (fun v => -M v) atTop (𝓝 0) := by simpa using hZero.neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hneg hnonneg hnegZero, ?_⟩
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hneg hnonneg hnegZero
  · intro hLate
    have hS (r : ℝ) : Tendsto (fun u => sat' (q u * A r)) atTop (𝓝 1) := by
      have hqA : Tendsto (fun u => q u * A r) atTop (𝓝 0) := by
        simpa only [zero_mul] using hqZero.mul_const (A r)
      have h := (hsat'.continuousAt (x := 0)).tendsto.comp hqA
      simpa only [hSatOne, Function.comp_apply] using h
    have hInt : Tendsto (fun u => ∫ r in Ioi b, sat' (q u * A r) * A r * density r)
        atTop (𝓝 (∫ r in Ioi b, A r * density r)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun r => K * |A r * density r|)
        ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun u =>
          (((hsat'.measurable.comp (hAcont.measurable.const_mul (q u))).mul
            hAcont.measurable).mul hdensity).aestronglyMeasurable
      · refine Eventually.of_forall fun u => Eventually.of_forall fun r => ?_
        simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hK _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · simpa only [Real.norm_eq_abs] using hstock.norm.const_mul K
      · exact Eventually.of_forall fun r => by
          simpa only [one_mul] using ((hS r).mul_const (A r)).mul_const (density r)
    have hd : Tendsto (fun u => stockMassDerivative b a tubeMass cutoff sat' density (q u))
        atTop (𝓝 MStar) := by
      change Tendsto (fun u => sat' (q u) * tubeMass + _) atTop (𝓝 MStar)
      have h := ((hsat'.continuousAt (x := 0)).tendsto.comp hqZero).mul_const tubeMass
      simpa only [MStar, hSatOne, one_mul, Function.comp_apply] using h.add hInt
    refine (hd.const_mul lamStar).congr' ?_
    filter_upwards [hLate] with u ⟨hLam,hLam',hq'⟩
    dsimp only [L]
    rw [hLam,hLam',neg_zero,zero_mul,zero_add,mul_right_comm,mul_div_cancel_right₀ _ (ne_of_gt (neg_pos.mpr hq'))]

/-- The final affine branch of the loss clock in (2145) has a strictly
negative derivative and a positive coefficient at its prescribed power. -/
theorem fractional_bondi_power_tail {q q' lam lam' : ℝ → ℝ}
    {U c speed σ lamStar : ℝ} (hc : 0 < c) (hspeed : 0 < speed) (hσ : 0 < σ)
    (hLate : ∀ u > U, q u = (c + speed * (u - U)) ^ (-σ) ∧ lam u = lamStar)
    (hqDiff : ∀ u > U, HasDerivAt q (q' u) u)
    (hlamDiff : ∀ u > U, HasDerivAt lam (lam' u) u) :
    (∀ᶠ u in atTop, lam u = lamStar ∧ lam' u = 0 ∧ q' u < 0) ∧
      Tendsto (fun u => q u / u ^ (-σ)) atTop (𝓝 (speed ^ (-σ))) := by
  have hbase u (hu : U < u) : 0 < c + speed * (u - U) :=
    add_pos hc (mul_pos hspeed (sub_pos.mpr hu))
  constructor
  · filter_upwards [eventually_gt_atTop U] with u hu
    have hEq : q =ᶠ[𝓝 u] fun v => (c + speed * (v - U)) ^ (-σ) :=
      (eventually_gt_nhds hu).mono fun v hv => (hLate v hv).1
    have hLam : lam =ᶠ[𝓝 u] fun _ => lamStar :=
      (eventually_gt_nhds hu).mono fun v hv => (hLate v hv).2
    have hBaseDiff : HasDerivAt (fun v => c + speed * (v - U)) speed u := by
      simpa only [one_mul, mul_one] using (((hasDerivAt_id u).sub_const U).const_mul speed).const_add c
    have hDeriv := (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl (hbase u hu).ne')).comp u hBaseDiff
    have hqEq := (hqDiff u hu).unique (hDeriv.congr_of_eventuallyEq hEq)
    have hLam' := (hlamDiff u hu).unique ((hasDerivAt_const u lamStar).congr_of_eventuallyEq hLam)
    refine ⟨(hLate u hu).2, hLam', ?_⟩
    rw [hqEq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hσ)
      (Real.rpow_pos_of_pos (hbase u hu) _)) hspeed
  · have hi : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hRatio : Tendsto (fun u => (c + speed * (u - U))/u) atTop (𝓝 speed) := by
      have h := (hi.const_mul (c - speed*U)).const_add speed
      refine (by simpa only [mul_zero, add_zero] using h :
        Tendsto (fun u : ℝ => speed + (c - speed*U)*u⁻¹) atTop (𝓝 speed)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
      ring
    refine ((Real.continuousAt_rpow_const speed (-σ) (Or.inl hspeed.ne')).tendsto.comp hRatio).congr' ?_
    filter_upwards [eventually_gt_atTop U, eventually_gt_atTop (0 : ℝ)] with u hU hu
    simp only [Function.comp_apply, Real.div_rpow (hbase u hU).le hu.le, (hLate u hU).1]

#print axioms fractional_bondi_balance
#print axioms fractional_bondi_power_tail

end SixBirdsBH.Singularity
