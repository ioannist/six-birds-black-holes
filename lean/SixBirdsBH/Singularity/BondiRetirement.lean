import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bondi mass on the fractional-retirement exterior. The radial weight
and mass are those of (2140). The density is the derivative of the held
stock mass, whose positive tail has order `r^(-1-k)`. -/

open Filter MeasureTheory Set Topology

noncomputable section

namespace SixBirdsBH.Singularity

/-- The radial growth uses the same fixed cutoff as the exterior metric.
The denominator is extended constantly below the tube, outside the
physical integration domain. -/
def retirementRadialWeight (b a : ℝ) (cutoff : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (a * ∫ s in b..r, cutoff (s / b) / max b s)

theorem retirementWeight_continuous {b a : ℝ} (hb : 0 < b)
    {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff) :
    Continuous (retirementRadialWeight b a cutoff) := by
  have hg : Continuous fun s : ℝ => cutoff (s / b) / max b s :=
    (hcutoff.comp (continuous_id.div_const b)).div (continuous_const.max continuous_id)
      fun s => ne_of_gt (hb.trans_le (le_max_left b s))
  exact Real.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.continuous_primitive hg.intervalIntegrable b))

/-- Integrability of the actual weighted radial stock follows from the
strict inequality between the retirement growth and the stock tail. -/
theorem fractional_retirement_weighted_stock {b a k C : ℝ} (hb : 0 < b)
    (ha : 0 ≤ a) (hak : a < k) {cutoff density : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (hcutoffOne : ∀ x, cutoff x ≤ 1)
    (hdensity : Measurable density)
    (htail : ∀ r ∈ Ioi b, 0 ≤ density r ∧ density r ≤ C * r ^ (-1 - k)) :
    IntegrableOn (fun r => retirementRadialWeight b a cutoff r * density r) (Ioi b) := by
  have hg : Continuous fun s : ℝ => cutoff (s / b) / max b s :=
    (hcutoff.comp (continuous_id.div_const b)).div (continuous_const.max continuous_id)
      fun s => ne_of_gt (hb.trans_le (le_max_left b s))
  have hbound : ∀ r ∈ Ioi b, retirementRadialWeight b a cutoff r ≤ (r / b) ^ a := by
    intro r hr
    have hbr : b < r := hr
    have hr0 : 0 < r := hb.trans hbr
    have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume b r :=
      (continuousOn_id.inv₀ (fun s hs => ne_of_gt (hb.trans_le
        ((uIcc_of_le hbr.le ▸ hs : s ∈ Icc b r).1)))).intervalIntegrable
    have hiLe := intervalIntegral.integral_mono_on hbr.le (hg.intervalIntegrable b r) hi
      (fun s hs => by
        rw [max_eq_right hs.1, ← one_div]
        exact div_le_div_of_nonneg_right (hcutoffOne _) (hb.trans_le hs.1).le)
    rw [integral_inv_of_pos hb hr0] at hiLe
    unfold retirementRadialWeight
    rw [Real.rpow_def_of_pos (div_pos hr0 hb), mul_comm (Real.log (r / b))]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hiLe ha)
  have hint : IntegrableOn (fun r : ℝ => (C / b ^ a) * r ^ (a - 1 - k)) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 - k < -1) hb).const_mul _
  refine hint.mono' (((retirementWeight_continuous hb hcutoff).measurable.mul
    hdensity).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hb.trans hr
  have hA : 0 < retirementRadialWeight b a cutoff r := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (htail r hr).1)]
  calc
    _ ≤ (r / b) ^ a * (C * r ^ (-1 - k)) :=
      mul_le_mul (hbound r hr) (htail r hr).2 (htail r hr).1 (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.div_rpow hr0.le hb.le, ← show a + (-1 - k) = a - 1 - k by ring,
        Real.rpow_add hr0]
      ring

private theorem retirementWeight_tends_to_infinity {b a : ℝ}
    (hb : 0 < b) (ha : 0 < a) {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff)
    (hcutoffTail : ∀ x ≥ 3, cutoff x = 1) :
    Tendsto (retirementRadialWeight b a cutoff) atTop atTop := by
  let g := fun s : ℝ => cutoff (s / b) / max b s
  have hg : Continuous g :=
    (hcutoff.comp (continuous_id.div_const b)).div (continuous_const.max continuous_id)
      fun s => ne_of_gt (hb.trans_le (le_max_left b s))
  have hb3 : 0 < 3*b := by positivity
  have hbase : Tendsto (fun r : ℝ => r / (3*b)) atTop atTop :=
    tendsto_id.atTop_div_const hb3
  have hpow := (tendsto_rpow_atTop ha).comp hbase
  have hprod := hpow.const_mul_atTop (Real.exp_pos (a * ∫ s in b..3*b, g s))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3*b)] with r hr
  have htail : (∫ s in 3*b..r, g s) = Real.log (r / (3*b)) := by
    rw [← integral_inv_of_pos hb3 (hb3.trans_le hr)]
    refine intervalIntegral.integral_congr ?_
    intro s hs
    rw [uIcc_of_le hr] at hs
    change cutoff (s / b) / max b s = s⁻¹
    rw [hcutoffTail _ ((le_div_iff₀ hb).2 hs.1), max_eq_right (by linarith [hs.1]), one_div]
  change Real.exp (a * ∫ s in b..3*b, g s) * (r / (3*b)) ^ a =
    Real.exp (a * ∫ s in b..r, g s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable b (3*b))
      (hg.intervalIntegrable (3*b) r), htail, mul_add, Real.exp_add,
    Real.rpow_def_of_pos (div_pos (hb3.trans_le hr) hb3), mul_comm (Real.log (r / (3*b)))]

/-- Every fixed positive retirement parameter leaves the lapse exactly
stock sufficiently far out. This is equality on the whole integration
tail, not a local limit through the moving transition. -/
theorem fractional_far_lapse_eq_stock {b a q : ℝ} (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    {cutoff sat stockSlope : ℝ → ℝ} (hcutoff : Continuous cutoff)
    (hcutoffTail : ∀ x ≥ 3, cutoff x = 1) (hsatTail : ∀ x ≥ 1, sat x = 1) :
    ∀ᶠ r in atTop,
      Real.exp (-(∫ s in Ioi r, sat (q * retirementRadialWeight b a cutoff s) * stockSlope s)) =
        Real.exp (-(∫ s in Ioi r, stockSlope s)) := by
  have hA := (retirementWeight_tends_to_infinity hb ha hcutoff hcutoffTail).const_mul_atTop hq
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hA.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop R] with r hr
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [hsatTail _ (hR s (hr.trans hs.le)), one_mul]

/-- Mass inside a finite radius on the settled outgoing chart. -/
def fractionalEnclosedMass (b a tubeMass : ℝ) (cutoff sat density : ℝ → ℝ)
    (q lam r : ℝ) : ℝ :=
  lam * (sat q * tubeMass + ∫ s in Ioc b r, sat (q * retirementRadialWeight b a cutoff s) * density s)

/-- The full exterior mass at the same retarded time and normalization. -/
def fractionalBondiMass (b a tubeMass : ℝ) (cutoff sat density : ℝ → ℝ)
    (q lam : ℝ) : ℝ :=
  lam * (sat q * tubeMass + ∫ s in Ioi b, sat (q * retirementRadialWeight b a cutoff s) * density s)

theorem saturation_le_twice {sat : ℝ → ℝ}
    (hlinear : ∀ x ∈ Icc (0 : ℝ) (1/2), sat x = x)
    (hsat : ∀ x ≥ 0, sat x ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sat x ∧ sat x ≤ 2*x := by
  refine ⟨(hsat x hx).1, ?_⟩
  by_cases h : x ≤ 1/2
  · rw [hlinear x ⟨hx, h⟩]
    linarith
  · exact (hsat x hx).2.trans (by linarith)

/-- The saturated profile is integrable on the full exterior at each
fixed finite retarded date. The limit in areal radius gives the same
mass as the infinite exterior integral. -/
theorem fractional_enclosed_mass_tends_to_bondi {b a k C tubeMass q lam : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hak : a < k) (hq : 0 < q)
    {cutoff sat density : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (hcutoffOne : ∀ x, cutoff x ≤ 1)
    (hsatMeas : Measurable sat)
    (hlinear : ∀ x ∈ Icc (0 : ℝ) (1/2), sat x = x)
    (hsat : ∀ x ≥ 0, sat x ∈ Icc (0 : ℝ) 1)
    (hdensity : Measurable density)
    (htail : ∀ r ∈ Ioi b, 0 ≤ density r ∧ density r ≤ C * r ^ (-1 - k)) :
    Tendsto (fractionalEnclosedMass b a tubeMass cutoff sat density q lam) atTop
      (𝓝 (fractionalBondiMass b a tubeMass cutoff sat density q lam)) := by
  let A := retirementRadialWeight b a cutoff
  have hA (r : ℝ) : 0 < A r := Real.exp_pos _
  have hAm := (retirementWeight_continuous hb hcutoff (a := a)).measurable
  have hInt : IntegrableOn (fun s => sat (q * A s) * density s) (Ioi b) := by
    have hint := fractional_retirement_weighted_stock hb ha hak hcutoff hcutoffOne hdensity htail
    refine (hint.const_mul (2*q)).mono'
      (((hsatMeas.comp (measurable_const.mul hAm)).mul hdensity).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hS := saturation_le_twice hlinear hsat (mul_nonneg hq.le (hA r).le)
    have hp := (htail r hr).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS.1 hp)]
    exact (mul_le_mul_of_nonneg_right hS.2 hp).trans_eq (by ring)
  have hUnion : (⋃ r : ℝ, Ioc b r) = Ioi b := by
    ext r
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨r, h, le_rfl⟩⟩
  have h := tendsto_setIntegral_of_monotone
    (μ := volume) (s := fun r : ℝ => Ioc b r)
    (fun _ => measurableSet_Ioc) (fun _ _ hrs => Ioc_subset_Ioc_right hrs)
    (hUnion ▸ hInt)
  rw [hUnion] at h
  exact tendsto_const_nhds.mul (tendsto_const_nhds.add h)

/-- Along the prescribed retarded schedule, the normalized mass divided
by the shrinking loss parameter converges to the full weighted stock.
In particular the Bondi mass tends to zero, also in physical units. -/
theorem fractional_bondi_mass_retirement {b a k C tubeMass scale lamStar : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hak : a < k) (htube : 0 < tubeMass)
    (hscale : 0 < scale) (hlamStar : 0 < lamStar)
    {cutoff sat density q lam : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (hcutoffOne : ∀ x, cutoff x ≤ 1)
    (hsatMeas : Measurable sat)
    (hlinear : ∀ x ∈ Icc (0 : ℝ) (1/2), sat x = x)
    (hsat : ∀ x ≥ 0, sat x ∈ Icc (0 : ℝ) 1)
    (hdensity : Measurable density)
    (htail : ∀ r ∈ Ioi b, 0 ≤ density r ∧ density r ≤ C * r ^ (-1 - k))
    (hq : ∀ u, 0 < q u) (hqZero : Tendsto q atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 lamStar)) :
    let MStar := tubeMass + ∫ r in Ioi b, retirementRadialWeight b a cutoff r * density r
    let mass := fun u => scale * fractionalBondiMass b a tubeMass cutoff sat density (q u) (lam u)
    0 < scale * lamStar * MStar ∧
      Tendsto (fun u => mass u / q u) atTop (𝓝 (scale * lamStar * MStar)) ∧
      Tendsto mass atTop (𝓝 0) := by
  let A := retirementRadialWeight b a cutoff
  let μ := volume.restrict (Ioi b)
  let F (u r : ℝ) := sat (q u * A r) / q u * density r
  have hA (r : ℝ) : 0 < A r := Real.exp_pos _
  have hAm := (retirementWeight_continuous hb hcutoff (a := a)).measurable
  have hI := fractional_retirement_weighted_stock hb ha hak hcutoff hcutoffOne hdensity htail
  have hF : Tendsto (fun u => ∫ r, F u r ∂μ) atTop (𝓝 (∫ r, A r * density r ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => 2 * (A r * density r))
      (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_) (hI.const_mul 2)
      (Eventually.of_forall fun r => ?_)
    · exact (((hsatMeas.comp (measurable_const.mul hAm)).div_const (q u)).mul
        hdensity).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have h := saturation_le_twice hlinear hsat (mul_nonneg (hq u).le (hA r).le)
      have hp := (htail r hr).1
      have hdiv : sat (q u * A r) / q u ≤ 2 * A r :=
        (div_le_iff₀ (hq u)).2 (h.2.trans_eq (by ring))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg h.1 (hq u).le) hp)]
      exact (mul_le_mul_of_nonneg_right hdiv hp).trans_eq (by ring)
    · have hsmall := (hqZero.mul tendsto_const_nhds (g := fun _ : ℝ => A r)).eventually_lt_const
        (show (0 : ℝ) * A r < 1 / 2 by simp)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall] with u hu
      unfold F
      rw [hlinear _ ⟨mul_nonneg (hq u).le (hA r).le, hu.le⟩,
        mul_div_cancel_left₀ _ (hq u).ne']
  have hTube : Tendsto (fun u => sat (q u) / q u * tubeMass) atTop (𝓝 tubeMass) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hqZero.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with u hu
    rw [hlinear _ ⟨(hq u).le, hu.le⟩, div_self (hq u).ne', one_mul]
  have hnormalized : Tendsto
      (fun u => scale * fractionalBondiMass b a tubeMass cutoff sat density (q u) (lam u) / q u)
      atTop (𝓝 (scale * lamStar * (tubeMass + ∫ r, A r * density r ∂μ))) := by
    refine (tendsto_const_nhds.mul hlam |>.mul (hTube.add hF)).congr' (Eventually.of_forall fun u => ?_)
    change scale * lam u * (sat (q u) / q u * tubeMass + ∫ r, F u r ∂μ) = _
    have hrew : (∫ r, F u r ∂μ) = (∫ r, sat (q u * A r) * density r ∂μ) / q u := by
      rw [← integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by dsimp [F]; ring)
    rw [hrew]
    unfold fractionalBondiMass
    change _ = scale * (lam u * (sat (q u) * tubeMass + ∫ r, sat (q u * A r) * density r ∂μ)) / q u
    ring
  have hstockNonneg : 0 ≤ ∫ r, A r * density r ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact mul_nonneg (hA r).le (htail r hr).1
  refine ⟨mul_pos (mul_pos hscale hlamStar) (by linarith), hnormalized, ?_⟩
  simpa only [mul_zero] using (hnormalized.mul hqZero).congr'
    (Eventually.of_forall fun u => div_mul_cancel₀ _ (hq u).ne')

#print axioms fractional_retirement_weighted_stock
#print axioms fractional_far_lapse_eq_stock
#print axioms fractional_enclosed_mass_tends_to_bondi
#print axioms fractional_bondi_mass_retirement

end SixBirdsBH.Singularity
