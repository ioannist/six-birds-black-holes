import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Strict logarithmic energy on the zero-mass difference of probability laws.
The triangular kernel is an integral of overlapping sliding intervals.
Integrating over interval lengths and taking the logarithmic limit gives
a positive representation without assuming compact support. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.LogEnergyOverlap
open MeasureTheory Set Filter
open scoped ENNReal

/-- The nonzero overlap length of intervals of length r. -/
def overlap (r : ℝ) (p : ℝ × ℝ) : ℝ := max 0 (r - |p.1-p.2|)

private def inWindow (r : ℝ) (p : ℝ × ℝ) : Set ℝ :=
  Ioc (p.1-r) p.1 ∩ Ioc (p.2-r) p.2

private theorem window_measurable (r : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ inWindow r p.1} := by
  change MeasurableSet ({p : (ℝ × ℝ) × ℝ | p.1.1-r < p.2} ∩
    {p | p.2 ≤ p.1.1} ∩ ({p | p.1.2-r < p.2} ∩ {p | p.2 ≤ p.1.2}))
  exact ((measurableSet_lt (measurable_fst.fst.sub_const _) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)).inter
    ((measurableSet_lt (measurable_fst.snd.sub_const _) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd))

private theorem window_volume (r : ℝ) (p : ℝ × ℝ) :
    volume (inWindow r p) = ENNReal.ofReal (overlap r p) := by
  unfold inWindow overlap
  rw [Ioc_inter_Ioc,Real.volume_Ioc]
  rcases le_total p.1 p.2 with h|h
  · rw [min_eq_left h,max_eq_right (sub_le_sub_right h _),abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le, max_eq_right]
    congr 1
    ring
  · rw [min_eq_right h,max_eq_left (sub_le_sub_right h _),abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le, max_eq_right]
    congr 1
    ring

private theorem cross_window (r : ℝ) (z : ℝ) :
    {p : ℝ × ℝ | z ∈ inWindow r p} = Ico z (z+r) ×ˢ Ico z (z+r) := by
  ext p
  change (p.1-r < z ∧ z ≤ p.1) ∧ (p.2-r < z ∧ z ≤ p.2) ↔
    (z ≤ p.1 ∧ p.1 < z+r) ∧ (z ≤ p.2 ∧ p.2 < z+r)
  constructor <;> intro H <;> exact ⟨⟨by linarith [H.1.1,H.1.2],by linarith [H.1.1,H.1.2]⟩,
    ⟨by linarith [H.2.1,H.2.2],by linarith [H.2.1,H.2.2]⟩⟩

/-- Integrating the cross-kernel on the original product law is exactly
the integral of the product of the two sliding interval masses. -/
theorem overlap_lintegral (r : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    (∫⁻ p, ENNReal.ofReal (overlap r p) ∂(μ : Measure ℝ).prod (ν : Measure ℝ)) =
    ∫⁻ z, (μ : Measure ℝ) (Ico z (z+r)) * (ν : Measure ℝ) (Ico z (z+r)) := by
  let A := {p : (ℝ × ℝ) × ℝ | p.2 ∈ inWindow r p.1}
  let f (p : ℝ × ℝ) (z : ℝ) := A.indicator (fun _ => (1:ℝ≥0∞)) (p,z)
  have hA : MeasurableSet A := window_measurable r
  have hf : Measurable (Function.uncurry f) := measurable_const.indicator hA
  have h₁ (p : ℝ × ℝ) : (∫⁻ z, f p z) = ENNReal.ofReal (overlap r p) := by
    change (∫⁻ z, (inWindow r p).indicator (fun _ => 1) z) = _
    have hm : MeasurableSet (inWindow r p) := measurableSet_Ioc.inter measurableSet_Ioc
    rw [lintegral_indicator hm,lintegral_const,
      one_mul,Measure.restrict_apply_univ,window_volume]
  have h₂ (z : ℝ) :
      (∫⁻ p, f p z ∂(μ : Measure ℝ).prod (ν : Measure ℝ)) =
      (μ : Measure ℝ) (Ico z (z+r)) * (ν : Measure ℝ) (Ico z (z+r)) := by
    change (∫⁻ p, {p : ℝ × ℝ | z ∈ inWindow r p}.indicator (fun _ => 1) p
      ∂(μ : Measure ℝ).prod (ν : Measure ℝ)) = _
    rw [cross_window,lintegral_indicator (measurableSet_Ico.prod measurableSet_Ico),
      lintegral_const,one_mul,Measure.restrict_apply_univ,Measure.prod_prod]
  simp_rw [← h₁,← h₂]
  exact lintegral_lintegral_swap hf.aemeasurable

private def windowMass (r z : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  (μ : Measure ℝ).real (Ico z (z+r))

private theorem window_meas (r : ℝ) (μ : ProbabilityMeasure ℝ) :
    Measurable (fun z => (μ : Measure ℝ) (Ico z (z+r))) := by
  let S := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 < p.1+r}
  have hS : MeasurableSet S := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.add_const r))
  exact measurable_measure_prodMk_left hS

private theorem overlap_cont (r : ℝ) : Continuous (overlap r) := by
  unfold overlap
  fun_prop

theorem overlap_integrable (r : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    Integrable (overlap r) ((μ : Measure ℝ).prod (ν : Measure ℝ)) := by
  apply Integrable.of_bound (overlap_cont r).aestronglyMeasurable (max 0 r)
  apply Eventually.of_forall
  intro p
  unfold overlap
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le_max_left 0 (sub_le_self _ (abs_nonneg _))

private theorem window_cross_integrable (r : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun z => windowMass r z μ * windowMass r z ν) := by
  have hm := (window_meas r μ).mul (window_meas r ν)
  have ht : (∫⁻ z, (μ : Measure ℝ) (Ico z (z+r)) * (ν : Measure ℝ) (Ico z (z+r))) ≠ ⊤ := by
    rw [← overlap_lintegral]
    exact (overlap_integrable r μ ν).lintegral_lt_top.ne
  simpa only [ENNReal.toReal_mul,windowMass,Measure.real] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht

private theorem window_cross_eq (r : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    (∫ p, overlap r p ∂(μ : Measure ℝ).prod (ν : Measure ℝ)) =
    ∫ z, windowMass r z μ * windowMass r z ν := by
  have hm := (window_meas r μ).mul (window_meas r ν)
  have htop : ∀ᵐ z : ℝ ∂volume,
      (μ : Measure ℝ) (Ico z (z+r)) * (ν : Measure ℝ) (Ico z (z+r)) < ⊤ :=
    .of_forall fun _ => ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (f:=overlap r) (.of_forall fun p => le_max_left _ _)
    (overlap_cont r).aestronglyMeasurable,overlap_lintegral]
  simpa only [ENNReal.toReal_mul,windowMass,Measure.real] using (integral_toReal hm.aemeasurable htop).symm

/-- The triangular kernel has nonnegative quadratic form on the difference
of any two probability laws on the full real line. -/
theorem overlap_energy (r : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    (∫ p, overlap r p ∂(μ : Measure ℝ).prod (μ : Measure ℝ)) +
      (∫ p, overlap r p ∂(ν : Measure ℝ).prod (ν : Measure ℝ)) -
      2*(∫ p, overlap r p ∂(μ : Measure ℝ).prod (ν : Measure ℝ)) =
    ∫ z, (windowMass r z μ-windowMass r z ν)^2 := by
  simp_rw [window_cross_eq]
  let X (z : ℝ) := windowMass r z μ * windowMass r z μ
  let Y (z : ℝ) := windowMass r z ν * windowMass r z ν
  let Z (z : ℝ) := windowMass r z μ * windowMass r z ν
  change (∫ z, X z) + (∫ z, Y z) - 2*(∫ z, Z z) = _
  rw [← integral_const_mul,← integral_add (window_cross_integrable r μ μ) (window_cross_integrable r ν ν)]
  calc _ = ∫ z, (X z+Y z)-2*Z z :=
         (integral_sub ((window_cross_integrable r μ μ).add (window_cross_integrable r ν ν))
           ((window_cross_integrable r μ ν).const_mul _)).symm
       _ = _ := integral_congr_ae (.of_forall fun z => by unfold X Y Z; ring)

#print axioms overlap_energy
open Filter
open scoped Topology

private def truncated (ε R d : ℝ) :=
  ∫ r in ε..R, max 0 (r-d)/r^2

private theorem truncated_formula {ε R d : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    truncated ε R d =
      if R ≤ d then 0 else
        Real.log (R/max ε d) + d/R - d/(max ε d) := by
  let s := max ε d
  have hs : 0 < s := hε.trans_le (le_max_left _ _)
  have hc : ContinuousOn (fun r : ℝ => max 0 (r-d)/r^2) (Ici ε) := by
    apply (continuous_const.max (continuous_id.sub continuous_const)).continuousOn.div
      (continuous_id.pow 2).continuousOn
    intro x hx
    exact pow_ne_zero _ (hε.trans_le hx).ne'
  have zero_below (u v : ℝ) (huv : u ≤ v) (hv : v ≤ d) :
      (∫ r in u..v, max 0 (r-d)/r^2) = 0 := by
    calc _ = ∫ _r : ℝ in u..v, (0:ℝ) := by
           apply intervalIntegral.integral_congr
           intro x hx
           rw [uIcc_of_le huv] at hx
           change max 0 (x-d)/x^2 = 0
           rw [max_eq_left (sub_nonpos.mpr (hx.2.trans hv)),zero_div]
         _ = _ := intervalIntegral.integral_zero
  by_cases hd : R ≤ d
  · rw [if_pos hd]
    exact zero_below ε R hR hd
  · have hsR : s ≤ R := max_le hR (le_of_not_ge hd)
    have hεs : ε ≤ s := le_max_left _ _
    have hI₀ : IntervalIntegrable (fun r : ℝ => max 0 (r-d)/r^2) volume ε s :=
      (hc.mono (by intro x hx; exact (uIcc_of_le hεs ▸ hx).1)).intervalIntegrable
    have hI₁ : IntervalIntegrable (fun r : ℝ => max 0 (r-d)/r^2) volume s R :=
      (hc.mono (by intro x hx; exact hεs.trans (uIcc_of_le hsR ▸ hx).1)).intervalIntegrable
    unfold truncated
    rw [if_neg hd,← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
    have hZ : (∫ r in ε..s, max 0 (r-d)/r^2) = 0 := by
      by_cases h : d ≤ ε
      · simp [s,max_eq_left h]
      · exact zero_below ε s hεs (max_le (le_of_not_ge h) le_rfl)
    rw [hZ,zero_add]
    have hE : (∫ r in s..R, max 0 (r-d)/r^2) =
        ∫ r in s..R, (r-d)/r^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hsR] at hx
      change max 0 (x-d)/x^2 = (x-d)/x^2
      rw [max_eq_right (sub_nonneg.mpr ((le_max_right ε d).trans hx.1))]
    rw [hE]
    have hp (x : ℝ) (hx : x ∈ uIcc s R) : 0 < x := by
      rw [uIcc_of_le hsR] at hx
      exact hs.trans_le hx.1
    have hderiv (x : ℝ) (hx : x ∈ uIcc s R) :
        HasDerivAt (fun r => Real.log r + d/r) ((x-d)/x^2) x := by
      have h := (hp x hx).ne'
      convert ((Real.hasDerivAt_log h).add ((hasDerivAt_const x d).div (hasDerivAt_id x) h)) using 1
      simp only [zero_mul,zero_sub,mul_one,id_eq]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · rw [Real.log_div (hs.trans_le hsR).ne' hs.ne']
      ring
    · exact (ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
        (continuous_id.pow 2).continuousOn (fun x hx => pow_ne_zero _ (hp x hx).ne')).intervalIntegrable

private def centeredKernel (ε R d : ℝ) := truncated ε R d - truncated ε R 1

private theorem inside_formula {ε R d : ℝ} (hε : 0 < ε) (he : ε ≤ min d 1)
    (hR : max d 1 < R) :
    centeredKernel ε R d = -Real.log d + (d-1)/R := by
  have hd : 0 < d := hε.trans_le (he.trans (min_le_left _ _))
  have hr : ε ≤ R := (he.trans (min_le_left _ _)).trans ((le_max_left _ _).trans hR.le)
  unfold centeredKernel
  rw [truncated_formula hε hr,truncated_formula hε hr,
    if_neg (not_le_of_gt ((le_max_left _ _).trans_lt hR)),
    if_neg (not_le_of_gt ((le_max_right _ _).trans_lt hR)),
    max_eq_right (he.trans (min_le_left _ _)),max_eq_right (he.trans (min_le_right _ _)),
    Real.log_div (hd.trans_le ((le_max_left _ _).trans hR.le)).ne' hd.ne',
    Real.log_div (zero_lt_one.trans ((le_max_right _ _).trans_lt hR)).ne' one_ne_zero,
    Real.log_one,div_self hd.ne',div_self one_ne_zero]
  ring
private theorem cut_integrable_on {l u d : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    IntervalIntegrable (fun r : ℝ => (max 0 (r-d)-max 0 (r-1))/r^2) volume l u := by
  apply ContinuousOn.intervalIntegrable
  apply ((continuous_const.max (continuous_id.sub continuous_const)).sub
    (continuous_const.max (continuous_id.sub continuous_const))).continuousOn.div
    (continuous_id.pow 2).continuousOn
  intro r hr
  exact pow_ne_zero _ (hl.trans_le (uIcc_of_le hlu ▸ hr).1).ne'

private theorem cut_eq_integral {l u d : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    centeredKernel l u d = ∫ r in l..u, (max 0 (r-d)-max 0 (r-1))/r^2 := by
  have hi (a : ℝ) : IntervalIntegrable (fun r : ℝ => max 0 (r-a)/r^2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    apply (continuous_const.max (continuous_id.sub continuous_const)).continuousOn.div
      (continuous_id.pow 2).continuousOn
    intro r hr
    exact pow_ne_zero _ (hl.trans_le (uIcc_of_le hlu ▸ hr).1).ne'
  unfold centeredKernel truncated
  rw [← intervalIntegral.integral_sub (hi d) (hi 1)]
  apply intervalIntegral.integral_congr
  intro r _
  exact (sub_div _ _ _).symm

private theorem abs_cut_eq {l u d : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    |centeredKernel l u d| = ∫ r in l..u, abs ((max 0 (r-d)-max 0 (r-1))/r^2) := by
  rw [cut_eq_integral hl hlu]
  let f (r : ℝ) := (max 0 (r-d)-max 0 (r-1))/r^2
  rcases le_total d 1 with h|h
  · have hn (r : ℝ) : 0 ≤ f r :=
      div_nonneg (sub_nonneg.mpr (max_le_max_left 0 (sub_le_sub_left h _))) (sq_nonneg _)
    change |∫ r in l..u, f r| = ∫ r in l..u, |f r|
    simp_rw [abs_of_nonneg (hn _)]
    exact abs_of_nonneg (intervalIntegral.integral_nonneg hlu fun r _ => hn r)
  · have hn (r : ℝ) : f r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le_max_left 0 (sub_le_sub_left h _))) (sq_nonneg _)
    change |∫ r in l..u, f r| = ∫ r in l..u, |f r|
    simp_rw [abs_of_nonpos (hn _),intervalIntegral.integral_neg]
    have H : 0 ≤ ∫ r in l..u, -f r :=
      intervalIntegral.integral_nonneg hlu (fun r _ => neg_nonneg.mpr (hn r))
    rw [intervalIntegral.integral_neg] at H
    exact abs_of_nonpos (neg_nonneg.mp H)

private theorem centered_bound {l u d : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hd : 0 < d) :
    |centeredKernel l u d| ≤ |Real.log d| := by
  let a := min l (min d 1)
  let b := max u (max d 1)+1
  have ha : 0 < a := lt_min hl (lt_min hd zero_lt_one)
  have hal : a ≤ l := min_le_left _ _
  have hub : u ≤ b := by dsimp [b]; linarith [le_max_left u (max d 1)]
  have hab : a ≤ b := hal.trans (hlu.trans hub)
  have hdb : max d 1 < b := by dsimp [b]; linarith [le_max_right u (max d 1)]
  have hI := (cut_integrable_on (d:=d) ha hab).abs
  have hh : |centeredKernel l u d| ≤ |centeredKernel a b d| := by
    rw [abs_cut_eq hl hlu, abs_cut_eq ha hab]
    exact intervalIntegral.integral_mono_interval hal hlu hub (.of_forall fun _ => abs_nonneg _) hI
  refine hh.trans ?_
  rw [inside_formula ha (min_le_right _ _) hdb]
  have hb : 0 < b := ha.trans_le hab
  rcases le_total d 1 with h|h
  · have hlog := Real.log_nonpos hd.le h
    have hc : 0 ≤ centeredKernel a b d := by
      rw [cut_eq_integral ha hab]
      exact intervalIntegral.integral_nonneg hab fun r _ =>
        div_nonneg (sub_nonneg.mpr (max_le_max_left 0 (sub_le_sub_left h _))) (sq_nonneg _)
    rw [inside_formula ha (min_le_right _ _) hdb] at hc
    rw [abs_of_nonneg hc,abs_of_nonpos hlog]
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le]
  · have hlog := Real.log_nonneg h
    have hc : centeredKernel a b d ≤ 0 := by
      rw [cut_eq_integral ha hab]
      have H : 0 ≤ ∫ r in a..b, -((max 0 (r-d)-max 0 (r-1))/r^2) :=
        intervalIntegral.integral_nonneg hab (fun r _ => neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le_max_left 0 (sub_le_sub_left h _))) (sq_nonneg r)))
      rw [intervalIntegral.integral_neg] at H
      exact neg_nonneg.mp H
    rw [inside_formula ha (min_le_right _ _) hdb] at hc
    rw [abs_of_nonpos hc,abs_of_nonneg hlog]
    linarith [div_nonneg (sub_nonneg.mpr h) hb.le]

private def outerRadius (n : ℕ) : ℝ := (n:ℝ)+1

private theorem radius_one (n : ℕ) : 1 ≤ outerRadius n := by unfold outerRadius; exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem centered_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => centeredKernel (outerRadius n)⁻¹ (outerRadius n) d) atTop
      (𝓝 (-Real.log d)) := by
  have hsmall : Tendsto (fun n => (outerRadius n)⁻¹) atTop (𝓝 0) := by
    simpa [outerRadius,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hlarge : Tendsto outerRadius atTop atTop := by
    unfold outerRadius
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlimit : Tendsto (fun n => -Real.log d + (d-1)/(outerRadius n)) atTop
      (𝓝 (-Real.log d)) := by
    simpa [div_eq_mul_inv] using (hsmall.const_mul (d-1)).const_add (-Real.log d)
  apply hlimit.congr'
  filter_upwards [hsmall.eventually_lt_const (lt_min hd zero_lt_one),
    hlarge.eventually_gt_atTop (max d 1)] with n hn hm
  exact (inside_formula (inv_pos.mpr (zero_lt_one.trans_le (radius_one _))) hn.le hm).symm
private def productMeasure (μ ν : ProbabilityMeasure ℝ) : Measure (ℝ × ℝ) :=
  (μ : Measure ℝ).prod (ν : Measure ℝ)

private theorem truncation_fubini {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (μ ν : ProbabilityMeasure ℝ) :
    (∫ p, truncated l u |p.1-p.2| ∂productMeasure μ ν) =
    ∫ r in l..u, (∫ p, overlap r p ∂productMeasure μ ν)/r^2 := by
  let m := productMeasure μ ν
  let η := volume.restrict (Ioc l u)
  let f (z : ℝ × (ℝ × ℝ)) := overlap z.1 z.2/z.1^2
  haveI : IsProbabilityMeasure m := by dsimp [m,productMeasure]; infer_instance
  haveI : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hf : Measurable f := by unfold f overlap; fun_prop
  have hi : Integrable f (η.prod m) := by
    apply Integrable.of_bound hf.aestronglyMeasurable (1/l)
    have hη : ∀ᵐ r ∂η, r ∈ Ioc l u := ae_restrict_mem measurableSet_Ioc
    have H : ∀ᵐ z ∂η.prod m, z.1 ∈ Ioc l u :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr (hη.mono fun _ hr => .of_forall fun _ => hr)
    filter_upwards [H] with z hz
    have hr : 0 < z.1 := hl.trans hz.1
    change |max 0 (z.1 - |z.2.1-z.2.2|)/z.1^2| ≤ _
    rw [abs_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg _))]
    calc f z ≤ z.1/z.1^2 := div_le_div_of_nonneg_right
           (max_le hr.le (sub_le_self _ (abs_nonneg _))) (sq_nonneg _)
         _ = 1/z.1 := by field_simp
         _ ≤ 1/l := one_div_le_one_div_of_le hl hz.1.le
  have hi1 := integral_prod f hi
  have hi2 := integral_prod_symm f hi
  rw [intervalIntegral.integral_of_le hlu]
  calc _ = ∫ p, ∫ r, f (r,p) ∂η ∂m := by
         apply integral_congr_ae
         exact .of_forall fun p => intervalIntegral.integral_of_le hlu
       _ = ∫ r, ∫ p, f (r,p) ∂m ∂η := hi2.symm.trans hi1
       _ = _ := by
         apply integral_congr_ae
         exact .of_forall fun r => integral_div (r^2) (overlap r)

private def overlapMoment (α β : ProbabilityMeasure ℝ) (r : ℝ) := ∫ p, overlap r p ∂productMeasure α β
private theorem overlapMoment_lipschitz (α β : ProbabilityMeasure ℝ) : LipschitzWith 1 (overlapMoment α β) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  change ‖(∫ p, overlap x p ∂productMeasure α β) - (∫ p, overlap y p ∂productMeasure α β)‖ ≤ _
  unfold productMeasure
  rw [← integral_sub (overlap_integrable _ α β) (overlap_integrable _ α β)]
  have H (p : ℝ × ℝ) : ‖overlap x p-overlap y p‖ ≤ ‖x-y‖ := by
    unfold overlap
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    calc _ ≤ |(x-|p.1-p.2|)-(y-|p.1-p.2|)| := by
           rw [max_comm 0 (x-|p.1-p.2|),max_comm 0 (y-|p.1-p.2|)]
           exact abs_max_sub_max_le_abs _ _ _
         _ = _ := by congr 1; ring
  haveI : IsProbabilityMeasure (productMeasure α β) := by unfold productMeasure; infer_instance
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=(α : Measure ℝ).prod (β : Measure ℝ)) (.of_forall H))

private def overlapDifference (μ ν : ProbabilityMeasure ℝ) (r : ℝ) :=
  overlapMoment μ μ r + overlapMoment ν ν r - 2*overlapMoment μ ν r

private theorem overlapDifference_nonneg (μ ν : ProbabilityMeasure ℝ) (r : ℝ) :
    0 ≤ overlapDifference μ ν r := by
  unfold overlapDifference overlapMoment productMeasure
  rw [overlap_energy]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem overlapDifference_cont (μ ν : ProbabilityMeasure ℝ) :
    Continuous (overlapDifference μ ν) :=
  ((overlapMoment_lipschitz μ μ).continuous.add (overlapMoment_lipschitz ν ν).continuous).sub
    (continuous_const.mul (overlapMoment_lipschitz μ ν).continuous)

private theorem divided_overlap_intervalIntegrable (μ ν : ProbabilityMeasure ℝ)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    IntervalIntegrable (fun r => overlapDifference μ ν r/r^2) volume l u := by
  apply ContinuousOn.intervalIntegrable
  apply (overlapDifference_cont μ ν).continuousOn.div (continuous_id.pow 2).continuousOn
  intro r hr
  exact pow_ne_zero _ (hl.trans_le (uIcc_of_le hlu ▸ hr).1).ne'

private theorem cutoff_energy_eq {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (μ ν : ProbabilityMeasure ℝ) :
    (∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure μ μ) +
      (∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure ν ν) -
      2*(∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure μ ν) =
    ∫ r in l..u, overlapDifference μ ν r/r^2 := by
  have hi (α β : ProbabilityMeasure ℝ) :
      IntervalIntegrable (fun r => overlapMoment α β r/r^2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    apply (overlapMoment_lipschitz α β).continuous.continuousOn.div (continuous_id.pow 2).continuousOn
    intro r hr
    exact pow_ne_zero _ (hl.trans_le (uIcc_of_le hlu ▸ hr).1).ne'
  have ht (α β : ProbabilityMeasure ℝ) :
      Integrable (fun p => truncated l u |p.1-p.2|) (productMeasure α β) := by
    haveI : IsProbabilityMeasure (productMeasure α β) := by unfold productMeasure; infer_instance
    have hm : Measurable (fun p : ℝ × ℝ => truncated l u |p.1-p.2|) := by
      have hh : Measurable (fun d : ℝ => if u ≤ d then 0 else
        Real.log (u/max l d) + d/u-d/(max l d)) := by
        apply Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        fun_prop
      simpa only [truncated_formula hl hlu] using hh.comp (show Measurable (fun p : ℝ × ℝ => |p.1-p.2|) by fun_prop)
    apply Integrable.of_bound hm.aestronglyMeasurable ((u-l)/l)
    apply Eventually.of_forall
    intro p
    have hpos : 0 ≤ truncated l u |p.1-p.2| := by
      apply intervalIntegral.integral_nonneg hlu
      intro r _
      exact div_nonneg (le_max_left _ _) (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    unfold truncated
    have hcont : ContinuousOn (fun r : ℝ => max 0 (r-abs (p.1-p.2))/r^2) (uIcc l u) :=
      (continuous_const.max (continuous_id.sub continuous_const)).continuousOn.div
        (continuous_id.pow 2).continuousOn (fun r hr =>
          pow_ne_zero _ (hl.trans_le (uIcc_of_le hlu ▸ hr).1).ne')
    calc _ ≤ ∫ _r : ℝ in l..u, 1/l := by
           apply intervalIntegral.integral_mono_on hlu hcont.intervalIntegrable intervalIntegrable_const
           intro r hr
           have h := hl.trans_le hr.1
           calc
             _ ≤ r/r^2 := div_le_div_of_nonneg_right
                  (max_le h.le (sub_le_self _ (abs_nonneg _))) (sq_nonneg _)
             _ = 1/r := by field_simp
             _ ≤ _ := one_div_le_one_div_of_le hl hr.1
         _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have he (α β : ProbabilityMeasure ℝ) :
      (∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure α β) =
        (∫ r in l..u, overlapMoment α β r/r^2) - truncated l u 1 := by
    haveI : IsProbabilityMeasure (productMeasure α β) := by unfold productMeasure; infer_instance
    unfold centeredKernel
    rw [integral_sub (ht α β) (integrable_const _),truncation_fubini hl hlu,integral_const,
      probReal_univ,one_smul]
    rfl
  simp_rw [he]
  have hrew : (∫ r in l..u, overlapMoment μ μ r/r^2) - truncated l u 1 +
      ((∫ r in l..u, overlapMoment ν ν r/r^2) - truncated l u 1) -
      2*((∫ r in l..u, overlapMoment μ ν r/r^2) - truncated l u 1) =
      (∫ r in l..u, overlapMoment μ μ r/r^2) + (∫ r in l..u, overlapMoment ν ν r/r^2) -
      2*(∫ r in l..u, overlapMoment μ ν r/r^2) := by ring
  rw [hrew,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi μ μ) (hi ν ν)]

  calc _ = ∫ r in l..u, (overlapMoment μ μ r/r^2 + overlapMoment ν ν r/r^2) -
                           2*(overlapMoment μ ν r/r^2) :=
           (intervalIntegral.integral_sub ((hi μ μ).add (hi ν ν)) ((hi μ ν).const_mul 2)).symm
       _ = _ := by
           apply intervalIntegral.integral_congr
           intro r _
           change _ + _ - 2*(overlapMoment μ ν r/r^2) = _
           rw [← mul_div_assoc,← add_div,← sub_div]
           rfl

/-- The normalized logarithmic kernel is a mixture of positive quadratic
forms at each fixed pair of cutoffs. The centering constants vanish
because both original laws have mass one. -/
theorem cutoff_energy_nonneg {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (μ ν : ProbabilityMeasure ℝ) :
    0 ≤ (∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure μ μ) +
      (∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure ν ν) -
      2*(∫ p, centeredKernel l u |p.1-p.2| ∂productMeasure μ ν) := by
  rw [cutoff_energy_eq hl hlu]
  apply intervalIntegral.integral_nonneg hlu
  intro r _
  exact div_nonneg (overlapDifference_nonneg μ ν r) (sq_nonneg _)

/-- Real logarithmic interactions for pairs with zero mass on the diagonal
and absolutely integrable logarithm. -/
def logInteraction (μ ν : ProbabilityMeasure ℝ) :=
  ∫ p, Real.log |p.1-p.2| ∂productMeasure μ ν

/-- Finiteness of the logarithmic interaction as a signed real integral.
The diagonal clause excludes the physical infinite self-energy of atoms,
because Lean defines the real logarithm at zero to be zero. -/
def FiniteLogInteraction (μ ν : ProbabilityMeasure ℝ) : Prop :=
  (∀ᵐ p ∂productMeasure μ ν, p.1 ≠ p.2) ∧
  Integrable (fun p => Real.log |p.1-p.2|) (productMeasure μ ν)

private theorem centered_integral_limit (μ ν : ProbabilityMeasure ℝ)
    (h : FiniteLogInteraction μ ν) :
    Tendsto (fun n => ∫ p, centeredKernel (outerRadius n)⁻¹ (outerRadius n) |p.1-p.2|
      ∂productMeasure μ ν) atTop (𝓝 (-logInteraction μ ν)) := by
  rw [logInteraction,← integral_neg]
  refine tendsto_integral_of_dominated_convergence (fun p => abs (Real.log (abs (p.1-p.2)))) ?_ h.2.abs ?_ ?_
  · intro n
    let l := (outerRadius n)⁻¹
    let u := outerRadius n
    have hu := radius_one n
    have hl : 0 < l := inv_pos.mpr (zero_lt_one.trans_le hu)
    have hlu : l ≤ u := (inv_le_one_of_one_le₀ hu).trans hu
    have hm : Measurable (truncated l u) := by
      have hh : Measurable (fun d : ℝ => if u ≤ d then 0 else
        Real.log (u/max l d) + d/u-d/(max l d)) := by
        apply Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        fun_prop
      change Measurable (fun d => truncated l u d)
      rw [funext (fun d => truncated_formula (d:=d) hl hlu)]
      exact hh
    exact ((hm.sub_const _).comp (show Measurable (fun p : ℝ × ℝ => |p.1-p.2|) by fun_prop)).aestronglyMeasurable
  · intro n
    filter_upwards [h.1] with p hp
    have hu := radius_one n
    simpa only [Real.norm_eq_abs] using centered_bound
      (inv_pos.mpr (zero_lt_one.trans_le hu)) ((inv_le_one_of_one_le₀ hu).trans hu)
      (abs_pos.mpr (sub_ne_zero.mpr hp))
  · filter_upwards [h.1] with p hp
    exact centered_limit (abs_pos.mpr (sub_ne_zero.mpr hp))

/-- The nonnegative logarithmic energy of the zero-mass difference of the
two original probability laws, without a compact-support assumption. -/
theorem logarithmic_energy_nonneg (μ ν : ProbabilityMeasure ℝ)
    (hμμ : FiniteLogInteraction μ μ) (hνν : FiniteLogInteraction ν ν)
    (hμν : FiniteLogInteraction μ ν) :
    0 ≤ -logInteraction μ μ - logInteraction ν ν + 2*logInteraction μ ν := by
  have H := ((centered_integral_limit μ μ hμμ).add (centered_integral_limit ν ν hνν)).sub
    ((centered_integral_limit μ ν hμν).const_mul 2)
  have hc := le_of_tendsto_of_tendsto' tendsto_const_nhds H (fun n =>
    cutoff_energy_nonneg (inv_pos.mpr (zero_lt_one.trans_le (radius_one n)))
      ((inv_le_one_of_one_le₀ (radius_one n)).trans (radius_one n)) μ ν)
  linarith

#print axioms logarithmic_energy_nonneg
private theorem no_atoms_of_log {μ : ProbabilityMeasure ℝ} (h : FiniteLogInteraction μ μ) :
    NoAtoms (μ : Measure ℝ) := by
  constructor
  intro x
  have H := Measure.ae_ae_of_ae_prod h.1
  by_contra hn
  have hbad : ∀ᵐ a : ℝ ∂(μ : Measure ℝ), a ≠ x := by
    filter_upwards [H] with a ha
    intro he
    subst a
    apply hn
    simpa [ae_iff] using ha
  apply hn
  simpa [ae_iff] using hbad

private theorem window_continuous (r : ℝ) (μ : ProbabilityMeasure ℝ)
    [NoAtoms (μ : Measure ℝ)] : Continuous (fun z => windowMass r z μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro a z ha
  let ψ (x : ℝ) := (Ico x (x+r)).indicator (fun _ => (1:ℝ))
  have hI (x : ℝ) : ∫ t, ψ x t ∂(μ : Measure ℝ) = windowMass r x μ :=
    integral_indicator_one measurableSet_Ico
  simp_rw [← hI]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact .of_forall fun t => by by_cases ht : t ∈ Ico (a n) (a n+r) <;> simp [ψ,ht]
  · have hb := ha.add_const r
    filter_upwards [(μ : Measure ℝ).ae_ne z,(μ : Measure ℝ).ae_ne (z+r)] with t ht ht'
    rcases lt_or_gt_of_ne ht with ht|ht
    · have hnot : t ∉ Ico z (z+r) := fun h => (not_le_of_gt ht) h.1
      apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually_const_lt ht] with n hn
      have hh : t ∉ Ico (a n) (a n+r) := fun h => (not_le_of_gt hn) h.1
      simp [ψ,hnot,hh]
    · rcases lt_or_gt_of_ne ht' with ht'|ht'
      · have hin : t ∈ Ico z (z+r) := ⟨ht.le,ht'⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [ha.eventually_lt_const ht,hb.eventually_const_lt ht'] with n hn hn'
        have hh : t ∈ Ico (a n) (a n+r) := ⟨hn.le,hn'⟩
        simp [ψ,hin,hh]
      · have hnot : t ∉ Ico z (z+r) := fun h => (not_lt_of_ge ht'.le) h.2
        apply tendsto_const_nhds.congr'
        filter_upwards [hb.eventually_lt_const ht'] with n hn
        have hh : t ∉ Ico (a n) (a n+r) := fun h => (not_lt_of_ge hn.le) h.2
        simp [ψ,hnot,hh]

private theorem overlap_energy_strict {μ ν : ProbabilityMeasure ℝ}
    (hμμ : FiniteLogInteraction μ μ) (hνν : FiniteLogInteraction ν ν)
    (hne : μ ≠ ν) :
    ∃ r : ℝ, 0 < r ∧ 0 <
      (∫ p, overlap r p ∂productMeasure μ μ) +
      (∫ p, overlap r p ∂productMeasure ν ν) -
      2*(∫ p, overlap r p ∂productMeasure μ ν) := by
  classical
  haveI := no_atoms_of_log hμμ
  haveI := no_atoms_of_log hνν
  have hinterval : ∃ a b : ℝ, a < b ∧ (μ : Measure ℝ) (Ico a b) ≠ (ν : Measure ℝ) (Ico a b) := by
    by_contra! h
    exact hne (Subtype.ext (Measure.ext_of_Ico (μ : Measure ℝ) (ν : Measure ℝ) (by intro a b hab; exact h a b hab)))
  obtain ⟨a,b,hab,he⟩ := hinterval
  let r := b-a
  refine ⟨r,sub_pos.mpr hab,?_⟩
  have hw : windowMass r a μ ≠ windowMass r a ν := by
    change (μ : Measure ℝ).real (Ico a (a+(b-a))) ≠ (ν : Measure ℝ).real (Ico a (a+(b-a)))
    rw [show a+(b-a) = b by ring]
    exact fun h => he ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h)
  let f (z : ℝ) := (windowMass r z μ-windowMass r z ν)^2
  have hf : Continuous f := ((window_continuous r μ).sub (window_continuous r ν)).pow 2
  have hi : Integrable f := by
    apply (((window_cross_integrable r μ μ).add (window_cross_integrable r ν ν)).sub
      ((window_cross_integrable r μ ν).const_mul 2)).congr
    exact .of_forall fun z => by dsimp [f]; ring
  change 0 < _ + _ - 2* _
  unfold productMeasure
  rw [overlap_energy]
  apply (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hi).mpr
  have hOpen : IsOpen (Function.support f) := hf.isOpen_support
  exact hOpen.measure_pos volume ⟨a,pow_ne_zero 2 (sub_ne_zero.mpr hw)⟩

/-- Two distinct probability laws of finite logarithmic energy have a
strictly positive difference energy, also when a competitor has tails. -/
theorem logarithmic_energy_pos {μ ν : ProbabilityMeasure ℝ}
    (hμμ : FiniteLogInteraction μ μ) (hνν : FiniteLogInteraction ν ν)
    (hμν : FiniteLogInteraction μ ν) (hne : μ ≠ ν) :
    0 < -logInteraction μ μ - logInteraction ν ν + 2*logInteraction μ ν := by
  obtain ⟨r,hr,hpos⟩ := overlap_energy_strict hμμ hνν hne
  change 0 < overlapDifference μ ν r at hpos
  have H := (overlapDifference_cont μ ν).continuousAt (x:=r)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp (H.eventually_const_lt hpos)
  let s := r+ε/2
  have hs : r < s := by dsimp [s]; linarith
  let f (z : ℝ) := overlapDifference μ ν z/z^2
  have hi : IntervalIntegrable f volume r s := divided_overlap_intervalIntegrable μ ν hr hs.le
  have hsmall : 0 < ∫ z in r..s, f z := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ hs
    intro z hz
    apply div_pos _ (sq_pos_of_pos (hr.trans hz.1))
    apply he z
    rw [Metric.mem_ball, Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
    dsimp [s] at hz
    linarith [hz.2]
  have hu : Tendsto outerRadius atTop atTop := by
    unfold outerRadius
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => (outerRadius n)⁻¹) atTop (𝓝 0) := by
    simpa [outerRadius,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hlim := ((centered_integral_limit μ μ hμμ).add (centered_integral_limit ν ν hνν)).sub
    ((centered_integral_limit μ ν hμν).const_mul 2)
  have he' : (∫ z in r..s, f z) ≤ -logInteraction μ μ + -logInteraction ν ν - 2*(-logInteraction μ ν) := by
    apply ge_of_tendsto hlim
    filter_upwards [hu.eventually_ge_atTop s,hl.eventually_lt_const hr] with n hn hm
    have hl0 := inv_pos.mpr (zero_lt_one.trans_le (radius_one n))
    have hlu := hm.le.trans (hs.le.trans hn)
    rw [cutoff_energy_eq hl0 hlu]
    exact intervalIntegral.integral_mono_interval hm.le hs.le hn
      (.of_forall fun z => div_nonneg (overlapDifference_nonneg μ ν z) (sq_nonneg _))
      (divided_overlap_intervalIntegrable μ ν hl0 hlu)
  linarith

#print axioms logarithmic_energy_pos

end SixBirdsBH.Replica.Gravitational.LogEnergyOverlap
