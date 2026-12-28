import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! An explicit outgoing causal curve in the regular retirement chart
(2253), continuing at constant retarded time on the matched exterior. -/

open Filter MeasureTheory Set Topology

namespace SixBirdsBH.Singularity

private theorem late_radial_cone {B C zeta uDot : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hcone : (B*C)⁻¹ ≤ uDot + zeta*(B*C)⁻¹) :
    0 < uDot + zeta*(B*C)⁻¹ ∧
      -(B^2*C) * (uDot + zeta*(B*C)⁻¹)^2 + C⁻¹ ≤ 0 := by
  have hBC : 0 < B*C := mul_pos hB hC
  have hInv : 0 < (B*C)⁻¹ := inv_pos.mpr hBC
  have hFuture := hInv.trans_le hcone
  refine ⟨hFuture, ?_⟩
  have hid : B^2*C * ((B*C)⁻¹)^2 = C⁻¹ := by
    field_simp
  rw [← hid]
  have hsq := (sq_le_sq₀ hInv.le hFuture.le).2 hcone
  nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ B^2*C by positivity)]

/-- In the late matched chart, every starting radius has a
future causal outward curve with nondecreasing retarded time. It
continues on a single retarded generator throughout the exterior.
Here `zeta = H'` and the evaluated line element is the radial
restriction of (2253) in `(u,r)` coordinates. -/
theorem late_radial_escape_curve {r0 tube u0 speedFloor : ℝ}
    (hfloor : 0 < speedFloor) {zeta : ℝ → ℝ} (hzeta : Continuous zeta)
    (hswitch : ∀ r, zeta r ∈ Icc (0 : ℝ) 1) (hswitchTail : ∀ r ≥ tube, zeta r = 1)
    {B C : ℝ → ℝ → ℝ}
    (hpositive : ∀ u ≥ u0, ∀ r ≥ r0, 0 < B u r ∧ 0 < C u r)
    (hcore : ∀ u ≥ u0, ∀ r ∈ Icc r0 tube, speedFloor ≤ B u r*C u r) :
    ∃ u : ℝ → ℝ, u r0 = u0 ∧
      (∀ r ≥ r0, u0 ≤ u r ∧ HasDerivAt u ((1 - zeta r)*speedFloor⁻¹) r ∧
        let advance := deriv u r + zeta r*(B (u r) r*C (u r) r)⁻¹
        0 < advance ∧ -(B (u r) r ^ 2*C (u r) r)*advance^2 + (C (u r) r)⁻¹ ≤ 0) ∧
      ∀ r ≥ tube, u r = u tube := by
  let delay := fun r => (1 - zeta r)*speedFloor⁻¹
  let u := fun r => u0 + ∫ s in r0..r, delay s
  have hDelay : Continuous delay := (continuous_const.sub hzeta).mul continuous_const
  have hd (r : ℝ) : HasDerivAt u (delay r) r := by
    simpa [u] using (intervalIntegral.integral_hasDerivAt_right
      (hDelay.intervalIntegrable r0 r)
      hDelay.aestronglyMeasurable.stronglyMeasurableAtFilter hDelay.continuousAt).const_add u0
  refine ⟨u, by simp [u], ?_, ?_⟩
  · intro r hr
    have hu : u0 ≤ u r := le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall hr fun s =>
        mul_nonneg (sub_nonneg.mpr (hswitch s).2) (inv_nonneg.mpr hfloor.le))
    have ⟨hB, hC⟩ := hpositive (u r) hu r hr
    have hCone : (B (u r) r*C (u r) r)⁻¹ ≤ delay r + zeta r*(B (u r) r*C (u r) r)⁻¹ := by
      by_cases hrt : tube ≤ r
      · simp [delay, hswitchTail r hrt]
      · have hb := inv_anti₀ hfloor (hcore (u r) hu r ⟨hr, le_of_not_ge hrt⟩)
        dsimp only [delay]
        nlinarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hswitch r).2)]
    refine ⟨hu, hd r, ?_⟩
    rw [(hd r).deriv]
    exact late_radial_cone hB hC hCone
  · intro r hr
    have hZero : (∫ s in tube..r, delay s) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr] at hs
      simp [delay, hswitchTail s hs.1]
    dsimp only [u]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hDelay.intervalIntegrable r0 tube)
      (hDelay.intervalIntegrable tube r), hZero, add_zero]

/-- The exterior constant-retarded-time radial geodesic has affine
increment `B(u,r) dr`. A positive lower bound for the lapse gives
infinite affine extent of this outgoing generator. -/
theorem outgoing_exterior_affine_extent {tube lapseFloor : ℝ} (hmin : 0 < lapseFloor)
    {lapse : ℝ → ℝ} (hLapse : ContinuousOn lapse (Ici tube))
    (hbound : ∀ r ≥ tube, lapseFloor ≤ lapse r) :
    Tendsto (fun r => ∫ s in tube..r, lapse s) atTop atTop := by
  refine tendsto_atTop.mpr fun target => ?_
  filter_upwards [eventually_ge_atTop (tube + max target 0 / lapseFloor)] with r hr
  have htube : tube ≤ r := le_trans (le_add_of_nonneg_right (by positivity)) hr
  have hl : IntervalIntegrable lapse volume tube r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htube]
    exact hLapse.mono fun _ hs => hs.1
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) htube
    (continuous_const.intervalIntegrable tube r) hl
    (fun s hs => hbound s hs.1)
  have hTarget := (div_le_iff₀ hmin).1
    (show max target 0 / lapseFloor ≤ r - tube by linarith only [hr])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  exact (le_max_left target 0).trans (hTarget.trans hIntegral)

/-- On a held exterior radius the settled retarded label can be made
arbitrarily late by waiting in the original advanced label. The seam
advance and the optical shift are both fixed at that radius. -/
theorem settled_retarded_wait_exists {V : ℝ → ℝ}
    (hV : Tendsto (fun v => V v - v) atTop (𝓝 0)) (vStart seam xPlus uLate : ℝ) :
    ∃ v, vStart ≤ v ∧ seam ≤ v ∧ uLate ≤ V v - 2*xPlus := by
  have hAdvance : Tendsto V atTop atTop := by
    simpa [add_sub_cancel] using
      (tendsto_id.atTop_add hV).congr' (Eventually.of_forall fun v => show v + (V v - v) = V v by ring)
  have h : ∀ᶠ v in atTop, max vStart seam ≤ v ∧ uLate + 2*xPlus ≤ V v :=
    (eventually_ge_atTop _).and (hAdvance.eventually_ge_atTop _)
  obtain ⟨v, h₁, h₂⟩ := h.exists
  exact ⟨v, (le_max_left _ _).trans h₁, (le_max_right _ _).trans h₁, by linarith⟩

/-- The late lapse integrates the same held radial slope multiplied by
the current stock fraction, including the inner fraction `q`. -/
noncomputable def fractionalEscapeLapse (stockSlope : ℝ → ℝ)
    (fraction : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  Real.exp (-(∫ s in Ioi r, fraction u s * stockSlope s))

private theorem fractionalSlope_integrable {stockSlope fraction : ℝ → ℝ}
    (hStock : IntegrableOn stockSlope (Ioi (0 : ℝ)))
    (hStockNonneg : ∀ r ≥ 0, 0 ≤ stockSlope r)
    (hfrac : Measurable fraction) (hStockMeas : Measurable stockSlope)
    (hrange : ∀ r ≥ 0, fraction r ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun s => fraction s * stockSlope s) (Ioi (0 : ℝ)) := by
  refine hStock.mono' (hfrac.mul hStockMeas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hpos : 0 ≤ s := le_of_lt hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hrange s hpos).1 (hStockNonneg s hpos))]
  exact mul_le_of_le_one_left (hStockNonneg s hpos) (hrange s hpos).2

/-- A nonnegative integrable stock slope and a weak mass fraction give
one positive speed floor on the entire late matching patch, uniform in
retarded time and including the moving saturation region. -/
theorem fractional_escape_speed_floor {stockSlope : ℝ → ℝ} {fraction mass : ℝ → ℝ → ℝ} {u : ℝ}
    (hStock : IntegrableOn stockSlope (Ioi (0 : ℝ)))
    (hStockNonneg : ∀ r ≥ 0, 0 ≤ stockSlope r)
    (hfraction : Continuous (fraction u)) (hStockMeas : Measurable stockSlope)
    (hrange : ∀ r ≥ 0, fraction u r ∈ Icc (0 : ℝ) 1)
    (hweak : ∀ r ≥ 0, 2*mass u r/r ≤ 1/4) :
    ∀ r ≥ 0, Real.exp (-(∫ s in Ioi (0 : ℝ), stockSlope s)) ≤ fractionalEscapeLapse stockSlope fraction u r ∧
      3/4 ≤ 1 - 2*mass u r/r ∧
      (3/4)*Real.exp (-(∫ s in Ioi (0 : ℝ), stockSlope s)) ≤
        fractionalEscapeLapse stockSlope fraction u r * (1 - 2*mass u r/r) := by
  intro r hr
  have hs : Ioi r ⊆ Ioi 0 := Ioi_subset_Ioi hr
  have hScoped := hStock.mono_set hs
  have hInt := (fractionalSlope_integrable hStock hStockNonneg hfraction.measurable hStockMeas
    hrange).mono_set hs
  have hIntegral := setIntegral_mono_on hInt hScoped measurableSet_Ioi (fun s hsr =>
    mul_le_of_le_one_left (hStockNonneg s (hr.trans (le_of_lt hsr)))
      (hrange s (hr.trans (le_of_lt hsr))).2)
  have hTail := setIntegral_mono_set hStock (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact hStockNonneg s (le_of_lt hs)) (Eventually.of_forall hs)
  have hB : Real.exp (-(∫ s in Ioi (0 : ℝ), stockSlope s)) ≤
      fractionalEscapeLapse stockSlope fraction u r :=
    Real.exp_le_exp.mpr (neg_le_neg (hIntegral.trans hTail))
  have hC : (3/4 : ℝ) ≤ 1 - 2*mass u r/r := by linarith [hweak r hr]
  refine ⟨hB, hC, ?_⟩
  rw [mul_comm (3/4 : ℝ)]
  exact mul_le_mul hB hC (by norm_num) (Real.exp_pos _).le

private theorem fractionalEscapeLapse_continuousOn {stockSlope : ℝ → ℝ}
    {fraction : ℝ → ℝ → ℝ} {u : ℝ} (hStock : IntegrableOn stockSlope (Ioi (0 : ℝ)))
    (hStockNonneg : ∀ r ≥ 0, 0 ≤ stockSlope r)
    (hfraction : Continuous (fraction u)) (hStockCont : Continuous stockSlope)
    (hrange : ∀ r ≥ 0, fraction u r ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fractionalEscapeLapse stockSlope fraction u) (Ici 0) := by
  let f := fun r => fraction u r * stockSlope r
  have hfc : Continuous f := hfraction.mul hStockCont
  have hfi := fractionalSlope_integrable hStock hStockNonneg hfraction.measurable
    hStockCont.measurable hrange
  let F := fun r => Real.exp ((∫ s in 0..r, f s) - ∫ s in Ioi (0 : ℝ), f s)
  have hF : Continuous F := Real.continuous_exp.comp
    ((intervalIntegral.continuous_primitive hfc.intervalIntegrable 0).sub continuous_const)
  refine hF.continuousOn.congr fun r hr => ?_
  have hSplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := r))
    measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hr))
  rw [Ioc_union_Ioi_eq_Ioi hr] at hSplit
  change Real.exp (-(∫ s in Ioi r, f s)) = F r
  dsimp only [F]
  rw [intervalIntegral.integral_of_le hr, hSplit]
  congr 1
  ring

/-- In the actual fractional-lapse parametrization the explicit causal
path crosses the late tube, with no supplied optical-speed hypothesis.
Its exterior leg has infinite affine extent in the same fixed label. -/
theorem fractional_retirement_outgoing_path {r0 tube u0 : ℝ} (hr0 : 0 ≤ r0)
    {zeta : ℝ → ℝ} (hzeta : Continuous zeta) (hswitch : ∀ r, zeta r ∈ Icc (0 : ℝ) 1)
    (hswitchTail : ∀ r ≥ tube, zeta r = 1)
    {stockSlope : ℝ → ℝ} {fraction mass : ℝ → ℝ → ℝ}
    (hStock : IntegrableOn stockSlope (Ioi (0 : ℝ))) (hStockCont : Continuous stockSlope)
    (hStockNonneg : ∀ r ≥ 0, 0 ≤ stockSlope r)
    (hfrac : ∀ u ≥ u0, Continuous (fraction u))
    (hrange : ∀ u ≥ u0, ∀ r ≥ 0, fraction u r ∈ Icc (0 : ℝ) 1)
    (hweak : ∀ u ≥ u0, ∀ r ≥ 0, 2*mass u r/r ≤ 1/4) :
    let B := fractionalEscapeLapse stockSlope fraction
    let C := fun u r => 1 - 2*mass u r/r
    ∃ U : ℝ → ℝ, U r0 = u0 ∧
      (∀ r ≥ r0, u0 ≤ U r ∧ DifferentiableAt ℝ U r ∧
        let advance := deriv U r + zeta r*(B (U r) r*C (U r) r)⁻¹
        0 < advance ∧ -(B (U r) r ^ 2*C (U r) r)*advance^2 + (C (U r) r)⁻¹ ≤ 0) ∧
      (∀ r ≥ tube, U r = U tube) ∧
      Tendsto (fun r => ∫ s in (max r0 tube)..r, B (U (max r0 tube)) s) atTop atTop := by
  let L := Real.exp (-(∫ s in Ioi (0 : ℝ), stockSlope s))
  let B := fractionalEscapeLapse stockSlope fraction
  let C := fun u r => 1 - 2*mass u r/r
  have hL : 0 < L := Real.exp_pos _
  have hBounds (u : ℝ) (hu : u0 ≤ u) :=
    fractional_escape_speed_floor (mass := mass) hStock hStockNonneg (hfrac u hu)
      hStockCont.measurable (hrange u hu) (hweak u hu)
  have hPos : ∀ u ≥ u0, ∀ r ≥ r0, 0 < B u r ∧ 0 < C u r := by
    intro u hu r hr
    have h := hBounds u hu r (hr0.trans hr)
    exact ⟨hL.trans_le h.1, (by norm_num : (0 : ℝ) < 3/4).trans_le h.2.1⟩
  obtain ⟨U, hUstart, hU, hTail⟩ :=
    late_radial_escape_curve (r0 := r0) (tube := tube) (u0 := u0)
      (speedFloor := (3/4)*L) (by positivity) hzeta hswitch hswitchTail hPos
      (fun u hu r hr => (hBounds u hu r (hr0.trans hr.1)).2.2)
  refine ⟨U, hUstart, fun r hr => ?_, hTail, ?_⟩
  · obtain ⟨hTime, hDeriv, hCausal⟩ := hU r hr
    exact ⟨hTime, hDeriv.differentiableAt, hCausal⟩
  · let join := max r0 tube
    have hTime := (hU join (le_max_left _ _)).1
    have hCont := fractionalEscapeLapse_continuousOn hStock hStockNonneg
      (hfrac (U join) hTime) hStockCont (hrange (U join) hTime)
    refine outgoing_exterior_affine_extent (tube := join) hL (hCont.mono ?_) (fun r hr => ?_)
    · exact Ici_subset_Ici.mpr (hr0.trans (le_max_left _ _))
    · exact (hBounds (U join) hTime r (hr0.trans ((le_max_left _ _).trans hr))).1

#print axioms late_radial_escape_curve
#print axioms outgoing_exterior_affine_extent
#print axioms settled_retarded_wait_exists
#print axioms fractional_escape_speed_floor
#print axioms fractional_retirement_outgoing_path

end SixBirdsBH.Singularity
