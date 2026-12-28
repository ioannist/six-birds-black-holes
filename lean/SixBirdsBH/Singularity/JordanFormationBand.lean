import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Physical areal radii on the early conformal mean plateau of
the forming metric. The mean is chosen on the same designated null
ray as the instrument's anchor. -/

open Set MeasureTheory Topology

namespace SixBirdsBH.Singularity

/-- Physical areal radius for the conformal change `g_J=F⁻¹ g_E`. -/
noncomputable def jordanArealRadius (r F : ℝ) : ℝ := r / Real.sqrt F

/-- The derivative along the auxiliary outgoing null direction
`(1, B*C/2)`. The sign is the sign of the physical outward expansion. -/
noncomputable def jordanOutgoingAreaRate (F : ℝ → ℝ) (v r B C : ℝ) : ℝ :=
  deriv (fun s => jordanArealRadius (r+s*(B*C/2)) (F (v+s))) 0

/-- The derivative in the future ingoing null direction `(0,-1)`. -/
noncomputable def jordanIngoingAreaRate (F : ℝ → ℝ) (v r : ℝ) : ℝ :=
  deriv (fun s => jordanArealRadius (r-s) (F v)) 0

theorem jordan_outgoing_plateau_rate {F : ℝ → ℝ} {v r B C dF : ℝ}
    (hr : 0 < r) (hF : 0 < F v) (hdF : HasDerivAt F dF v) :
    jordanOutgoingAreaRate F v r B C =
      jordanArealRadius r (F v) / 2 * (B*C/r - dF/F v) := by
  have hr' : HasDerivAt (fun s : ℝ => r+s*(B*C/2)) (B*C/2) 0 :=
    by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (B*C/2)).const_add r
  have hv : HasDerivAt (fun s : ℝ => v+s) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add v
  have hf' : HasDerivAt (fun s : ℝ => F (v+s)) dF 0 := by
    have hd0 : HasDerivAt F dF (v+0) := by simpa using hdF
    simpa using hd0.comp (0 : ℝ) hv
  have hs : Real.sqrt (F v) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hF)
  have hroot := hf'.sqrt (by simpa using hF.ne')
  have hreturn := hr'.div hroot (by simpa using hs)
  change deriv ((fun s : ℝ => r+s*(B*C/2)) / fun s => Real.sqrt (F (v+s))) 0 = _
  rw [hreturn.deriv]
  simp only [add_zero, zero_mul, jordanArealRadius]
  field_simp [hs, hF.ne', hr.ne']
  rw [Real.sq_sqrt hF.le]
  ring

theorem jordan_ingoing_plateau_rate {F : ℝ → ℝ} {v r : ℝ} (hF : 0 < F v) :
    jordanIngoingAreaRate F v r = -(Real.sqrt (F v))⁻¹ ∧ jordanIngoingAreaRate F v r < 0 := by
  have h : HasDerivAt (fun s : ℝ => jordanArealRadius (r-s) (F v))
      (-1 / Real.sqrt (F v)) 0 := by
    simpa only [jordanArealRadius, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).const_sub r).div_const (Real.sqrt (F v))
  unfold jordanIngoingAreaRate
  rw [h.deriv]
  exact ⟨by simp [div_eq_mul_inv], div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 hF)⟩

/-- The exact mean factor on the plateau. It solves the calibration
ODE on the supplied launch ray and is admissible on an open interval
around the anchor, because the prescribed lapse starts below one. -/
theorem forming_plateau_factor_exists {a vH : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {rayCoefficient : ℝ → ℝ} (hCoefficient : Continuous rayCoefficient) :
    ∃ (F : ℝ → ℝ) (pad : ℝ), 0 < pad ∧ F vH = a^2 ∧
      ∀ v, dist v vH < pad → F v ∈ Ioo (0 : ℝ) 1 ∧
        HasDerivAt F (F v*rayCoefficient v) v := by
  let F := fun v => a^2 * Real.exp (∫ s in vH..v, rayCoefficient s)
  have hInit : F vH = a^2 := by simp [F]
  have hDeriv (v : ℝ) : HasDerivAt F (F v*rayCoefficient v) v := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hCoefficient.intervalIntegrable vH v)
      hCoefficient.aestronglyMeasurable.stronglyMeasurableAtFilter hCoefficient.continuousAt
    convert h.exp.const_mul (a^2) using 1
    dsimp only [F]
    ring
  have hSmall : F vH < 1 := by rw [hInit]; nlinarith [ha.1, ha.2]
  have hNhd := (hDeriv vH).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hSmall)
  obtain ⟨pad, hpad, hbound⟩ := Metric.eventually_nhds_iff.mp hNhd
  exact ⟨F, pad, hpad, hInit, fun v hv =>
    ⟨⟨mul_pos (pow_pos ha.1 _) (Real.exp_pos _), hbound hv⟩, hDeriv v⟩⟩

/-- On each true plateau slice the same calibrated factor makes the
anchor marginal and gives the strict trapped and untrapped signs
on its two sides. The auxiliary outward area rate is positive on
the very same band. -/
theorem jordan_formed_trapping_band {lo hi v rH r : ℝ} {F B C : ℝ → ℝ}
    (hH : rH ∈ Icc lo hi) (hr : r ∈ Icc lo hi) (hlo : 0 < lo)
    (hB : 0 < B r) (hC : 0 < C r) (hF : 0 < F v)
    (hOptical : StrictMonoOn (fun s => B s*C s/s) (Icc lo hi))
    (hCalibrated : HasDerivAt F (F v*(B rH*C rH/rH)) v) :
    0 < B r*C r/2 ∧ jordanIngoingAreaRate F v r < 0 ∧
      (jordanOutgoingAreaRate F v r (B r) (C r) < 0 ↔ r < rH) ∧
      (jordanOutgoingAreaRate F v r (B r) (C r) = 0 ↔ r = rH) ∧
      (0 < jordanOutgoingAreaRate F v r (B r) (C r) ↔ rH < r) := by
  have hrPos : 0 < r := hlo.trans_le hr.1
  have hCoeff : 0 < jordanArealRadius r (F v)/2 :=
    div_pos (div_pos hrPos (Real.sqrt_pos.2 hF)) (by norm_num)
  have hValue := jordan_outgoing_plateau_rate (B := B r) (C := C r) hrPos hF hCalibrated
  rw [mul_div_cancel_left₀ _ hF.ne'] at hValue
  refine ⟨by positivity, (jordan_ingoing_plateau_rate hF).2, ?_, ?_, ?_⟩
  · simp only [hValue, mul_neg_iff, hCoeff, true_and, not_lt_of_gt hCoeff, false_and,
      or_false, sub_neg]
    exact hOptical.lt_iff_lt hr hH
  · rw [hValue, mul_eq_zero, or_iff_right hCoeff.ne', sub_eq_zero]
    exact ⟨fun h => hOptical.injOn hr hH h, fun h => by rw [h]⟩
  · rw [hValue, mul_pos_iff_of_pos_left hCoeff, sub_pos]
    exact hOptical.lt_iff_lt hH hr

/-- One nonzero time pad works for the whole forming collar, the
designated ray and the same calibrated factor. The coefficient is
the optical rate along that ray, with any continuous extension
outside the rank at which the plateau is installed. -/
theorem forming_joint_plateau {lo hi vH lapse : ℝ} (hlo : 0 < lo)
    {B C opticalDerivative : ℝ × ℝ → ℝ} {anchor rayCoefficient : ℝ → ℝ}
    (hB : Continuous B) (hC : Continuous C) (hD : Continuous opticalDerivative)
    (hAnchor : ContinuousAt anchor vH) (hAnchorInside : anchor vH ∈ Ioo lo hi)
    (hLapse : lapse ∈ Ioo (0 : ℝ) 1) (hCoefficient : Continuous rayCoefficient)
    (hCalibration : ∀ᶠ v in 𝓝 vH, rayCoefficient v = B (v, anchor v)*C (v, anchor v)/anchor v)
    (hReserve : ∀ r ∈ Icc lo hi, 0 < B (vH,r) ∧ 0 < C (vH,r) ∧ 0 < opticalDerivative (vH,r))
    (hDerivative : ∀ v r, r ∈ Icc lo hi →
      HasDerivAt (fun s => B (v,s)*C (v,s)/s) (opticalDerivative (v,r)) r) :
    ∃ (F : ℝ → ℝ) (pad : ℝ), 0 < pad ∧ F vH = lapse^2 ∧
      ∀ v, dist v vH < pad → F v ∈ Ioo (0 : ℝ) 1 ∧ anchor v ∈ Ioo lo hi ∧
      ∀ r ∈ Icc lo hi, 0 < B (v,r)*C (v,r)/2 ∧ jordanIngoingAreaRate F v r < 0 ∧
        (jordanOutgoingAreaRate F v r (B (v,r)) (C (v,r)) < 0 ↔ r < anchor v) ∧
        (jordanOutgoingAreaRate F v r (B (v,r)) (C (v,r)) = 0 ↔ r = anchor v) ∧
        (0 < jordanOutgoingAreaRate F v r (B (v,r)) (C (v,r)) ↔ anchor v < r) := by
  let good := {p : ℝ × ℝ | 0 < B p ∧ 0 < C p ∧ 0 < opticalDerivative p}
  have hg : IsOpen good := (isOpen_lt continuous_const hB).inter
    ((isOpen_lt continuous_const hC).inter (isOpen_lt continuous_const hD))
  have hsubset : ({vH} : Set ℝ) ×ˢ Icc lo hi ⊆ good := by
    intro p hp
    obtain ⟨v, r⟩ := p
    obtain ⟨hv, hr⟩ := hp
    have hv' : v = vH := hv
    subst v
    exact hReserve r hr
  obtain ⟨timePad, radialPad, hOpenTime, _, hTime, hRadial, hProduct⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hg hsubset
  have hGood : ∀ᶠ v in 𝓝 vH, ∀ r ∈ Icc lo hi, (v,r) ∈ good := by
    filter_upwards [hOpenTime.mem_nhds (hTime (by simp))] with v hv
    exact fun r hr => hProduct ⟨hv, hRadial hr⟩
  have hStay : ∀ᶠ v in 𝓝 vH, anchor v ∈ Ioo lo hi :=
    hAnchor.preimage_mem_nhds (isOpen_Ioo.mem_nhds hAnchorInside)
  obtain ⟨F, meanPad, hMeanPad, hInit, hMean⟩ := forming_plateau_factor_exists hLapse hCoefficient
  have hMeanOpen : ∀ᶠ v in 𝓝 vH, dist v vH < meanPad :=
    Metric.eventually_nhds_iff.mpr ⟨meanPad, hMeanPad, fun _ hv => hv⟩
  have hJoint := ((hGood.and hStay).and hCalibration).and hMeanOpen
  obtain ⟨pad, hpad, hHeld⟩ := Metric.eventually_nhds_iff.mp hJoint
  refine ⟨F, pad, hpad, hInit, fun v hv => ?_⟩
  obtain ⟨⟨⟨hGoodV, hAnchorV⟩, hCalibV⟩, hMeanV⟩ := hHeld hv
  obtain ⟨hAdmissible, hF⟩ := hMean v hMeanV
  have hOptical : StrictMonoOn (fun s => B (v,s)*C (v,s)/s) (Icc lo hi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun r hr => (hDerivative _ _ hr).continuousAt.continuousWithinAt
    · intro r hr
      have h := interior_subset hr
      rw [(hDerivative _ _ h).deriv]
      exact (hGoodV r h).2.2
  rw [hCalibV] at hF
  exact ⟨hAdmissible, hAnchorV, fun r hr =>
    jordan_formed_trapping_band (Ioo_subset_Icc_self hAnchorV) hr hlo (hGoodV r hr).1
      (hGoodV r hr).2.1 hAdmissible.1 hOptical hF⟩

#print axioms jordan_outgoing_plateau_rate
#print axioms jordan_ingoing_plateau_rate
#print axioms forming_plateau_factor_exists
#print axioms jordan_formed_trapping_band
#print axioms forming_joint_plateau

end SixBirdsBH.Singularity
