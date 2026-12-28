import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! The outgoing Volterra operator for the real stationary scattering potential.
The exponential of the remaining potential mass provides a weighted norm. -/
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal Interval

namespace SixBirdsBH.SoftHair.Greybody

def outgoingTail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : E :=
  ∫ y in Ioi x, f y

theorem outgoing_tail_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (outgoingTail f) (-f x) x := by
  have he (t : ℝ) : outgoingTail f t = (∫ y, f y) - (∫ y in Iic (0 : ℝ), f y) -
        ∫ y in (0 : ℝ)..t, f y := by
    have hcomp := intervalIntegral.integral_Iic_add_Ioi (b := t) hi.integrableOn hi.integrableOn
    have hmove := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := t)
      hi.integrableOn hi.integrableOn
    dsimp [outgoingTail]
    rw [← hcomp, ← hmove]
    abel
  rw [show outgoingTail f = _ from funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0)
    hi.intervalIntegrable hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem outgoing_tail_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) :
    Tendsto (outgoingTail f) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone
    (f := f) (s := fun x : ℝ => Ioi x) (μ := volume) (fun _ => measurableSet_Ioi)
    (fun _ _ hle => Ioi_subset_Ioi hle) ⟨0, hf.integrableOn⟩
  have he : (⋂ x : ℝ, Ioi x) = ∅ := by
    ext y
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false]
    exact fun h => (h y).false
  simpa [he, outgoingTail] using h

theorem outgoing_tail_tendsto_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) :
    Tendsto (outgoingTail f) atBot (𝓝 (∫ y, f y)) := by
  have h := tendsto_setIntegral_of_monotone
    (ι := ℝᵒᵈ) (f := f) (s := fun x : ℝᵒᵈ => Ioi (OrderDual.ofDual x)) (μ := volume)
    (fun _ => measurableSet_Ioi) (fun _ _ hle => Ioi_subset_Ioi hle) hf.integrableOn
  have he : (⋃ x : ℝ, Ioi x) = univ := by
    ext y
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    exact ⟨y - 1, by linarith⟩
  change Tendsto (outgoingTail f) atBot (𝓝 (∫ y in ⋃ x : ℝ, Ioi x, f y)) at h
  simpa [he] using h

def volterraWeight (V : ℝ → ℝ) (k x : ℝ) : ℝ :=
  Real.exp (outgoingTail V x / k)

private theorem volterra_weight_bounds (V : ℝ → ℝ) {k : ℝ} (hk : 0 < k)
    (hi : Integrable V) (hn : ∀ x, 0 ≤ V x) (x : ℝ) :
    1 ≤ volterraWeight V k x ∧ volterraWeight V k x ≤ Real.exp ((∫ y, V y) / k) := by
  have hp : 0 ≤ outgoingTail V x := integral_nonneg hn
  have hq : outgoingTail V x ≤ ∫ y, V y :=
    setIntegral_le_integral hi (ae_of_all _ hn)
  exact ⟨Real.one_le_exp_iff.mpr (div_nonneg hp hk.le),
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hq hk.le)⟩

private theorem volterra_weight_derivative {V : ℝ → ℝ} {k : ℝ}
    (hc : Continuous V) (hi : Integrable V) (x : ℝ) :
    HasDerivAt (volterraWeight V k) (-(V x / k * volterraWeight V k x)) x := by
  convert ((outgoing_tail_derivative hc hi x).div_const k).exp using 1
  simp only [volterraWeight, neg_div]
  ring

private theorem integrable_potential_weight {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Continuous V) (hi : Integrable V) (hp : ∀ x, 0 ≤ V x) :
    Integrable fun x => V x / k * volterraWeight V k x := by
  have hw : Continuous (volterraWeight V k) :=
    continuous_iff_continuousAt.mpr fun x => (volterra_weight_derivative hc hi x).continuousAt
  refine ((hi.div_const k).mul_const (Real.exp ((∫ y, V y) / k))).mono'
    ((hc.div_const k).mul hw).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hwpos : 0 < volterraWeight V k x := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hp x) hk.le) hwpos.le)]
  exact mul_le_mul_of_nonneg_left (volterra_weight_bounds V hk hi hp x).2 (div_nonneg (hp x) hk.le)

theorem volterra_weight_integral {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Continuous V) (hi : Integrable V) (hp : ∀ x, 0 ≤ V x) (x : ℝ) :
    (∫ y in Ioi x, V y / k * volterraWeight V k y) = volterraWeight V k x - 1 := by
  have ht : Tendsto (volterraWeight V k) atTop (𝓝 1) := by
    unfold volterraWeight
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp (by
      simpa using (outgoing_tail_tendsto_zero hi).div_const k)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := x) (fun y _ => volterra_weight_derivative (k := k) hc hi y)
    (integrable_potential_weight hk hc hi hp).neg.integrableOn ht
  rw [integral_neg] at he
  linarith

def outgoingPlaneWave (k x : ℝ) : ℂ :=
  Complex.exp ((k * x : ℝ) * Complex.I)

def radialVolterra (V : ℝ → ℝ) (k : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi x, (Real.sin (k * (y - x)) * (V y / k)) • f y

private theorem integrable_volterra_oscillation
    {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ} {χ : ℝ → ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V)
    (hf : Continuous f) (hχ : Continuous χ) (hχb : ∀ x, |χ x| ≤ 1) (hg : Integrable g)
    (hbound : ∀ x, (V x / k) * ‖f x‖ ≤ g x) :
    Integrable fun x => (χ x * (V x / k)) • f x := by
  apply hg.mono' (((hχ.mul (hVc.div_const k)).smul hf).aestronglyMeasurable)
  filter_upwards with x
  change ‖(χ x * (V x / k)) • f x‖ ≤ g x
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (hV x) hk.le), mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (div_nonneg (hV x) hk.le) (norm_nonneg _))
    (hχb x)).trans (hbound x)

private theorem radial_volterra_split
    {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V)
    (hf : Continuous f) {g : ℝ → ℝ} (hg : Integrable g)
    (hbound : ∀ x, (V x / k) * ‖f x‖ ≤ g x) (x : ℝ) :
    radialVolterra V k f x =
      Real.cos (k * x) • outgoingTail (fun y => (Real.sin (k * y) * (V y / k)) • f y) x -
      Real.sin (k * x) • outgoingTail (fun y => (Real.cos (k * y) * (V y / k)) • f y) x := by
  let Ksin (y : ℝ) := (Real.sin (k * y) * (V y / k)) • f y
  let Kcos (y : ℝ) := (Real.cos (k * y) * (V y / k)) • f y
  have hSin : Integrable Ksin := integrable_volterra_oscillation hk hV hVc hf
    (by fun_prop) (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hg hbound
  have hCos : Integrable Kcos := integrable_volterra_oscillation hk hV hVc hf
    (by fun_prop) (fun _ => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hg hbound
  have hp (y : ℝ) : (Real.sin (k * (y - x)) * (V y / k)) • f y =
      Real.cos (k * x) • Ksin y - Real.sin (k * x) • Kcos y := by
    simp only [mul_sub k, Real.sin_sub, sub_mul, sub_smul, smul_smul, Ksin, Kcos]
    congr 2 <;> ring
  simp only [radialVolterra, hp, outgoingTail]
  calc
    _ = (∫ y in Ioi x, Real.cos (k * x) • Ksin y) -
        (∫ y in Ioi x, Real.sin (k * x) • Kcos y) :=
      integral_sub (hSin.smul (Real.cos (k * x))).integrableOn
        (hCos.smul (Real.sin (k * x))).integrableOn
    _ = _ := by rw [integral_smul, integral_smul]

private theorem radial_volterra_continuous
    {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V)
    (hf : Continuous f) {g : ℝ → ℝ} (hg : Integrable g)
    (hbound : ∀ x, (V x / k) * ‖f x‖ ≤ g x) : Continuous (radialVolterra V k f) := by
  have hs : Continuous (outgoingTail (fun y => (Real.sin (k * y) * (V y / k)) • f y)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (outgoing_tail_derivative (by fun_prop)
        (integrable_volterra_oscillation hk hV hVc hf (by fun_prop)
          (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hg hbound) x).continuousAt
  have hc : Continuous (outgoingTail (fun y => (Real.cos (k * y) * (V y / k)) • f y)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (outgoing_tail_derivative (by fun_prop)
        (integrable_volterra_oscillation hk hV hVc hf (by fun_prop)
          (fun _ => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hg hbound) x).continuousAt
  rw [show radialVolterra V k f = _ from funext (radial_volterra_split hk hV hVc hf hg hbound)]
  exact ((show Continuous fun x => Real.cos (k * x) by fun_prop).smul hs).sub
    ((show Continuous fun x => Real.sin (k * x) by fun_prop).smul hc)

private theorem radial_volterra_norm_le
    {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V)
    (hf : Continuous f) {g : ℝ → ℝ} (hg : Integrable g)
    (hbound : ∀ x, (V x / k) * ‖f x‖ ≤ g x) (x : ℝ) :
    ‖radialVolterra V k f x‖ ≤ outgoingTail g x := by
  have hs : ∀ y, |Real.sin (k * (y - x))| ≤ 1 :=
    fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hi := integrable_volterra_oscillation hk hV hVc hf
    (show Continuous (fun y => Real.sin (k * (y - x))) by fun_prop) hs hg hbound
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm.integrableOn
    hg.integrableOn fun y => ?_)
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (hV y) hk.le), mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (div_nonneg (hV y) hk.le) (norm_nonneg _))
    (hs y)).trans (hbound y)

private theorem outgoing_plane_norm (k x : ℝ) : ‖outgoingPlaneWave k x‖ = 1 := by
  rw [outgoingPlaneWave, Complex.norm_exp]
  simp [Complex.mul_re]

private def weightedVolterraInput (V : ℝ → ℝ) (k : ℝ) (g : ℝ →ᵇ ℂ) (x : ℝ) : ℂ :=
  volterraWeight V k x • g x

private theorem weighted_volterra_continuous {V : ℝ → ℝ} {k : ℝ}
    (hc : Continuous V) (hi : Integrable V) (g : ℝ →ᵇ ℂ) :
    Continuous (weightedVolterraInput V k g) := by
  have hw : Continuous (volterraWeight V k) :=
    continuous_iff_continuousAt.mpr fun x => (volterra_weight_derivative hc hi x).continuousAt
  exact hw.smul g.continuous

private theorem weighted_volterra_bound {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (g : ℝ →ᵇ ℂ) (x : ℝ) :
    (V x / k) * ‖weightedVolterraInput V k g x‖ ≤ V x / k * volterraWeight V k x * ‖g‖ := by
  have hw : 0 ≤ volterraWeight V k x := (Real.exp_pos _).le
  rw [weightedVolterraInput, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (mul_nonneg (div_nonneg (hV x) hk.le) hw)

private theorem radial_weighted_volterra_bound {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V) (g : ℝ →ᵇ ℂ) (x : ℝ) :
    ‖radialVolterra V k (weightedVolterraInput V k g) x‖ ≤ (volterraWeight V k x - 1) * ‖g‖ := by
  have h := radial_volterra_norm_le hk hV hc (weighted_volterra_continuous hc hi g)
    ((integrable_potential_weight hk hc hi hV).mul_const ‖g‖) (weighted_volterra_bound hk hV g) x
  rwa [outgoingTail, integral_mul_const, volterra_weight_integral hk hc hi hV] at h

private def normalizedVolterraStep {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V) (g : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x =>
    (volterraWeight V k x)⁻¹ • (outgoingPlaneWave k x +
      radialVolterra V k (weightedVolterraInput V k g) x)) (by
    have hw : Continuous (volterraWeight V k) :=
      continuous_iff_continuousAt.mpr fun x => (volterra_weight_derivative hc hi x).continuousAt
    have hW : Continuous fun x => outgoingPlaneWave k x := by unfold outgoingPlaneWave; fun_prop
    have hK := radial_volterra_continuous hk hV hc (weighted_volterra_continuous hc hi g)
      ((integrable_potential_weight hk hc hi hV).mul_const ‖g‖) (weighted_volterra_bound hk hV g)
    exact (hw.inv₀ (fun _ => (Real.exp_pos _).ne')).smul (hW.add hK))
    (1 + ‖g‖) (by
      intro x
      let w := volterraWeight V k x
      have hwp : 0 < w := Real.exp_pos _
      have hw₁ : 1 ≤ w := (volterra_weight_bounds V hk hi hV x).1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le)]
      calc
        _ ≤ w⁻¹ * (1 + (w - 1) * ‖g‖) := mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by
            rw [outgoing_plane_norm]
            exact add_le_add le_rfl (radial_weighted_volterra_bound hk hV hc hi g x)))
          (inv_nonneg.mpr hwp.le)
        _ = (1 + (w - 1) * ‖g‖) / w := by ring
        _ ≤ 1 + ‖g‖ := (div_le_iff₀ hwp).mpr (by
          nlinarith only [hw₁, norm_nonneg g]))

private theorem normalized_step_difference {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V)
    (f g : ℝ →ᵇ ℂ) (x : ℝ) :
    (normalizedVolterraStep hk hV hc hi f - normalizedVolterraStep hk hV hc hi g) x =
      (volterraWeight V k x)⁻¹ • radialVolterra V k (weightedVolterraInput V k (f - g)) x := by
  let χ (y : ℝ) := Real.sin (k * (y - x))
  have hInt (u : ℝ →ᵇ ℂ) : Integrable (fun y => (χ y * (V y / k)) • weightedVolterraInput V k u y) :=
    integrable_volterra_oscillation hk hV hc (weighted_volterra_continuous hc hi u)
      (by unfold χ; fun_prop) (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
      ((integrable_potential_weight hk hc hi hV).mul_const ‖u‖) (weighted_volterra_bound hk hV u)
  have hd : radialVolterra V k (weightedVolterraInput V k (f - g)) x =
      radialVolterra V k (weightedVolterraInput V k f) x -
        radialVolterra V k (weightedVolterraInput V k g) x := by
    simp only [radialVolterra, weightedVolterraInput, BoundedContinuousFunction.sub_apply, smul_sub]
    exact integral_sub (hInt f).integrableOn (hInt g).integrableOn
  rw [hd]
  change ((volterraWeight V k x)⁻¹ • (outgoingPlaneWave k x +
    radialVolterra V k (weightedVolterraInput V k f) x) : ℂ) -
    (volterraWeight V k x)⁻¹ • (outgoingPlaneWave k x +
    radialVolterra V k (weightedVolterraInput V k g) x) = _
  rw [← smul_sub, add_sub_add_left_eq_sub]

/-- The outgoing equation has a unique bounded continuous solution. The
bound uses the remaining potential mass at each point of the real line. -/
theorem outgoing_volterra_solution (V : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ x, ‖f x‖ ≤ volterraWeight V k x) ∧
      (∀ x, f x = outgoingPlaneWave k x + radialVolterra V k f x) ∧
      ∀ u : ℝ → ℂ, Continuous u → (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) →
        (∀ x, u x = outgoingPlaneWave k x + radialVolterra V k u x) → u = f := by
  let T := normalizedVolterraStep hk hV hc hi
  let W := Real.exp ((∫ y, V y) / k)
  have hW : 1 ≤ W := Real.one_le_exp_iff.mpr (div_nonneg (integral_nonneg hV) hk.le)
  have hWp : 0 < W := zero_lt_one.trans_le hW
  let b : ℝ≥0 := ⟨1 - W⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hW)⟩
  let B : Set (ℝ →ᵇ ℂ) := Metric.closedBall 0 1
  have hT : ContractingWith b T := by
    refine ⟨?_, ?_⟩
    · change 1 - W⁻¹ < (1 : ℝ)
      have := inv_pos.mpr hWp
      linarith
    · rw [lipschitzWith_iff_dist_le_mul]
      intro f g
      rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      let w := volterraWeight V k x
      have hw : 1 ≤ w := (volterra_weight_bounds V hk hi hV x).1
      have hwp : 0 < w := zero_lt_one.trans_le hw
      have hiw : W⁻¹ ≤ w⁻¹ := (inv_le_inv₀ hWp hwp).mpr (volterra_weight_bounds V hk hi hV x).2
      rw [normalized_step_difference, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le)]
      calc
        _ ≤ w⁻¹ * ((w - 1) * ‖f - g‖) := mul_le_mul_of_nonneg_left
          (radial_weighted_volterra_bound hk hV hc hi (f - g) x) (inv_nonneg.mpr hwp.le)
        _ = (1 - w⁻¹) * ‖f - g‖ := by field_simp [hwp.ne']
        _ ≤ (b : ℝ) * ‖f - g‖ :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left hiw 1) (norm_nonneg _)
  have hmap : MapsTo T B B := by
    intro g hg
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le (by norm_num)]
    intro x
    have hgn : ‖g‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hg
    let w := volterraWeight V k x
    have hw := (volterra_weight_bounds V hk hi hV x).1
    have hwp : 0 < w := zero_lt_one.trans_le hw
    change ‖w⁻¹ • (outgoingPlaneWave k x + radialVolterra V k (weightedVolterraInput V k g) x)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le)]
    calc
      _ ≤ w⁻¹ * (1 + (w - 1) * ‖g‖) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (by
          rw [outgoing_plane_norm]
          exact add_le_add le_rfl (radial_weighted_volterra_bound hk hV hc hi g x)))
        (inv_nonneg.mpr hwp.le)
      _ ≤ w⁻¹ * w := mul_le_mul_of_nonneg_left (by
        have h := mul_le_of_le_one_right (sub_nonneg.mpr hw) hgn
        linarith) (inv_nonneg.mpr hwp.le)
      _ = 1 := inv_mul_cancel₀ hwp.ne'
  have hcontract : ContractingWith b (hmap.restrict T B B) := by
    refine ⟨hT.1, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    exact hT.2.dist_le_mul f.val g.val
  have hzero : (0 : ℝ →ᵇ ℂ) ∈ B := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨g, hg, hfixed, -, -⟩ := hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmap
    hzero (edist_ne_top 0 (T 0))
  have hgn : ‖g‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hg
  refine ⟨weightedVolterraInput V k g, weighted_volterra_continuous hc hi g, ?_, ?_, ?_⟩
  · intro x
    have hw : 0 ≤ volterraWeight V k x := (Real.exp_pos _).le
    rw [weightedVolterraInput, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw ((g.norm_coe_le_norm x).trans hgn)
  · intro x
    have he := congrArg (fun u : ℝ →ᵇ ℂ => u x) hfixed.eq
    change (volterraWeight V k x)⁻¹ •
      (outgoingPlaneWave k x + radialVolterra V k (weightedVolterraInput V k g) x) = g x at he
    have hw : volterraWeight V k x ≠ 0 := (Real.exp_pos _).ne'
    rw [weightedVolterraInput, ← he, smul_smul, mul_inv_cancel₀ hw, one_smul]
  · intro u hu hb hsol
    obtain ⟨B, hB⟩ := hb
    have hw : Continuous (volterraWeight V k) :=
      continuous_iff_continuousAt.mpr fun x => (volterra_weight_derivative hc hi x).continuousAt
    let z := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => (volterraWeight V k x)⁻¹ • u x)
      ((hw.inv₀ (fun _ => (Real.exp_pos _).ne')).smul hu) B (by
        intro x
        have hwp : 0 < volterraWeight V k x := Real.exp_pos _
        have hwi := inv_le_one_of_one_le₀ (volterra_weight_bounds V hk hi hV x).1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le)]
        exact (mul_le_of_le_one_left (norm_nonneg _) hwi).trans (hB x))
    have huz : weightedVolterraInput V k z = u := by
      funext x
      change volterraWeight V k x • ((volterraWeight V k x)⁻¹ • u x) = u x
      have hwp : volterraWeight V k x ≠ 0 := (Real.exp_pos _).ne'
      rw [smul_smul, mul_inv_cancel₀ hwp, one_smul]
    have hzf : Function.IsFixedPt T z := by
      ext x
      change (volterraWeight V k x)⁻¹ •
        (outgoingPlaneWave k x + radialVolterra V k (weightedVolterraInput V k z) x) =
        (volterraWeight V k x)⁻¹ • u x
      rw [huz, ← hsol x]
    rw [← huz, hT.fixedPoint_unique' hzf hfixed]

def volterraSeriesTerm (V : ℝ → ℝ) (k : ℝ) (seed : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => seed
  | n + 1 => radialVolterra V k (volterraSeriesTerm V k seed n)

private theorem volterra_tail_power_integral {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Continuous V) (hi : Integrable V) (hp : ∀ x, 0 ≤ V x) (n : ℕ) :
    let A (x : ℝ) := outgoingTail V x / k
    let g (x : ℝ) := V x / k * (A x ^ n / n.factorial)
    Integrable g ∧ ∀ x, outgoingTail g x = A x ^ (n + 1) / (n + 1).factorial := by
  dsimp only
  let A (x : ℝ) := outgoingTail V x / k
  let g (x : ℝ) := V x / k * (A x ^ n / n.factorial)
  let B := (∫ y, V y) / k
  have hA (x : ℝ) : HasDerivAt A (-(V x / k)) x := by
    simpa only [neg_div] using (outgoing_tail_derivative hc hi x).div_const k
  have hAl (x : ℝ) : 0 ≤ A x := div_nonneg (integral_nonneg hp) hk.le
  have hAu (x : ℝ) : A x ≤ B :=
    div_le_div_of_nonneg_right (setIntegral_le_integral hi (ae_of_all _ hp)) hk.le
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hg : Integrable g := by
    apply ((hi.div_const k).mul_const (B ^ n / n.factorial)).mono'
      (((hc.div_const k).mul ((hAc.pow n).div_const _)).aestronglyMeasurable)
    filter_upwards with x
    change ‖g x‖ ≤ _
    have hVx := div_nonneg (hp x) hk.le
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hVx (div_nonneg (pow_nonneg (hAl x) _) (by positivity)))]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hAl x) (hAu x) n) (by positivity)) hVx
  refine ⟨hg, fun x => ?_⟩
  have hd (y : ℝ) : HasDerivAt (fun z => A z ^ (n + 1) / (n + 1).factorial) (-g y) y := by
    convert ((hA y).pow (n + 1)).div_const ((n + 1).factorial : ℝ) using 1
    simp only [g, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [show (n.factorial : ℝ) ≠ 0 by positivity,
      show (↑n + 1 : ℝ) ≠ 0 by positivity]
  have ht : Tendsto (fun z => A z ^ (n + 1) / (n + 1).factorial) atTop (𝓝 0) := by
    have hAz : Tendsto A atTop (𝓝 0) := by
      simpa only [zero_div] using (outgoing_tail_tendsto_zero hi).div_const k
    simpa using (hAz.pow (n + 1)).div_const ((n + 1).factorial : ℝ)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := x) (fun y _ => hd y) hg.neg.integrableOn ht
  rw [integral_neg, zero_sub, neg_inj] at he
  exact he

theorem volterra_series_term_bound {V : ℝ → ℝ} {k B : ℝ} (hk : 0 < k)
    (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V) {seed : ℝ → ℂ}
    (hs : Continuous seed) (hsb : ∀ x, ‖seed x‖ ≤ B) (n : ℕ) :
    Continuous (volterraSeriesTerm V k seed n) ∧
      ∀ x, ‖volterraSeriesTerm V k seed n x‖ ≤ B * ((outgoingTail V x / k) ^ n / n.factorial) := by
  induction n with
  | zero => exact ⟨hs, by simpa [volterraSeriesTerm] using hsb⟩
  | succ n ih =>
      let g (x : ℝ) := V x / k * ((outgoingTail V x / k) ^ n / n.factorial) * B
      obtain ⟨hgi, hgt⟩ := volterra_tail_power_integral hk hc hi hV n
      have hB' (x : ℝ) : (V x / k) * ‖volterraSeriesTerm V k seed n x‖ ≤ g x := by
        calc
          _ ≤ (V x / k) * (B * ((outgoingTail V x / k) ^ n / n.factorial)) :=
            mul_le_mul_of_nonneg_left (ih.2 x) (div_nonneg (hV x) hk.le)
          _ = g x := by dsimp only [g]; ring
      refine ⟨radial_volterra_continuous hk hV hc ih.1 (hgi.mul_const B) hB', fun x => ?_⟩
      have h := radial_volterra_norm_le hk hV hc ih.1 (hgi.mul_const B) hB' x
      change ‖volterraSeriesTerm V k seed (n + 1) x‖ ≤ outgoingTail g x at h
      convert h using 1
      change _ = ∫ y in Ioi x, g y
      rw [show (fun y => g y) = _ from rfl, integral_mul_const, ← outgoingTail, hgt]
      ring

private theorem radial_volterra_add {V : ℝ → ℝ} {k : ℝ} {f g : ℝ → ℂ} (x : ℝ)
    (hf : Integrable fun y => (Real.sin (k * (y - x)) * (V y / k)) • f y)
    (hg : Integrable fun y => (Real.sin (k * (y - x)) * (V y / k)) • g y) :
    radialVolterra V k (f + g) x = radialVolterra V k f x + radialVolterra V k g x := by
  simp only [radialVolterra, Pi.add_apply, smul_add]
  exact integral_add hf.integrableOn hg.integrableOn

/-- The same solution is the uniform sum of the outgoing Volterra series,
whose n-th iterate is bounded by the n-th exponential term. -/
theorem outgoing_volterra_series {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hc : Continuous V) (hi : Integrable V)
    (hf : Continuous f) (hfb : ∀ x, ‖f x‖ ≤ volterraWeight V k x)
    (hsol : ∀ x, f x = outgoingPlaneWave k x + radialVolterra V k f x) :
    (∀ n x, ‖volterraSeriesTerm V k (outgoingPlaneWave k) n x‖ ≤
      ((∫ y, V y) / k) ^ n / n.factorial) ∧
    TendstoUniformly (fun n x => ∑ j ∈ Finset.range n,
      volterraSeriesTerm V k (outgoingPlaneWave k) j x) f atTop := by
  let p := volterraSeriesTerm V k (outgoingPlaneWave k)
  let r := volterraSeriesTerm V k f
  let Q := (∫ y, V y) / k
  let W := Real.exp Q
  have hA (x : ℝ) : 0 ≤ outgoingTail V x / k :=
    div_nonneg (integral_nonneg hV) hk.le
  have hAq (x : ℝ) : outgoingTail V x / k ≤ Q :=
    div_le_div_of_nonneg_right (setIntegral_le_integral hi (ae_of_all _ hV)) hk.le
  have hpow (x : ℝ) (n : ℕ) :
      (outgoingTail V x / k) ^ n / n.factorial ≤ Q ^ n / n.factorial := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hA x) (hAq x) n) (by positivity)
  have hp := volterra_series_term_bound hk hV hc hi
    (show Continuous (outgoingPlaneWave k) by unfold outgoingPlaneWave; fun_prop)
    (fun x => (outgoing_plane_norm k x).le)
  have hr := volterra_series_term_bound hk hV hc hi hf
    (fun x => (hfb x).trans (volterra_weight_bounds V hk hi hV x).2)
  have hp' n x : ‖p n x‖ ≤ Q ^ n / n.factorial := by
    simpa only [one_mul] using (hp n).2 x |>.trans (mul_le_mul_of_nonneg_left (hpow x n) zero_le_one)
  have hr' n x : ‖r n x‖ ≤ W * (Q ^ n / n.factorial) :=
    ((hr n).2 x).trans (mul_le_mul_of_nonneg_left (hpow x n) (Real.exp_pos Q).le)
  have hosc {u : ℝ → ℂ} {B : ℝ} (hu : Continuous u) (hub : ∀ y, ‖u y‖ ≤ B) (x : ℝ) :
      Integrable (fun y => (Real.sin (k * (y - x)) * (V y / k)) • u y) :=
    integrable_volterra_oscillation hk hV hc hu (by fun_prop)
      (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
      ((hi.div_const k).mul_const B)
      (fun y => mul_le_mul_of_nonneg_left (hub y) (div_nonneg (hV y) hk.le))
  have hstep (n : ℕ) : r n = p n + r (n + 1) := by
    induction n with
    | zero => exact funext hsol
    | succ n ih =>
        funext x
        change radialVolterra V k (r n) x =
          radialVolterra V k (p n) x + radialVolterra V k (r (n + 1)) x
        rw [ih, radial_volterra_add x (hosc (hp n).1 (hp' n) x)
          (hosc (hr (n + 1)).1 (hr' (n + 1)) x)]
  have hsum (n : ℕ) (x : ℝ) : f x = (∑ j ∈ Finset.range n, p j x) + r n x := by
    induction n with
    | zero => simp [r, volterraSeriesTerm]
    | succ n ih =>
        have h := congrFun (hstep n) x
        change r n x = p n x + r (n + 1) x at h
        rw [ih, Finset.sum_range_succ, h]
        abel
  refine ⟨hp', Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  have ht : Tendsto (fun n : ℕ => W * (Q ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial Q).tendsto_atTop_zero.const_mul W
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_eq_norm]
  have he : f x - (∑ j ∈ Finset.range n, p j x) = r n x := by rw [hsum n x]; abel
  rw [show f x - (∑ j ∈ Finset.range n, volterraSeriesTerm V k (outgoingPlaneWave k) j x) =
      r n x from he]
  exact (hr' n x).trans_lt hn

def outgoingPlaneVelocity (k x : ℝ) : ℂ :=
  (k : ℂ) * Complex.I * outgoingPlaneWave k x

private theorem outgoing_plane_derivative (k x : ℝ) :
    HasDerivAt (outgoingPlaneWave k) (outgoingPlaneVelocity k x) x := by
  have h := ((((hasDerivAt_id x).const_mul k).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (((k * y : ℝ) : ℂ) * Complex.I)) _ x
  simpa [outgoingPlaneVelocity, outgoingPlaneWave, mul_comm, mul_left_comm] using h

private theorem outgoing_plane_velocity_derivative (k x : ℝ) :
    HasDerivAt (outgoingPlaneVelocity k) ((-k ^ 2) • outgoingPlaneWave k x) x := by
  convert (outgoing_plane_derivative k x).const_mul ((k : ℂ) * Complex.I) using 1
  simp only [outgoingPlaneVelocity, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [← mul_assoc, show (k : ℂ) * Complex.I * ((k : ℂ) * Complex.I) = -((k : ℂ) ^ 2) by
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    ring]

private def jostOscillation (V : ℝ → ℝ) (k : ℝ) (f : ℝ → ℂ) (χ : ℝ → ℝ) (y : ℝ) : ℂ :=
  (χ (k * y) * (V y / k)) • f y

def jostVelocity (V : ℝ → ℝ) (k : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  outgoingPlaneVelocity k x -
    (k * Real.sin (k * x)) • outgoingTail (jostOscillation V k f Real.sin) x -
    (k * Real.cos (k * x)) • outgoingTail (jostOscillation V k f Real.cos) x

private theorem jost_oscillation_integrable {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ} {χ : ℝ → ℝ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V) (hVi : Integrable V)
    (hf : Continuous f) (hfb : ∀ x, ‖f x‖ ≤ volterraWeight V k x)
    (hχ : Continuous χ) (hχb : ∀ y, |χ y| ≤ 1) :
    Integrable (jostOscillation V k f χ) :=
  integrable_volterra_oscillation hk hV hVc hf (hχ.comp (by fun_prop)) (fun _ => hχb _)
    (integrable_potential_weight hk hVc hVi hV)
    (fun x => mul_le_mul_of_nonneg_left (hfb x) (div_nonneg (hV x) hk.le))

/-- Differentiating the actual outgoing integral equation gives the radial
wave equation with the specified real potential. -/
theorem outgoing_volterra_radial_equation {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V) (hVi : Integrable V)
    (hf : Continuous f) (hfb : ∀ x, ‖f x‖ ≤ volterraWeight V k x)
    (hsol : ∀ x, f x = outgoingPlaneWave k x + radialVolterra V k f x) :
    (∀ x, HasDerivAt f (jostVelocity V k f x) x) ∧
      ∀ x, HasDerivAt (jostVelocity V k f) ((V x - k ^ 2) • f x) x := by
  let S := outgoingTail (jostOscillation V k f Real.sin)
  let C := outgoingTail (jostOscillation V k f Real.cos)
  have hS (x : ℝ) : HasDerivAt S (-((Real.sin (k * x) * (V x / k)) • f x)) x :=
    outgoing_tail_derivative (by unfold jostOscillation; fun_prop)
      (jost_oscillation_integrable hk hV hVc hVi hf hfb Real.continuous_sin
        (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)) x
  have hC (x : ℝ) : HasDerivAt C (-((Real.cos (k * x) * (V x / k)) • f x)) x :=
    outgoing_tail_derivative (by unfold jostOscillation; fun_prop)
      (jost_oscillation_integrable hk hV hVc hVi hf hfb Real.continuous_cos
        (fun _ => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)) x
  have hsine (x : ℝ) : HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
  have hcosine (x : ℝ) : HasDerivAt (fun y => Real.cos (k * y)) (-(k * Real.sin (k * x))) x := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul k).cos
  have hform (x : ℝ) : f x = outgoingPlaneWave k x + Real.cos (k * x) • S x -
      Real.sin (k * x) • C x := by
    rw [hsol x, radial_volterra_split hk hV hVc hf (integrable_potential_weight hk hVc hVi hV)
      (fun y => mul_le_mul_of_nonneg_left (hfb y) (div_nonneg (hV y) hk.le))]
    change outgoingPlaneWave k x + (Real.cos (k * x) • S x - Real.sin (k * x) • C x) = _
    abel
  constructor
  · intro x
    have h := ((outgoing_plane_derivative k x).add ((hcosine x).smul (hS x))).sub
      ((hsine x).smul (hC x))
    change HasDerivAt (fun t => outgoingPlaneWave k t + Real.cos (k * t) • S t -
      Real.sin (k * t) • C t) _ x at h
    rw [show (fun t => outgoingPlaneWave k t + Real.cos (k * t) • S t -
      Real.sin (k * t) • C t) = f from (funext hform).symm] at h
    convert h using 1
    change outgoingPlaneVelocity k x - (k * Real.sin (k * x)) • S x -
      (k * Real.cos (k * x)) • C x = _
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
    ring
  · intro x
    have h := ((outgoing_plane_velocity_derivative k x).sub
      (((hsine x).const_mul k).smul (hS x))).sub (((hcosine x).const_mul k).smul (hC x))
    convert h using 1
    have htrig : (Real.sin (k * x) : ℂ) ^ 2 + (Real.cos (k * x) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (k * x)
    have hs := congrArg (fun z : ℂ => -((k : ℂ) ^ 2) * z) (hform x)
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_pow] at hs ⊢
    field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']
    linear_combination hs - (V x : ℂ) * f x * htrig

private theorem wave_error_tendsto_zero {l : Filter ℝ} {S C : ℝ → ℂ} {s c : ℂ}
    (k : ℝ) (hS : Tendsto S l (𝓝 s)) (hC : Tendsto C l (𝓝 c)) :
    Tendsto (fun x => Real.cos (k * x) • (S x - s) - Real.sin (k * x) • (C x - c))
        l (𝓝 0) ∧
      Tendsto (fun x => -(k * Real.sin (k * x)) • (S x - s) -
        (k * Real.cos (k * x)) • (C x - c)) l (𝓝 0) := by
  have hs : Tendsto (fun x => S x - s) l (𝓝 0) := by simpa using hS.sub_const s
  have hc : Tendsto (fun x => C x - c) l (𝓝 0) := by simpa using hC.sub_const c
  have bounded (χ : ℝ → ℝ) (B : ℝ) (hχ : ∀ x, |χ x| ≤ B) :
      IsBoundedUnder (· ≤ ·) l (norm ∘ χ) :=
    ⟨B, eventually_map.mpr (Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hχ x)⟩
  have hcos x : |Real.cos (k * x)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hsin x : |Real.sin (k * x)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  constructor
  · simpa using ((bounded _ 1 hcos).smul_tendsto_zero hs).sub
      ((bounded _ 1 hsin).smul_tendsto_zero hc)
  · have hks x : |-(k * Real.sin (k * x))| ≤ |k| := by
      rw [abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg k) (hsin x)
    have hkc x : |k * Real.cos (k * x)| ≤ |k| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg k) (hcos x)
    simpa using ((bounded _ |k| hks).smul_tendsto_zero hs).sub
      ((bounded _ |k| hkc).smul_tendsto_zero hc)

def radialCurrent (f v : ℂ) : ℝ :=
  f.re * v.im - f.im * v.re

theorem radial_current_wronskian (f v : ℂ) :
    star f * v - f * star v = (((2 * radialCurrent f v : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp only [radialCurrent, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

private theorem current_derivative_zero {f v : ℝ → ℂ} {P : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (P x • f x) x) (x : ℝ) :
    HasDerivAt (fun y => radialCurrent (f y) (v y)) 0 x := by
  have hfre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf x)
  have hfim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x)
  have hvre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv x)
  have hvim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hv x)
  convert (hfre.mul hvim).sub (hfim.mul hvre) using 1
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem radial_wronskian_constant {f v : ℝ → ℂ} {P : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (P x • f x) x) (x y : ℝ) :
    radialCurrent (f x) (v x) = radialCurrent (f y) (v y) :=
  is_const_of_deriv_eq_zero (fun t => (current_derivative_zero hf hv t).differentiableAt)
    (fun t => (current_derivative_zero hf hv t).deriv) x y

private theorem plane_components (k x : ℝ) :
    outgoingPlaneWave k x = (Real.cos (k * x) : ℂ) + (Real.sin (k * x) : ℂ) * Complex.I := by
  rw [outgoingPlaneWave, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem two_wave_expansion (k x : ℝ) (s c : ℂ) :
    let a := 1 + (s + Complex.I * c) / 2
    let b := (s - Complex.I * c) / 2
    a * outgoingPlaneWave k x + b * outgoingPlaneWave (-k) x =
      outgoingPlaneWave k x + Real.cos (k * x) • s - Real.sin (k * x) • c ∧
    a * outgoingPlaneVelocity k x + b * outgoingPlaneVelocity (-k) x =
      outgoingPlaneVelocity k x - (k * Real.sin (k * x)) • s - (k * Real.cos (k * x)) • c := by
  dsimp only
  constructor
  · rw [plane_components k x, plane_components (-k) x]
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.real_smul]
    linear_combination (Real.sin (k * x) : ℂ) * c * Complex.I_sq
  · simp only [outgoingPlaneVelocity, plane_components, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, Complex.real_smul, Complex.ofReal_mul]
    linear_combination (k : ℂ) *
      ((Real.sin (k * x) : ℂ) * s + (Real.cos (k * x) : ℂ) * c) * Complex.I_sq

private theorem current_two_waves (k : ℝ) (a b : ℂ) :
    radialCurrent (a + b) ((k : ℂ) * Complex.I * (a - b)) =
      k * (Complex.normSq a - Complex.normSq b) := by
  simp only [radialCurrent, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.normSq_apply]
  ring

private theorem plane_full_period (k : ℝ) (hk : k ≠ 0) (n : ℕ) :
    outgoingPlaneWave k (2 * Real.pi / k * n) = 1 := by
  have h : k * (2 * Real.pi / k * n) = n * (2 * Real.pi) := by field_simp
  rw [outgoingPlaneWave, h]
  simpa using (Complex.exp_mul_I_periodic.nsmul n (0 : ℝ))

private theorem current_limit_of_waves {l : Filter ℝ} (k : ℝ) (a b : ℂ)
    {f v : ℝ → ℂ} {X : ℕ → ℝ} (hX : Tendsto X atTop l)
    (hwave : ∀ n, outgoingPlaneWave k (X n) = 1 ∧ outgoingPlaneWave (-k) (X n) = 1)
    (hf : Tendsto (fun x => f x -
      (a * outgoingPlaneWave k x + b * outgoingPlaneWave (-k) x)) l (𝓝 0))
    (hv : Tendsto (fun x => v x -
      (a * outgoingPlaneVelocity k x + b * outgoingPlaneVelocity (-k) x)) l (𝓝 0)) :
    Tendsto (fun n => radialCurrent (f (X n)) (v (X n))) atTop
      (𝓝 (k * (Complex.normSq a - Complex.normSq b))) := by
  have h1 : Tendsto (fun n => f (X n) - (a + b)) atTop (𝓝 0) := by
    apply (hf.comp hX).congr
    intro n
    simp [(hwave n).1, (hwave n).2]
  have h2 : Tendsto (fun n => v (X n) - (k : ℂ) * Complex.I * (a - b)) atTop (𝓝 0) := by
    apply (hv.comp hX).congr
    intro n
    simp [outgoingPlaneVelocity, (hwave n).1, (hwave n).2]
    ring
  have hf' : Tendsto (fun n => f (X n)) atTop (𝓝 (a + b)) := by
    simpa using h1.add_const (a + b)
  have hv' : Tendsto (fun n => v (X n)) atTop (𝓝 ((k : ℂ) * Complex.I * (a - b))) := by
    simpa using h2.add_const ((k : ℂ) * Complex.I * (a - b))
  rw [← current_two_waves]
  exact (((Complex.continuous_re.tendsto _).comp hf').mul
    ((Complex.continuous_im.tendsto _).comp hv')).sub
    (((Complex.continuous_im.tendsto _).comp hf').mul
    ((Complex.continuous_re.tendsto _).comp hv'))

private theorem incident_coefficient_bound {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hi : Integrable V)
    (hfb : ∀ x, ‖f x‖ ≤ volterraWeight V k x)
    (hs : Integrable (jostOscillation V k f Real.sin))
    (hc : Integrable (jostOscillation V k f Real.cos)) :
    let s := ∫ y, jostOscillation V k f Real.sin y
    let c := ∫ y, jostOscillation V k f Real.cos y
    let Q := ∫ y, V y
    ‖1 + (s + Complex.I * c) / 2‖ ≤ 1 + Q * Real.exp (Q / k) / (2 * k) := by
  dsimp only
  let Z (y : ℝ) := jostOscillation V k f Real.sin y +
    Complex.I * jostOscillation V k f Real.cos y
  let Q := ∫ y, V y
  let W := Real.exp (Q / k)
  have hZ : Integrable Z := hs.add (hc.const_mul Complex.I)
  have hform (y : ℝ) : Z y =
      (Complex.I * outgoingPlaneWave (-k) y) * ((V y / k) • f y) := by
    simp only [Z, jostOscillation, plane_components, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (Real.sin (k * y) : ℂ) * (↑(V y / k) * f y) * Complex.I_sq
  have hnorm (y : ℝ) : ‖Z y‖ ≤ (V y / k) * W := by
    rw [hform, norm_mul, norm_mul, Complex.norm_I, outgoing_plane_norm, mul_one, one_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hV y) hk.le)]
    exact mul_le_mul_of_nonneg_left ((hfb y).trans (volterra_weight_bounds V hk hi hV y).2)
      (div_nonneg (hV y) hk.le)
  have hz : (∫ y, Z y) = (∫ y, jostOscillation V k f Real.sin y) +
      Complex.I * (∫ y, jostOscillation V k f Real.cos y) := by
    rw [show Z = _ from rfl, integral_add hs (hc.const_mul _), integral_const_mul]
  have hb : ‖∫ y, Z y‖ ≤ (Q / k) * W :=
    (norm_integral_le_integral_norm _).trans (by
      rw [← integral_div, ← integral_mul_const]
      exact integral_mono hZ.norm ((hi.div_const k).mul_const W) hnorm)
  rw [← hz]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖(∫ y, Z y) / 2‖ := norm_add_le _ _
    _ ≤ 1 + (Q / k * W) / 2 := by
      rw [norm_one, norm_div, show ‖(2 : ℂ)‖ = 2 by
        exact Complex.norm_natCast 2]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hb (show (0 : ℝ) ≤ 2 by norm_num))
    _ = _ := by change 1 + Q / k * W / 2 = 1 + Q * W / (2 * k); ring

/-- The two travelling-wave asymptotes and the flux identity follow from the
same outgoing solution and its real-potential wave equation. -/
theorem outgoing_volterra_scattering {V : ℝ → ℝ} {k : ℝ} {f : ℝ → ℂ}
    (hk : 0 < k) (hV : ∀ x, 0 ≤ V x) (hVc : Continuous V) (hVi : Integrable V)
    (hf : Continuous f) (hfb : ∀ x, ‖f x‖ ≤ volterraWeight V k x)
    (hsol : ∀ x, f x = outgoingPlaneWave k x + radialVolterra V k f x) :
    let v := jostVelocity V k f
    ∃ a b : ℂ,
      Tendsto (fun x => f x - outgoingPlaneWave k x) atTop (𝓝 0) ∧
      Tendsto (fun x => v x - outgoingPlaneVelocity k x) atTop (𝓝 0) ∧
      Tendsto (fun x => f x - (a * outgoingPlaneWave k x + b * outgoingPlaneWave (-k) x))
        atBot (𝓝 0) ∧
      Tendsto (fun x => v x - (a * outgoingPlaneVelocity k x + b * outgoingPlaneVelocity (-k) x))
        atBot (𝓝 0) ∧
      Complex.normSq a - Complex.normSq b = 1 ∧
      ‖a‖ ≤ 1 + (∫ y, V y) * Real.exp ((∫ y, V y) / k) / (2 * k) := by
  dsimp only
  let Sin := jostOscillation V k f Real.sin
  let Cos := jostOscillation V k f Real.cos
  let S := outgoingTail Sin
  let C := outgoingTail Cos
  let s := ∫ y, Sin y
  let c := ∫ y, Cos y
  let a := 1 + (s + Complex.I * c) / 2
  let b := (s - Complex.I * c) / 2
  let v := jostVelocity V k f
  have hS : Integrable Sin := jost_oscillation_integrable hk hV hVc hVi hf hfb
    Real.continuous_sin (fun _ => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hC : Integrable Cos := jost_oscillation_integrable hk hV hVc hVi hf hfb
    Real.continuous_cos (fun _ => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hform (x : ℝ) : f x = outgoingPlaneWave k x + Real.cos (k * x) • S x -
      Real.sin (k * x) • C x := by
    rw [hsol x, radial_volterra_split hk hV hVc hf (integrable_potential_weight hk hVc hVi hV)
      (fun y => mul_le_mul_of_nonneg_left (hfb y) (div_nonneg (hV y) hk.le))]
    change outgoingPlaneWave k x + (Real.cos (k * x) • S x - Real.sin (k * x) • C x) = _
    abel
  have hvel (x : ℝ) : v x = outgoingPlaneVelocity k x -
      (k * Real.sin (k * x)) • S x - (k * Real.cos (k * x)) • C x := rfl
  have end_top := wave_error_tendsto_zero k (outgoing_tail_tendsto_zero hS)
    (outgoing_tail_tendsto_zero hC)
  have end_bot := wave_error_tendsto_zero k (outgoing_tail_tendsto_full hS)
    (outgoing_tail_tendsto_full hC)
  have v_top : Tendsto (fun x => v x - outgoingPlaneVelocity k x) atTop (𝓝 0) := by
    apply end_top.2.congr
    intro x
    simp only [hvel, sub_zero, neg_smul]
    abel
  have f_top : Tendsto (fun x => f x - outgoingPlaneWave k x) atTop (𝓝 0) := by
    apply end_top.1.congr
    intro x
    simp only [hform, sub_zero]
    abel
  have f_bot : Tendsto (fun x => f x -
      (a * outgoingPlaneWave k x + b * outgoingPlaneWave (-k) x)) atBot (𝓝 0) := by
    apply end_bot.1.congr
    intro x
    rw [(two_wave_expansion k x s c).1, hform]
    simp only [smul_sub]
    abel
  have v_bot : Tendsto (fun x => v x -
      (a * outgoingPlaneVelocity k x + b * outgoingPlaneVelocity (-k) x)) atBot (𝓝 0) := by
    apply end_bot.2.congr
    intro x
    rw [(two_wave_expansion k x s c).2, hvel]
    simp only [smul_sub, neg_smul]
    abel
  refine ⟨a, b, f_top, v_top, f_bot, v_bot, ?_, incident_coefficient_bound hk hV hVi hfb hS hC⟩
  let L := 2 * Real.pi / k
  have hL : 0 < L := by dsimp [L]; positivity
  have hplus : Tendsto (fun n : ℕ => L * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hL
  have hminus : Tendsto (fun n : ℕ => -L * n) atTop atBot :=
    by simpa only [Function.comp_apply, neg_mul] using tendsto_neg_atTop_atBot.comp hplus
  have hperiod (n : ℕ) : outgoingPlaneWave k (L * n) = 1 :=
    plane_full_period k hk.ne' n
  have hmperiod (n : ℕ) : outgoingPlaneWave (-k) (-L * n) = 1 := by
    simpa [L, div_neg] using plane_full_period (-k) (neg_ne_zero.mpr hk.ne') n
  have hswap (y : ℝ) : outgoingPlaneWave k (-y) = outgoingPlaneWave (-k) y := by
    simp [outgoingPlaneWave, mul_neg, neg_mul]
  have hplus' (n : ℕ) : outgoingPlaneWave (-k) (L * n) = 1 := by
    have hprod : outgoingPlaneWave k (L * n) * outgoingPlaneWave (-k) (L * n) = 1 := by
      rw [outgoingPlaneWave, outgoingPlaneWave, ← Complex.exp_add]
      simp [neg_mul, Complex.ofReal_neg]
    simpa only [hperiod n, one_mul] using hprod
  have hminus' (n : ℕ) : outgoingPlaneWave k (-L * n) = 1 := by
    rw [neg_mul, hswap]
    exact hplus' n
  have htop : Tendsto (fun n : ℕ => radialCurrent (f (L * n)) (v (L * n))) atTop (𝓝 k) := by
    simpa using current_limit_of_waves k 1 0 hplus (fun n => ⟨hperiod n, hplus' n⟩)
      (by simpa using f_top) (by simpa using v_top)
  have hbot := current_limit_of_waves k a b hminus (fun n => ⟨hminus' n, hmperiod n⟩) f_bot v_bot
  obtain ⟨hd, hv⟩ := outgoing_volterra_radial_equation hk hV hVc hVi hf hfb hsol
  have hconstant (x : ℝ) := radial_wronskian_constant hd hv x 0
  have htop' := htop.congr (fun n : ℕ => hconstant (L * n))
  have hbot' := hbot.congr (fun n : ℕ => hconstant (-L * n))
  have he := tendsto_nhds_unique hbot' htop'
  exact (mul_left_cancel₀ hk.ne') (by simpa only [mul_one] using he)

#print axioms outgoing_tail_derivative
#print axioms outgoing_tail_tendsto_zero
#print axioms outgoing_tail_tendsto_full
#print axioms volterra_weight_integral
#print axioms outgoing_volterra_solution
#print axioms volterra_series_term_bound
#print axioms outgoing_volterra_series
#print axioms outgoing_volterra_radial_equation
#print axioms radial_current_wronskian
#print axioms radial_wronskian_constant
#print axioms outgoing_volterra_scattering

end SixBirdsBH.SoftHair.Greybody
