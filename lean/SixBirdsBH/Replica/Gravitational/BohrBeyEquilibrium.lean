import SixBirdsBH.Replica.Gravitational.LogEnergyOverlap
import SixBirdsBH.Replica.Gravitational.BohrBeyPotential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! Variational energy for the actual selected q-density in BEY (7.1). -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
open Filter MeasureTheory Set BohrSpectralQuantiles LogEnergyOverlap
open scoped ENNReal

theorem density_cont {lam : ℝ} (hl : 0 < lam) : Continuous (bohrRawQDensity lam) :=
  ((bohr_raw_q_profile_smooth hl).continuous.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _

private theorem density_nonneg {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    0 ≤ bohrRawQDensity lam x := by
  by_cases hx : |x| < bohrRawRadius lam
  · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
  · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hx)]

/-- The probability measure whose density is the original q-density on
the actual spectral band. -/
def qLaw {lam : ℝ} (hl : 0 < lam) : ProbabilityMeasure ℝ := by
  let f := bohrRawQDensity lam
  have hm := raw_mass hl
  have hi := integrable_of_integral_eq_one hm
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (f x)), ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (density_nonneg hl)) hi.1
  rw [hm] at h
  exact (ENNReal.toReal_eq_toReal_iff' hi.lintegral_lt_top.ne ENNReal.one_ne_top).mp (by simpa using h.symm)

private theorem qLaw_band {lam : ℝ} (hl : 0 < lam) :
    ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)), _
  rw [ae_withDensity_iff ((density_cont hl).measurable.ennreal_ofReal)]
  exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx =>
    hn (by rw [(bohr_raw_q_density_support hl).2 hx.le,ENNReal.ofReal_zero]))

private theorem density_integral {μ : ProbabilityMeasure ℝ} {ρ : ℝ → ℝ}
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (g : ℝ → ℝ) :
    (∫ y, g y ∂(μ : Measure ℝ)) = ∫ y, g y * ρ y := by
  rw [hμ,integral_withDensity_eq_integral_toReal_smul (hρ.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρn _),smul_eq_mul,mul_comm (ρ _)]

private theorem qLaw_integral {lam : ℝ} (hl : 0 < lam) (g : ℝ → ℝ) :
    (∫ y, g y ∂(qLaw hl : Measure ℝ)) = ∫ y, g y * bohrRawQDensity lam y :=
  density_integral rfl (density_cont hl) (density_nonneg hl) g

private theorem qLaw_V_integrable {lam : ℝ} (hl : 0 < lam) {V : ℝ → ℝ} (hV : Continuous V) :
    Integrable V (qLaw hl : Measure ℝ) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    hV.continuousOn
  exact Integrable.of_bound hV.aestronglyMeasurable M ((qLaw_band hl).mono fun x hx => hM x hx)

/-- The finite-energy objective in (7.1) of arXiv:1306.5728v3. -/
def energy (V : ℝ → ℝ) (ν : ProbabilityMeasure ℝ) : ℝ :=
  (∫ x, V x ∂(ν : Measure ℝ)) - logInteraction ν ν

/-- The on-support Euler equality and the global variational inequality
suffice for strict minimization against every different finite-energy law. -/
theorem finite_energy_comparison_of_variation {V : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}
    (ell : ℝ)
    (heq : ∀ᵐ x ∂(μ : Measure ℝ), 2*(∫ y, Real.log |x-y| ∂(μ : Measure ℝ))-V x = ell)
    (hle : ∀ x, 2*(∫ y, Real.log |x-y| ∂(μ : Measure ℝ))-V x ≤ ell)
    (hVμ : Integrable V (μ : Measure ℝ)) (hVν : Integrable V (ν : Measure ℝ))
    (hμ : FiniteLogInteraction μ μ) (hν : FiniteLogInteraction ν ν)
    (hνμ : FiniteLogInteraction ν μ) (hne : ν ≠ μ) : energy V μ < energy V ν := by
  let U (x : ℝ) := ∫ y, Real.log |x-y| ∂(μ : Measure ℝ)
  have iμ : Integrable U (μ : Measure ℝ) := hμ.2.integral_prod_left
  have iν : Integrable U (ν : Measure ℝ) := hνμ.2.integral_prod_left
  have h₁ : ∫ x, (2*U x-V x) ∂(μ : Measure ℝ) = ell := integral_eq_const heq
  have h₂ : (∫ x, (2*U x-V x) ∂(ν : Measure ℝ)) ≤ ell := by
    simpa using integral_mono ((iν.const_mul 2).sub hVν) (integrable_const ell) hle
  have hI {σ : ProbabilityMeasure ℝ} (h : FiniteLogInteraction σ μ) :
      (∫ x, U x ∂(σ : Measure ℝ)) = logInteraction σ μ := by
    dsimp [U,logInteraction]
    exact (integral_prod (fun p : ℝ × ℝ => Real.log |p.1-p.2|) h.2).symm
  rw [integral_sub (iμ.const_mul 2) hVμ,integral_const_mul,hI hμ] at h₁
  rw [integral_sub (iν.const_mul 2) hVν,integral_const_mul,hI hνμ] at h₂
  have H := logarithmic_energy_pos hν hμ hνμ hne
  unfold energy
  linarith

/-- The actual density has strictly smaller energy than every different
competitor for which the displayed integrals are finite. The next step
is to derive the mixed and self integrability hypotheses for the
admissible class of the published theorem. -/
theorem finite_energy_comparison {lam : ℝ} (hl : 0 < lam) {V : ℝ → ℝ}
    (hV : Continuous V) (ell : ℝ) (ν : ProbabilityMeasure ℝ)
    (hEq : ∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      2 * BohrExteriorEquilibrium.logPotential lam x - V x = ell)
    (hGap : ∀ x, bohrRawRadius lam < |x| →
      2 * BohrExteriorEquilibrium.logPotential lam x - V x < ell)
    (hVν : Integrable V (ν : Measure ℝ))
    (hμ : FiniteLogInteraction (qLaw hl) (qLaw hl))
    (hν : FiniteLogInteraction ν ν) (hνμ : FiniteLogInteraction ν (qLaw hl))
    (hne : ν ≠ qLaw hl) :
    energy V (qLaw hl) < energy V ν := by
  have hU (x : ℝ) : (∫ y, Real.log |x-y| ∂(qLaw hl : Measure ℝ)) =
      BohrExteriorEquilibrium.logPotential lam x := qLaw_integral hl _
  refine finite_energy_comparison_of_variation ell ((qLaw_band hl).mono fun x hx => ?_)
    (fun x => ?_) (qLaw_V_integrable hl hV) hVν hμ hν hνμ hne
  · rw [hU]
    exact hEq x hx
  · rw [hU]
    rcases le_or_gt |x| (bohrRawRadius lam) with hx|hx
    · exact (hEq x (abs_le.mp hx)).le
    · exact (hGap x hx).le

private def nearLog : ℝ → ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun t => |Real.log t|)

private theorem nearLog_measurable : Measurable nearLog :=
  Real.measurable_log.abs.indicator measurableSet_Icc

private theorem nearLog_nonneg (t : ℝ) : 0 ≤ nearLog t := by
  by_cases ht : t ∈ Icc (-1:ℝ) 1 <;> simp [nearLog,ht,abs_nonneg]

private theorem nearLog_integrable : Integrable nearLog := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (intervalIntegral.intervalIntegrable_log'.abs)

private theorem log_slice_bound (x y a : ℝ) (hy : |y| ≤ a) :
    abs (Real.log (abs (x-y))) ≤ nearLog (x-y) + |x| + a := by
  rw [Real.log_abs]
  by_cases h : |x-y| ≤ 1
  · have hp : x-y ∈ Icc (-1:ℝ) 1 := abs_le.mp h
    rw [nearLog,indicator_of_mem hp]
    linarith [abs_nonneg x,(abs_nonneg y).trans hy]
  · have h' : 1 ≤ |x-y| := le_of_lt (lt_of_not_ge h)
    rw [← Real.log_abs (x-y),abs_of_nonneg (Real.log_nonneg h')]
    have he := (Real.log_le_self (abs_nonneg (x-y))).trans (abs_sub _ _)
    linarith [nearLog_nonneg (x-y)]

/-- A compactly supported continuous probability density has finite
logarithmic interaction with any law of finite first moment. -/
theorem finite_cross_of_density {μ : ProbabilityMeasure ℝ} {ρ : ℝ → ℝ} {a : ℝ}
    (hμ : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρout : ∀ x, a < |x| → ρ x = 0)
    (ν : ProbabilityMeasure ℝ) (hν : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ)) :
    FiniteLogInteraction ν μ := by
  haveI : NoAtoms (μ : Measure ℝ) := by
    constructor
    intro x
    rw [hμ,withDensity_apply _ (measurableSet_singleton _),Measure.restrict_singleton,measure_singleton,
      zero_smul,lintegral_zero_measure]
  have hBand : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-a) a := by
    rw [hμ,ae_withDensity_iff hρ.measurable.ennreal_ofReal]
    exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx => hn (by rw [hρout x hx,ENNReal.ofReal_zero]))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:= -a) (b:=a)).exists_bound_of_continuousOn
    hρ.continuousOn
  have hB (y : ℝ) : ρ y ≤ |M| := by
    rcases le_or_gt |y| a with hy|hy
    · have H := hM y (abs_le.mp hy)
      rw [Real.norm_eq_abs,abs_of_nonneg (hρn _)] at H
      exact H.trans (le_abs_self _)
    · rw [hρout y hy]
      exact abs_nonneg _
  have near_int (x : ℝ) : Integrable (fun y => nearLog (x-y)) (μ : Measure ℝ) ∧
      (∫ y, nearLog (x-y) ∂(μ : Measure ℝ)) ≤ |M| * ∫ z, nearLog z := by
    have mp : MeasurePreserving (fun y : ℝ => x-y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have hshift := mp.integrable_comp_of_integrable nearLog_integrable
    have hs (y : ℝ) : 0 ≤ nearLog (x-y) * ρ y :=
      mul_nonneg (nearLog_nonneg _) (hρn _)
    have hdom (y : ℝ) : nearLog (x-y)*ρ y ≤ |M| * nearLog (x-y) := by
      rw [mul_comm (abs M)]
      exact mul_le_mul_of_nonneg_left (hB y) (nearLog_nonneg _)
    have hm : Measurable (fun y : ℝ => nearLog (x-y)) :=
      nearLog_measurable.comp (measurable_const.sub measurable_id)
    have ht : Integrable (fun y => nearLog (x-y)*ρ y) := by
      apply (hshift.const_mul |M|).mono'
        ((hm.mul hρ.measurable).aestronglyMeasurable)
      filter_upwards with y
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hs y)] using hdom y
    constructor
    · rw [hμ]
      apply (integrable_withDensity_iff_integrable_smul' (hρ.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
      simpa only [ENNReal.toReal_ofReal (hρn _),smul_eq_mul,mul_comm (ρ _)] using ht
    · rw [density_integral hμ hρ hρn]
      calc _ ≤ ∫ y, |M| * nearLog (x-y) := integral_mono ht (hshift.const_mul |M|) hdom
           _ = _ := by
             rw [integral_const_mul]
             congr 1
             calc _ = ∫ y, nearLog y ∂Measure.map (fun y : ℝ => x-y) volume :=
                        (integral_map mp.measurable.aemeasurable nearLog_measurable.aestronglyMeasurable).symm
                  _ = _ := by rw [mp.map_eq]
  have hmeas : Measurable (fun p : ℝ × ℝ => Real.log |p.1-p.2|) :=
    Real.measurable_log.comp (by fun_prop)
  refine ⟨?_,?_⟩
  · change ∀ᵐ p ∂(ν : Measure ℝ).prod (μ : Measure ℝ), p.1 ≠ p.2
    exact (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
      (.of_forall fun x => ((μ : Measure ℝ).ae_ne x).mono fun _ h => h.symm)
  · change Integrable (fun p : ℝ × ℝ => Real.log |p.1-p.2|) ((ν : Measure ℝ).prod (μ : Measure ℝ))
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    have hslice (x : ℝ) : Integrable (fun y => Real.log |x-y|) (μ : Measure ℝ) := by
      apply (((near_int x).1.add (integrable_const |x|)).add (integrable_const a)).mono'
      · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · filter_upwards [hBand] with y hy
        exact log_slice_bound x y a (abs_le.mpr hy)
    refine ⟨.of_forall hslice,?_⟩
    let B := |M| * ∫ y, nearLog y
    have H (x : ℝ) : (∫ y, ‖Real.log |x-y|‖ ∂(μ : Measure ℝ)) ≤ B+|x|+a := by
      have hh := integral_mono_ae (hslice x).norm
        (((near_int x).1.add (integrable_const |x|)).add (integrable_const a))
        (hBand.mono fun y hy => log_slice_bound x y a (abs_le.mpr hy))
      let f₀ (y : ℝ) := nearLog (x-y)
      let f₁ (_ : ℝ) := |x|
      let f₂ (_ : ℝ) := a
      have ha₀ : Integrable f₀ (μ : Measure ℝ) := (near_int x).1
      have ha₁ : Integrable f₁ (μ : Measure ℝ) := integrable_const _
      have ha₂ : Integrable f₂ (μ : Measure ℝ) := integrable_const _
      change _ ≤ ∫ y, (f₀+f₁+f₂) y ∂(μ : Measure ℝ) at hh
      rw [integral_add' (ha₀.add ha₁) ha₂,integral_add' ha₀ ha₁] at hh
      dsimp [f₀,f₁,f₂] at hh
      simp only [integral_const,probReal_univ,one_smul] at hh
      exact hh.trans (add_le_add (add_le_add (near_int x).2 (le_refl _)) (le_refl _))
    apply (((integrable_const B).add hν).add (integrable_const a)).mono'
      hmeas.aestronglyMeasurable.norm.integral_prod_right'
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact H x


/-- The compact density estimate on the actual q-law. -/
theorem finite_cross {lam : ℝ} (hl : 0 < lam) (ν : ProbabilityMeasure ℝ)
    (hν : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ)) :
    FiniteLogInteraction ν (qLaw hl) :=
  finite_cross_of_density rfl (density_cont hl) (density_nonneg hl)
    (fun _ hx => (bohr_raw_q_density_support hl).2 hx.le) ν hν

private theorem qLaw_firstMoment {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun x : ℝ => |x|) (qLaw hl : Measure ℝ) := by
  apply Integrable.of_bound continuous_abs.aestronglyMeasurable (bohrRawRadius lam)
  filter_upwards [qLaw_band hl] with x hx
  simpa only [Real.norm_eq_abs,abs_abs] using abs_le.mpr hx

private theorem firstMoment_of_potential {ν : ProbabilityMeasure ℝ} {V : ℝ → ℝ}
    (hVν : Integrable V (ν : Measure ℝ)) {M : ℝ} (hM : ∀ x, 3*x^2-M ≤ V x) :
    Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) := by
  apply (hVν.abs.add (integrable_const (|M|+1))).mono' continuous_abs.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_abs]
  change |x| ≤ |V x|+ (|M|+1)
  have h := sq_abs x
  nlinarith [hM x,le_abs_self (V x),le_abs_self M,sq_nonneg (|x|-1/2),sq_nonneg x]

/-- Every law of finite energy in the ordinary split objective (7.1) is
admissible for the comparison. The q-law is the unique minimizer on this
domain, for one continuation coefficient valid for all competitors. -/
theorem selected_finite_minimizer {lam : ℝ} (hl : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      let V := BohrThermalEmissionContinuumReturn.bohrC4GlobalPotential (canonicalHeatQ lam) c
      let μ := qLaw hl
      (∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (bohrRawRadius lam/2)) ∧
      (∀ x, bohrRawRadius lam < |x| →
        2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (bohrRawRadius lam/2)) ∧
      Integrable V (μ : Measure ℝ) ∧ FiniteLogInteraction μ μ ∧
      ∀ ν : ProbabilityMeasure ℝ, Integrable V (ν : Measure ℝ) →
        FiniteLogInteraction ν ν → ν ≠ μ → energy V μ < energy V ν := by
  obtain ⟨c,hc,hC4,_,_,he,hgap⟩ := BohrBeyPotential.selected_bey_potential hl
  obtain ⟨M,hM⟩ := selected_quadratic_lower hl hc
  let V := BohrThermalEmissionContinuumReturn.bohrC4GlobalPotential (canonicalHeatQ lam) c
  have hfirst := qLaw_firstMoment hl
  have hμ := finite_cross hl (qLaw hl) hfirst
  refine ⟨c,hc,he,hgap,qLaw_V_integrable hl hC4.continuous,hμ,?_⟩
  intro ν hVν hν hne
  have hνμ := finite_cross hl ν (firstMoment_of_potential hVν hM)
  exact finite_energy_comparison hl hC4.continuous _ ν he hgap hVν hμ hν hνμ hne

private def pairEnergy (V : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) :=
  V p.1/2 + V p.2/2 - Real.log |p.1-p.2| + (M+1)

private theorem pairEnergy_bound {V : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 2*x^2-M ≤ V x)
    (p : ℝ × ℝ) : (V p.1 + M + (V p.2 + M))/4 ≤ pairEnergy V M p := by
  have H := (Real.log_le_self (abs_nonneg (p.1-p.2))).trans (abs_sub p.1 p.2)
  have h₁ := sq_abs p.1
  have h₂ := sq_abs p.2
  unfold pairEnergy
  nlinarith [hM p.1,hM p.2,sq_nonneg (|p.1|-1),sq_nonneg (|p.2|-1)]

private theorem pairEnergy_nonneg_quadratic {V : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 2*x^2-M ≤ V x)
    (p : ℝ × ℝ) : 0 ≤ pairEnergy V M p := by
  linarith [pairEnergy_bound hM p,hM p.1,hM p.2,sq_nonneg p.1,sq_nonneg p.2]

theorem pairEnergy_nonneg {V : ℝ → ℝ} {M : ℝ} (hM : ∀ x, 3*x^2-M ≤ V x)
    (p : ℝ × ℝ) : 0 ≤ pairEnergy V M p :=
  pairEnergy_nonneg_quadratic (fun x => le_trans (by nlinarith [sq_nonneg x]) (hM x)) p

private def extendedKernel (V : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 = p.2 then ⊤ else ENNReal.ofReal (pairEnergy V M p)

private theorem extendedKernel_measurable {V : ℝ → ℝ} (hV : Continuous V) (M : ℝ) :
    Measurable (extendedKernel V M) := by
  unfold extendedKernel
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
  apply Measurable.ennreal_ofReal
  have hlog : Measurable (fun p : ℝ × ℝ => Real.log |p.1-p.2|) := Real.measurable_log.comp (by fun_prop)
  exact ((((hV.measurable.comp measurable_fst).div_const 2).add
    ((hV.measurable.comp measurable_snd).div_const 2)).sub hlog).add_const _

/-- The nonnegative shifted form of the objective (7.1) on every
probability law. The diagonal has its infinite logarithmic energy. -/
def extendedEnergy (V : ℝ → ℝ) (M : ℝ) (ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ p, extendedKernel V M p ∂(ν : Measure ℝ).prod (ν : Measure ℝ)

/-- The shifted objective agrees with the split objective at finite
energy, on exactly the class where the latter has finite terms. -/
theorem finite_extended_energy_quadratic {V : ℝ → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ x, 2*x^2-M ≤ V x) (ν : ProbabilityMeasure ℝ) :
    (extendedEnergy V M ν ≠ ⊤ ↔ Integrable V (ν : Measure ℝ) ∧ FiniteLogInteraction ν ν) ∧
    (Integrable V (ν : Measure ℝ) → FiniteLogInteraction ν ν →
      extendedEnergy V M ν = ENNReal.ofReal (energy V ν + (M+1)) ∧ 0 ≤ energy V ν + (M+1)) := by
  let m := (ν : Measure ℝ).prod (ν : Measure ℝ)
  let W := pairEnergy V M
  let E := extendedKernel V M
  have hW : Measurable W := by
    have hlog : Measurable (fun p : ℝ × ℝ => Real.log |p.1-p.2|) := Real.measurable_log.comp (by fun_prop)
    exact ((((hV.measurable.comp measurable_fst).div_const 2).add
      ((hV.measurable.comp measurable_snd).div_const 2)).sub hlog).add_const _
  have Eeq (hdiag : ∀ᵐ p ∂m, p.1 ≠ p.2) : E =ᵐ[m] (fun p => ENNReal.ofReal (W p)) :=
    hdiag.mono fun p hp => by dsimp [E,extendedKernel,W]; rw [if_neg hp]
  have hmatch (hdiag : ∀ᵐ p ∂m, p.1 ≠ p.2) (hVν : Integrable V (ν : Measure ℝ))
      (hlog : Integrable (fun p : ℝ × ℝ => Real.log |p.1-p.2|) m) :
      extendedEnergy V M ν = ENNReal.ofReal (energy V ν + (M+1)) ∧
      0 ≤ energy V ν + (M+1) := by
    have hfst := measurePreserving_fst (μ:=(ν : Measure ℝ)) (ν:=(ν : Measure ℝ))
    have hsnd := measurePreserving_snd (μ:=(ν : Measure ℝ)) (ν:=(ν : Measure ℝ))
    have hi₀ := (hfst.integrable_comp_of_integrable hVν).div_const 2
    have hi₁ := (hsnd.integrable_comp_of_integrable hVν).div_const 2
    have hiW : Integrable W m := ((hi₀.add hi₁).sub hlog).add (integrable_const _)
    have h0 : (∫ p : ℝ × ℝ, V p.1/2 ∂m) = ∫ x, V x/2 ∂(ν : Measure ℝ) := by
      have hh := integral_map (μ:=m) hfst.measurable.aemeasurable (hV.measurable.div_const (2:ℝ)).aestronglyMeasurable
      rw [hfst.map_eq] at hh
      exact hh.symm
    have h1 : (∫ p : ℝ × ℝ, V p.2/2 ∂m) = ∫ x, V x/2 ∂(ν : Measure ℝ) := by
      have hh := integral_map (μ:=m) hsnd.measurable.aemeasurable (hV.measurable.div_const (2:ℝ)).aestronglyMeasurable
      rw [hsnd.map_eq] at hh
      exact hh.symm
    have hWval : (∫ p, W p ∂m) = energy V ν+(M+1) := by
      let f₀ (p : ℝ × ℝ) := V p.1/2
      let f₁ (p : ℝ × ℝ) := V p.2/2
      let L (p : ℝ × ℝ) := Real.log |p.1-p.2|
      have H₀ : Integrable f₀ m := hi₀
      have H₁ : Integrable f₁ m := hi₁
      have HL : Integrable L m := hlog
      change ∫ p, (((f₀+f₁)-L) p)+(M+1) ∂m = _
      rw [integral_add ((H₀.add H₁).sub HL) (integrable_const _),
        integral_sub' (H₀.add H₁) HL,integral_add' H₀ H₁]
      change ((∫ p : ℝ × ℝ, V p.1/2 ∂m)+(∫ p : ℝ × ℝ, V p.2/2 ∂m) -
        (∫ p, L p ∂m)) + (∫ _p : ℝ × ℝ, M+1 ∂m) = _
      rw [h0,h1,integral_const,probReal_univ,one_smul,integral_div]
      unfold energy logInteraction
      change _ / (2:ℝ) + _ / 2 - (∫ p, L p ∂m) + _ =
        (∫ x, V x ∂(ν : Measure ℝ)) - (∫ p, L p ∂m) + (M+1)
      ring
    have hn : 0 ≤ (∫ p, W p ∂m) := integral_nonneg (pairEnergy_nonneg_quadratic hM)
    have hWle : (∫⁻ p, ENNReal.ofReal (W p) ∂m) ≠ ⊤ := hiW.lintegral_lt_top.ne
    refine ⟨?_,hWval ▸ hn⟩
    change (∫⁻ p, E p ∂m) = _
    rw [lintegral_congr_ae (Eeq hdiag),← hWval,
      integral_eq_lintegral_of_nonneg_ae (f:=W) (.of_forall fun p => pairEnergy_nonneg_quadratic hM p) hW.aestronglyMeasurable,
      ENNReal.ofReal_toReal hWle]
  refine ⟨⟨?_,?_⟩,fun h h' => hmatch h'.1 h h'.2⟩
  · intro hn
    have ha := ae_lt_top (extendedKernel_measurable hV M) hn
    have hdiag : ∀ᵐ p ∂m, p.1 ≠ p.2 := ha.mono fun p hp h => by
      dsimp [extendedKernel] at hp
      rw [if_pos h] at hp
      exact (lt_irrefl _ hp)
    have hiW : Integrable W m := by
      apply (integrable_toReal_of_lintegral_ne_top (extendedKernel_measurable hV M).aemeasurable hn).congr
      filter_upwards [Eeq hdiag] with p hp
      change (E p).toReal = W p
      rw [hp,ENNReal.toReal_ofReal (pairEnergy_nonneg_quadratic hM p)]
    have hi (j : (ℝ × ℝ) → ℝ) (hj : Measurable j)
        (hh : ∀ p : ℝ × ℝ, j p = p.1 ∨ j p = p.2) :
        Integrable (fun p => V (j p)+M) m := by
      apply (hiW.const_mul 4).mono' ((hV.measurable.comp hj).add_const M).aestronglyMeasurable
      apply Eventually.of_forall
      intro p
      have hf (x : ℝ) : 0 ≤ V x+M := by linarith [hM x,sq_nonneg x]
      change |V (j p)+M| ≤ 4*W p
      rw [abs_of_nonneg (hf _)]
      obtain h|h := hh p <;> rw [h] <;> linarith [pairEnergy_bound hM p,hf p.1,hf p.2]
    have hproj := hi Prod.fst measurable_fst (fun _ => Or.inl rfl)
    have hVν : Integrable V (ν : Measure ℝ) := by
      have h := (integrable_prod_iff' ((hV.measurable.comp measurable_fst).add_const M).aestronglyMeasurable).mp hproj
      obtain ⟨_,hvar⟩ := h.1.exists
      have hv : Integrable (fun x => V x + M) (ν : Measure ℝ) := hvar
      exact (hv.sub (integrable_const M)).congr (.of_forall fun x => add_sub_cancel_right (V x) M)
    have hi₀ := ((measurePreserving_fst (μ:=(ν : Measure ℝ)) (ν:=(ν : Measure ℝ))).integrable_comp_of_integrable hVν).div_const 2
    have hi₁ := ((measurePreserving_snd (μ:=(ν : Measure ℝ)) (ν:=(ν : Measure ℝ))).integrable_comp_of_integrable hVν).div_const 2
    refine ⟨hVν,hdiag,?_⟩
    exact (((hi₀.add hi₁).add (integrable_const (M+1))).sub hiW).congr
      (.of_forall fun p => by dsimp [W,pairEnergy]; ring)
  · rintro ⟨hVν,hν⟩
    rw [(hmatch hν.1 hVν hν.2).1]
    exact ENNReal.ofReal_ne_top


theorem finite_extended_energy {V : ℝ → ℝ} (hV : Continuous V)
    {M : ℝ} (hM : ∀ x, 3*x^2-M ≤ V x) (ν : ProbabilityMeasure ℝ) :
    (extendedEnergy V M ν ≠ ⊤ ↔ Integrable V (ν : Measure ℝ) ∧ FiniteLogInteraction ν ν) ∧
    (Integrable V (ν : Measure ℝ) → FiniteLogInteraction ν ν →
      extendedEnergy V M ν = ENNReal.ofReal (energy V ν + (M+1)) ∧ 0 ≤ energy V ν + (M+1)) :=
  finite_extended_energy_quadratic hV (fun x => le_trans (by nlinarith [sq_nonneg x]) (hM x)) ν

/-- BEY (7.1) on the whole real line. One continuation gives the unique
equilibrium probability law among all probability measures, with the
actual q-density and finite value. -/
theorem selected_unique_equilibrium {lam : ℝ} (hl : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      let V := BohrThermalEmissionContinuumReturn.bohrC4GlobalPotential (canonicalHeatQ lam) c
      (∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (bohrRawRadius lam/2)) ∧
      (∀ x, bohrRawRadius lam < |x| →
        2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (bohrRawRadius lam/2)) ∧
      ∃ M : ℝ, (∀ x, 3*x^2-M ≤ V x) ∧
        extendedEnergy V M (qLaw hl) ≠ ⊤ ∧
        ∀ ν : ProbabilityMeasure ℝ, ν ≠ qLaw hl →
          extendedEnergy V M (qLaw hl) < extendedEnergy V M ν := by
  obtain ⟨c,hc,hEq,hGap,hμV,hμL,hmin⟩ := selected_finite_minimizer hl
  obtain ⟨M,hM⟩ := selected_quadratic_lower hl hc
  let V := BohrThermalEmissionContinuumReturn.bohrC4GlobalPotential (canonicalHeatQ lam) c
  have hC4 := (BohrThermalEmissionContinuumReturn.bohr_c4_global_potential_properties hl hc).1
  have hμ := finite_extended_energy hC4.continuous hM (qLaw hl)
  have hμfin := hμ.1.mpr ⟨hμV,hμL⟩
  refine ⟨c,hc,hEq,hGap,M,hM,hμfin,?_⟩
  intro ν hne
  by_cases hv : extendedEnergy V M ν = ⊤
  · rw [hv]
    exact hμfin.lt_top
  · have hν := finite_extended_energy hC4.continuous hM ν
    obtain ⟨hνV,hνL⟩ := hν.1.mp hv
    have H := hmin ν hνV hνL hne
    obtain ⟨he,hge⟩ := hμ.2 hμV hμL
    rw [he,(hν.2 hνV hνL).1]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hge).mpr
    linarith


/-- The selected classical locations are quantiles of the canonical
probability law in BEY (2.6), including the terminal rank. -/
theorem qLaw_classical_rank {lam : ℝ} (hl : 0 < lam) {D : ℕ} (i : Fin D) :
    (qLaw hl : Measure ℝ).real (Iic (classicalLocation hl i)) = (i.val+1:ℝ)/D := by
  let a := bohrRawRadius lam
  let x := classicalLocation hl i
  have hx : -a ≤ x := (abs_le.mp (raw_locations hl i).1).1
  have h := qLaw_integral hl ((Iic x).indicator (fun _ => (1:ℝ)))
  have hh : (∫ y, (Iic x).indicator (fun _ => (1:ℝ)) y ∂(qLaw hl : Measure ℝ)) =
      (qLaw hl : Measure ℝ).real (Iic x) := integral_indicator_one measurableSet_Iic
  rw [hh] at h
  have hf : (fun y => (Iic x).indicator (fun _ => (1:ℝ)) y * bohrRawQDensity lam y) =
      (Iic x).indicator (bohrRawQDensity lam) := by
    funext y
    by_cases hy : y ∈ Iic x <;> simp [hy]
  rw [hf,integral_indicator measurableSet_Iic] at h
  change _ = (i.val+1:ℝ)/D
  rw [h,← (raw_locations hl i).2.1]
  unfold cumulative
  change (∫ y in Iic x, bohrRawQDensity lam y) = ∫ y in -a..x, bohrRawQDensity lam y
  rw [intervalIntegral.integral_of_le hx]
  have hset : Iic x = Ioc (-a) x ∪ Iic (-a) := by
    ext y
    simp only [mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro hy
      rcases le_or_gt y (-a) with hℓ|hℓ
      · exact Or.inr hℓ
      · exact Or.inl ⟨hℓ,hy⟩
    · rintro (⟨_,hy⟩|hy)
      · exact hy
      · exact hy.trans hx
  rw [hset,setIntegral_union (by
    refine Set.disjoint_left.mpr ?_
    intro y hy hy'
    exact (not_le_of_gt hy.1) hy') measurableSet_Iic
      (integrable_of_integral_eq_one (raw_mass hl)).integrableOn
      (integrable_of_integral_eq_one (raw_mass hl)).integrableOn]
  have hnull : (∫ y in Iic (-a), bohrRawQDensity lam y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hy' : y ≤ -a := hy
    exact (bohr_raw_q_density_support hl).2 (by change a ≤ |y|; linarith [neg_abs_le y])
  rw [hnull,add_zero]

#print axioms qLaw_classical_rank
/-- The probability transport to the reflected spectral coordinate. -/
def reflectProb (a s : ℝ) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν.map ((measurable_const.mul (measurable_const.sub measurable_id)).aemeasurable :
    AEMeasurable (fun x : ℝ => s*(a-x)) (ν : Measure ℝ))

/-- The inverse on all probability laws, including unbounded competitors. -/
def unreflectProb (a s : ℝ) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν.map ((measurable_const.sub (measurable_id.div_const s)).aemeasurable :
    AEMeasurable (fun y : ℝ => a-y/s) (ν : Measure ℝ))

theorem reflect_unreflect_prob (a : ℝ) {s : ℝ} (hs : s ≠ 0) (ν : ProbabilityMeasure ℝ) :
    reflectProb a s (unreflectProb a s ν) = ν := by
  apply Subtype.ext
  change Measure.map (fun x : ℝ => s*(a-x)) (Measure.map (fun y : ℝ => a-y/s) (ν : Measure ℝ)) = _
  rw [Measure.map_map (show Measurable (fun x : ℝ => s*(a-x)) by fun_prop)
    (show Measurable (fun y : ℝ => a-y/s) by fun_prop)]
  have he : (fun x : ℝ => s*(a-x)) ∘ (fun y : ℝ => a-y/s) = id := by
    funext y
    change s*(a-(a-y/s)) = y
    rw [sub_sub_cancel,mul_div_cancel₀ _ hs]
  rw [he,Measure.map_id]
  rfl

theorem extendedEnergy_reflect (a : ℝ) {s : ℝ} (hs : 0 < s) {V : ℝ → ℝ}
    (hV : Continuous V) (M : ℝ) (μ : ProbabilityMeasure ℝ) :
    extendedEnergy (fun y => V (a-y/s)) (M+Real.log s) (reflectProb a s μ) =
      extendedEnergy V M μ := by
  let f (x : ℝ) := s*(a-x)
  let Vhat (y : ℝ) := V (a-y/s)
  have hf : Measurable f := by unfold f; fun_prop
  have hh : Continuous Vhat := hV.comp (continuous_const.sub (continuous_id.div_const s))
  have hK := extendedKernel_measurable hh (M+Real.log s)
  change (∫⁻ p, extendedKernel Vhat (M+Real.log s) p ∂(Measure.map f (μ : Measure ℝ)).prod
      (Measure.map f (μ : Measure ℝ))) = _
  rw [Measure.map_prod_map _ _ hf hf,lintegral_map hK (hf.prodMap hf)]
  unfold extendedEnergy
  apply lintegral_congr
  intro p
  have hsame : f p.1 = f p.2 ↔ p.1 = p.2 := by
    unfold f
    rw [mul_right_inj' hs.ne',sub_right_inj]
  unfold extendedKernel
  change (if f p.1 = f p.2 then ∞ else ENNReal.ofReal (pairEnergy Vhat (M+Real.log s) (f p.1,f p.2))) = _
  by_cases hp : p.1 = p.2
  · rw [if_pos hp,if_pos (hsame.mpr hp)]
  · rw [if_neg hp,if_neg (fun h => hp (hsame.mp h))]
    congr 1
    have hu (x : ℝ) : a - f x/s = x := by simp [f,hs.ne']
    have hdist : |f p.1-f p.2| = s*|p.1-p.2| := by
      unfold f
      rw [show s*(a-p.1)-s*(a-p.2) = -(s*(p.1-p.2)) by ring,abs_neg,abs_mul,abs_of_pos hs]
    change Vhat (f p.1)/2+Vhat (f p.2)/2 - Real.log |f p.1-f p.2| + ((M+Real.log s)+1) =
      V p.1/2+V p.2/2 - Real.log |p.1-p.2| + (M+1)
    rw [hdist,Real.log_mul hs.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hp))]
    unfold Vhat
    rw [hu,hu]
    ring

/-- Transport a continuous real density on the line by `y = s*(a-x)`. -/
theorem reflect_density (a : ℝ) {s : ℝ} (hs : 0 < s) {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    Measure.map (fun x : ℝ => s*(a-x)) (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
      volume.withDensity (fun y => ENNReal.ofReal (ρ (a-y/s)/s)) := by
  let f (x : ℝ) := s*(a-x)
  let v (y : ℝ) := a-y/s
  have hf : Measurable f := by unfold f; fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  have hinv (x : ℝ) : v (f x) = x := by simp [v,f,hs.ne']
  have hD : Measurable (fun y => ENNReal.ofReal (ρ (v y))) := (hρ.comp hv).ennreal_ofReal
  have hvol : Measure.map f volume = ENNReal.ofReal s⁻¹ • volume := by
    calc _ = Measure.map (fun z => z+s*a) (Measure.map ((-s)*·) volume) := by
           have h₁ : Measurable (fun z : ℝ => z+s*a) := by fun_prop
           have h₂ : Measurable (fun z : ℝ => (-s)*z) := by fun_prop
           rw [Measure.map_map h₁ h₂]
           congr 1
           funext x
           change s*(a-x) = -s*x+s*a
           ring
         _ = _ := by
           rw [Real.map_volume_mul_left (neg_ne_zero.2 hs.ne'),Measure.map_smul,
             map_add_right_eq_self,inv_neg,abs_neg,abs_of_pos (inv_pos.2 hs)]
  ext E hE
  change (Measure.map f (volume.withDensity fun x => ENNReal.ofReal (ρ x))) E =
    (volume.withDensity fun y => ENNReal.ofReal (ρ (v y)/s)) E
  rw [Measure.map_apply hf hE,withDensity_apply _ (hf hE),withDensity_apply _ hE]
  calc _ = ∫⁻ y in E, ENNReal.ofReal (ρ (v y)) ∂Measure.map f volume := by
           rw [setLIntegral_map hE hD hf]
           simp only [hinv]
       _ = _ := by
           rw [hvol,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ hD]
           apply lintegral_congr
           intro y
           rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le),div_eq_inv_mul]


#print axioms reflect_density
#print axioms extendedEnergy_reflect
#print axioms reflect_unreflect_prob
#print axioms finite_energy_comparison_of_variation
#print axioms finite_cross_of_density
#print axioms selected_unique_equilibrium
#print axioms finite_extended_energy_quadratic
#print axioms finite_extended_energy
#print axioms selected_finite_minimizer
#print axioms finite_cross
#print axioms qLaw
#print axioms finite_energy_comparison
end SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
