import SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-! Change of variables on the formed eight-packet source. The program and
its spectral cuts stay fixed in physical coordinates as the intensities vary. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.EulerPhysicalDensity
open MeasureTheory ProbabilityTheory Set Real CanonicalFormationBall EulerGaussianReceiver
open JtDysonAndEnsembleReturn
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology
set_option maxRecDepth 1500
open scoped ContDiff

abbrev Ix := (Rows × Cols) × Fin 2
abbrev X := Ix → ℝ

def coordVec := toComplexVec (Rows × Cols)

def scale (r : Rows → ℝ) (x : X) : X := fun k => sqrt (r k.1.1) * x k

def variance (r : Rows → ℝ) (k : Ix) : ℝ≥0 := ⟨(sqrt (r k.1.1))^2 / 2, by positivity⟩

private theorem standard_real : realStdGauss = gaussianReal 0 (1/2) := by
  rw [realStdGauss, gaussianReal_of_var_ne_zero _ (by norm_num)]
  congr 1
  funext x
  rw [gaussianPDF, gaussianPDFReal]
  congr 1
  push_cast
  norm_num [show (2 * π * (1/2 : ℝ)) = π by ring, show (2 * (1/2 : ℝ)) = 1 by ring]
  ring

theorem scaled_real (r : Rows → ℝ) (k : Ix) :
    realStdGauss.map (fun x => sqrt (r k.1.1) * x) = gaussianReal 0 (variance r k) := by
  rw [standard_real, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  norm_num [variance,div_eq_mul_inv]

def law (r : Rows → ℝ) : Measure X := Measure.pi (fun k : Ix => gaussianReal 0 (variance r k))

theorem map_scale (r : Rows → ℝ) : (piRealGauss (Rows × Cols)).map (scale r) = law r := by
  letI (k : Ix) : IsProbabilityMeasure (realStdGauss.map (fun x => sqrt (r k.1.1) * x)) := by
    rw [scaled_real]; infer_instance
  unfold piRealGauss scale law
  rw [Measure.pi_map_pi (μ:=fun _ : Ix => realStdGauss)
    (f:=fun (k : Ix) (x : ℝ) => sqrt (r k.1.1) * x)
    (fun k => (measurable_const.mul measurable_id).aemeasurable)]
  simp_rw [scaled_real]

private theorem weighted_scale (r : Rows → ℝ) (x : X) :
    weighted (fun _ => 1) (coordVec (scale r x)) = weighted r (coordVec x) := by
  ext i j
  simp only [weighted, Real.sqrt_one, Complex.ofReal_one, one_mul]
  apply Complex.ext <;> simp [coordVec,toComplexVec,realPairToComplexVec,scale,Complex.mul_re,Complex.mul_im]

def event (g T : ℝ) : Set X := coordVec ⁻¹' formation (fun _ : Rows => 1) (J:=Rows) (K:=Fin 2) g T

private theorem event_pullback (r : Rows → ℝ) (g T : ℝ) :
    (scale r) ⁻¹' event g T = coordVec ⁻¹' (formation r (J:=Rows) (K:=Fin 2) g T) := by
  ext x
  simp only [event,formation,Set.mem_preimage,Set.mem_setOf_eq,weighted_scale]

local instance : MeasurableSpace Physical := borel _
local instance : BorelSpace Physical := ⟨rfl⟩

private theorem weighted_meas (r : Rows → ℝ) : Measurable (weighted (J:=Cols) r) := by
  apply Continuous.measurable
  apply continuous_matrix
  intro i j
  exact continuous_const.mul (PiLp.continuous_apply 2 _ (i,j))

private theorem formed_meas (r : Rows → ℝ) (g T : ℝ) :
    MeasurableSet (formation r (J:=Rows) (K:=Fin 2) g T) :=
  (measurable_const (a:=r)).prodMk measurable_id (formation_closed g T).measurableSet

private theorem coord_meas : Measurable coordVec :=
  (toComplexVec_measurePreserving_gauss (Rows × Cols)).measurable

def readout (Φ : Physical → ℝ) (x : X) := Φ (weighted (fun _ => 1) (coordVec x))

theorem numerator_fixed (r : Rows → ℝ) (g T : ℝ) (Φ : Physical → ℝ) (hm : Measurable Φ) :
    numerator g T Φ r = ∫ x in event g T, readout Φ x ∂law r := by
  have he := coord_meas (formed_meas (fun _ => 1) g T)
  have hscale : Measurable (scale r) :=
    measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply k)
  have hf : Measurable (readout Φ) := hm.comp ((weighted_meas (fun _ => 1)).comp coord_meas)
  have hf2 : Measurable (fun x : Draw => Φ (weighted r x)) := hm.comp (weighted_meas r)
  rw [← map_scale, setIntegral_map (s:=event g T) he hf.aestronglyMeasurable hscale.aemeasurable,
    numerator, ← (toComplexVec_measurePreserving_gauss (Rows × Cols)).map_eq,
    setIntegral_map (g:=toComplexVec (Rows × Cols)) (formed_meas r g T) hf2.aestronglyMeasurable
      (toComplexVec_measurePreserving_gauss (Rows × Cols)).measurable.aemeasurable,
    event_pullback]
  simp only [readout, weighted_scale]
  rfl

theorem denominator_fixed (r : Rows → ℝ) (g T : ℝ) :
    denominator g T r = (law r).real (event g T) := by
  have h := numerator_fixed r g T (fun _ => 1) measurable_const
  simpa [numerator, readout, denominator, cutProbability, Measure.real] using h

/-- Lebesgue density for the 160 real coordinates of the physical matrix. -/
def density (r : Rows → ℝ) (x : X) : ℝ :=
  ∏ k, gaussianPDFReal 0 (variance r k) (x k)

theorem density_law (r : Rows → ℝ) (hr : ∀ i, 0 < r i) :
    law r = volume.withDensity (fun x => ENNReal.ofReal (density r x)) := by
  classical
  unfold law
  refine Measure.pi_eq fun s hs => ?_
  let f (k : Ix) := gaussianPDFReal 0 (variance r k)
  have hnn (k : Ix) (x : ℝ) : 0 ≤ f k x := gaussianPDFReal_nonneg _ _ _
  have hint (k : Ix) : Integrable (f k) := integrable_gaussianPDFReal _ _
  have hprod : Integrable (fun x : X => ∏ k, (s k).indicator (f k) (x k)) :=
    Integrable.fintype_prod fun k => (hint k).indicator (hs k)
  have hrect : (Set.univ.pi s).indicator (fun x : X => ENNReal.ofReal (density r x)) =
      fun x => ENNReal.ofReal (∏ k : Ix, (s k).indicator (f k) (x k)) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      apply congrArg ENNReal.ofReal
      exact Finset.prod_congr rfl fun k _ => (indicator_of_mem (hx k (mem_univ k)) _).symm
    · have hnot := hx
      simp only [Set.mem_univ_pi, not_forall] at hnot
      obtain ⟨k,hk⟩ := hnot
      rw [indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _),
        ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    hrect, ← ofReal_integral_eq_lintegral_ofReal hprod
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hnn k _) _),
    show (volume : Measure X) = Measure.pi (fun _ : Ix => (volume : Measure ℝ)) from rfl,
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun k _ => integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hnn k _) _)]
  apply Finset.prod_congr rfl
  intro k _
  have hv : variance r k ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change (sqrt (r k.1.1))^2 / 2 ≠ 0
    rw [sq_sqrt (hr _).le]
    exact (div_pos (hr _) two_pos).ne'
  rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs k), ← lintegral_indicator (hs k)]
  have he : (s k).indicator (gaussianPDF 0 (variance r k)) =
      fun t => ENNReal.ofReal ((s k).indicator (f k) t) := by
    funext t
    by_cases ht : t ∈ s k <;> simp [ht,gaussianPDF,f]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal ((hint k).indicator (hs k))
    (Filter.Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => hnn k _) _)]

private theorem form_compact (g T : ℝ) : IsCompact (event g T) := by
  have hc : Continuous coordVec := (realPairToComplexVec (Rows × Cols)).continuous.comp
    (PiLp.continuous_toLp 2 _)
  have he : IsClosed (event g T) := (formation_closed g T).preimage
    (continuous_const.prodMk hc)
  let B := max 1 T
  apply (isCompact_Icc (a:=fun _ : Ix => -B) (b:=fun _ : Ix => B)).of_isClosed_subset he
  intro x hx
  have hn := hx.2.2
  have hnorm : ‖weighted (fun _ : Rows => 1) (coordVec x)‖ = ‖coordVec x‖ := by
    simp [Matrix.frobenius_norm_def, weighted, PiLp.norm_eq_of_L2, Fintype.sum_prod_type, sqrt_eq_rpow]
  rw [hnorm] at hn
  change ‖realPairToComplexVec _ (WithLp.toLp 2 x)‖ ^ 2 ≤ T at hn
  rw [(realPairToComplexVec _).norm_map, EuclideanSpace.norm_sq_eq] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  have hb (k : Ix) : |x k| ≤ B := by
    have hk := (Finset.single_le_sum (f:=fun i => (x i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans hn
    by_cases h : |x k| ≤ 1
    · exact h.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      nlinarith [sq_abs (x k),sq_nonneg (|x k|-1)]
  exact ⟨fun k => (abs_le.mp (hb k)).1, fun k => (abs_le.mp (hb k)).2⟩

private def volForm (g T : ℝ) : Measure (event g T) := Measure.comap Subtype.val volume

private instance form_finite (g T : ℝ) : IsFiniteMeasure (volForm g T) := by
  refine ⟨?_⟩
  rw [volForm, comap_subtype_coe_apply ((form_compact g T).measurableSet), Set.image_univ,
    Subtype.range_coe_subtype]
  exact (form_compact g T).measure_lt_top

/-- Fixed physical test as a bounded linear functional on continuous densities.
The test can be discontinuous, including at a compiler bin boundary. -/
private def integrateTest {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (q : K → ℝ)
    (hq : Measurable q) (hb : ∀ x, |q x| ≤ 1) : C(K,ℝ) →L[ℝ] ℝ := by
  have bound (f : C(K,ℝ)) (x : K) : ‖q x * f x‖ ≤ ‖f‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans (by simpa using f.norm_coe_le_norm x)
  have hi (f : C(K,ℝ)) : Integrable (fun x => q x * f x) μ :=
    (integrable_const ‖f‖).mono' (hq.mul f.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (bound f))
  let A : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, q x * f x ∂μ
      map_add' := fun f h => by
        simp only [ContinuousMap.add_apply,mul_add,integral_add (hi f) (hi h)]
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (q _) a]
        rw [integral_const_mul] }
  refine A.mkContinuous (μ.real Set.univ) fun f => ?_
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖f‖) (Filter.Eventually.of_forall (bound f))
  simpa only [A, LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using h

private def squaredCoord {K : Type*} [TopologicalSpace K] (coord : K → X) (hc : Continuous coord)
    (k : Ix) : C(K,ℝ) := ⟨fun y => (coord y k)^2, ((continuous_apply k).comp hc).pow 2⟩

private def compactDensity {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (coord : K → X) (hc : Continuous coord) (r : Rows → ℝ) : C(K,ℝ) :=
  ∏ k : Ix, (sqrt (π*r k.1.1))⁻¹ • NormedSpace.exp
    ((-(r k.1.1)⁻¹) • squaredCoord coord hc k)

private theorem compact_density_eval {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (coord : K → X) (hc : Continuous coord) (r : Rows → ℝ) (hr : ∀ i, 0 < r i) (x : K) :
    compactDensity coord hc r x = density r (coord x) := by
  unfold compactDensity density
  rw [ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro k _
  let hom := ContinuousMap.evalAlgHom ℝ ℝ x
  have hh : Continuous hom := continuous_eval_const (F:=C(K,ℝ)) x
  have hx := NormedSpace.map_exp hom hh
    ((-(r k.1.1)⁻¹) • squaredCoord coord hc k)
  change (NormedSpace.exp _ : C(K,ℝ)) x = NormedSpace.exp _ at hx
  simp only [ContinuousMap.smul_apply, smul_eq_mul, hx, gaussianPDFReal, variance, NNReal.coe_mk,
    sq_sqrt (hr _).le, sub_zero]
  change _ = (sqrt (2 * π * (r k.1.1 / 2)))⁻¹ * rexp (-(coord x k)^2 / (2 * (r k.1.1 / 2)))
  rw [show 2*π*(r k.1.1 / 2) = π*r k.1.1 by ring, show 2*(r k.1.1/2)=r k.1.1 by ring]
  congr 1
  change NormedSpace.exp (-(r k.1.1)⁻¹ * (coord x k)^2) = _
  rw [Real.exp_eq_exp_ℝ]
  congr 1
  ring

private theorem compact_density_smooth {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (coord : K → X) (hc : Continuous coord) (r : Rows → ℝ) (hr : ∀ i, 0 < r i) :
    ContDiffAt ℝ 4 (compactDensity coord hc) r := by
  unfold compactDensity
  apply contDiffAt_prod
  intro k _
  have hi : ContDiffAt ℝ 4 (fun t : Rows → ℝ => t k.1.1) r := by fun_prop
  have hpi : 0 < π*r k.1.1 := mul_pos pi_pos (hr _)
  have ha := ((contDiffAt_const (c:=π)).mul hi).sqrt hpi.ne'
  apply (ha.inv (sqrt_pos_of_pos hpi).ne').smul
  apply (NormedSpace.exp_analytic _ (𝕂:=ℝ)).contDiffAt.comp r
  exact (hi.inv (hr _).ne').neg.smul contDiffAt_const

/-- For every bounded measurable physical receiver, density differentiation
is valid on the positive orthant, even when the observation has hard cuts. -/
theorem numerator_smooth (g T : ℝ) (Φ : Physical → ℝ) (hm : Measurable Φ) (hb : ∀ X, |Φ X| ≤ 1)
    (r : Rows → ℝ) (hr : ∀ i, 0 < r i) : ContDiffAt ℝ 4 (numerator g T Φ) r := by
  let K := event g T
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (form_compact g T)
  let coord : K → X := Subtype.val
  have hc : Continuous coord := continuous_subtype_val
  let q : K → ℝ := fun x => readout Φ x.val
  have hq : Measurable q := ((hm.comp ((weighted_meas (fun _ => 1)).comp coord_meas))).comp measurable_subtype_coe
  let L := integrateTest (volForm g T) q hq (fun x => hb _)
  have hs := L.contDiff.contDiffAt.comp r (compact_density_smooth coord hc r hr)
  apply hs.congr_of_eventuallyEq
  have hp : ∀ᶠ t : Rows → ℝ in 𝓝 r, ∀ i, 0 < t i :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (hr i))
  refine hp.mono fun t ht => ?_
  simp only [Function.comp_apply]
  rw [numerator_fixed t g T Φ hm, density_law t ht]
  have hd : Measurable (density t) := Finset.measurable_prod _ fun k _ =>
    (measurable_gaussianPDFReal 0 (variance t k)).comp (measurable_pi_apply k)
  have hn x : 0 ≤ density t x := Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hd.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (readout Φ) (form_compact g T).measurableSet]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [← integral_subtype_comap (form_compact g T).measurableSet]
  change _ = ∫ x : K, q x * compactDensity coord hc t x ∂volForm g T
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change density t x.val * readout Φ x.val = q x * compactDensity coord hc t x
    rw [compact_density_eval coord hc t ht]
    exact mul_comm _ _

theorem denominator_smooth (g T : ℝ) (r : Rows → ℝ) (hr : ∀ i, 0 < r i) :
    ContDiffAt ℝ 4 (denominator g T) r := by
  have he : denominator g T = numerator g T (fun _ => 1) := by
    funext v
    simp [numerator,denominator,cutProbability, Measure.real]
  rw [he]
  exact numerator_smooth g T _ measurable_const (fun _ => by norm_num) r hr

#print axioms map_scale
#print axioms numerator_fixed
#print axioms denominator_fixed
#print axioms density_law
#print axioms numerator_smooth
#print axioms denominator_smooth

end SixBirdsBH.Replica.Gravitational.EulerPhysicalDensity
