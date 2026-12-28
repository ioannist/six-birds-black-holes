import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite-interval drift tube for the actual hard-clipping edge test.
The Brownian time and drift are the original two and minus twenty.
The endpoint likelihood is evaluated once for all partition cells. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SixBirdsBH.Replica.Gravitational

/-- Completing the square for each Brownian increment of positive
variance. The original covariance scale is unchanged. -/
theorem bohr_airy_gaussian_tilt (v : ℝ≥0) (hv : v ≠ 0) (drift x : ℝ) :
    gaussianPDFReal (-drift * v) v x =
      gaussianPDFReal 0 v x * Real.exp (-drift*x-(v : ℝ)*drift^2/2) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal, sub_zero, mul_assoc]
  rw [← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The finite-dimensional tilt telescopes to the endpoint density
`exp(-20*B(2)-400)` on every partition whose total time is two. -/
theorem bohr_airy_partition_tilt {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (hTime : ∑ i, (v i : ℝ) = 2)
    (x : ι → ℝ) :
    (∏ i, gaussianPDFReal (-20 * v i) (v i) (x i)) =
      (∏ i, gaussianPDFReal 0 (v i) (x i)) *
        Real.exp (-20*(∑ i, x i)-400) := by
  simp_rw [bohr_airy_gaussian_tilt _ (hv _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, hTime]
  ring

private theorem bohr_airy_gaussian_product_density {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) (v i)) =
      (Measure.pi (fun _ : ι => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (v i) (x i))) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi]
  have hInt : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal (m i) (v i) (x i))
      (Measure.pi (fun i => volume.restrict (s i))) :=
    Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal _ _).restrict)
  have hPos : ∀ x : ι → ℝ, 0 ≤ ∏ i, gaussianPDFReal (m i) (v i) (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hPos),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal _ _).restrict
      (ae_of_all _ (gaussianPDFReal_nonneg _ _)),
    gaussianReal_of_var_ne_zero _ (hv i), withDensity_apply _ (hs i)]
  rfl

/-- On each finite Brownian partition the endpoint change of measure
changes the increment means to `-20 * variance` and preserves their
independence and variances. -/
theorem bohr_airy_partition_measure {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (hTime : ∑ i, (v i : ℝ) = 2) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-20*(∑ i, x i)-400))) =
      Measure.pi (fun i => gaussianReal (-20*v i) (v i)) := by
  rw [bohr_airy_gaussian_product_density _ _ hv, bohr_airy_gaussian_product_density _ _ hv,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, bohr_airy_partition_tilt v hv hTime,
    ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))]

/-- On the original path space the drift correction restores the
centered independent Gaussian increments at each finite grid. The
tilt consumes only the sum of those same increments at time two. -/
theorem bohr_airy_centered_partition {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {terminal : Ω → ℝ} {increments : Ω → ι → ℝ}
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (hTime : ∑ i, (v i : ℝ) = 2)
    (hInc : Measurable increments)
    (hLaw : μ.map increments = Measure.pi (fun i => gaussianReal 0 (v i)))
    (hEnd : ∀ ω, terminal ω = ∑ i, increments ω i) :
    (μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-20*terminal ω-400)))).map
        (fun ω i => increments ω i + 20*v i) = Measure.pi (fun i => gaussianReal 0 (v i)) := by
  let w := fun x : ι → ℝ => ENNReal.ofReal (Real.exp (-20*(∑ i, x i)-400))
  let shift := fun (i : ι) (x : ℝ) => x+20*v i
  have hw : Measurable w := by unfold w; fun_prop
  have hShift : Measurable (fun x : ι → ℝ => fun i => shift i (x i)) := by
    unfold shift
    fun_prop
  have hPush : (μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-20*terminal ω-400)))).map
      increments = (μ.map increments).withDensity w := by
    ext1 s hs
    rw [Measure.map_apply hInc hs, withDensity_apply _ (hInc hs), withDensity_apply _ hs,
      setLIntegral_map hs hw hInc]
    simp only [w, hEnd]
  have hTranslated (i : ι) : (gaussianReal (-20*v i) (v i)).map (shift i) = gaussianReal 0 (v i) := by
    dsimp [shift]
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  letI (i : ι) : SigmaFinite ((gaussianReal (-20*v i) (v i)).map (shift i)) := by
    rw [hTranslated i]
    infer_instance
  change Measure.map ((fun x i => shift i (x i)) ∘ increments) _ = _
  rw [← Measure.map_map hShift hInc, hPush, hLaw]
  change ((Measure.pi (fun i => gaussianReal 0 (v i))).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-20*(∑ i, x i)-400)))).map _ = _
  rw [bohr_airy_partition_measure v hv hTime,
    Measure.pi_map_pi (fun i => (show Measurable (shift i) by unfold shift; fun_prop).aemeasurable)]
  simp_rw [hTranslated]

/-- The endpoint density is normalized by the actual variance-two
Gaussian law, without an additional constant for the tube. -/
theorem bohr_airy_tilt_normalization {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {terminal : Ω → ℝ}
    (hTerminal : μ.map terminal = gaussianReal 0 2) :
    (∫ ω, Real.exp (-20*terminal ω-400) ∂μ) = 1 := by
  have h := mgf_gaussianReal hTerminal (-20 : ℝ)
  have hValue : (∫ ω, Real.exp (-20*terminal ω) ∂μ) = Real.exp 400 := by
    norm_num [mgf] at h ⊢
    exact h
  simp_rw [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, hValue, ← Real.exp_add]
  norm_num

/-- The tilted path law is a probability measure. The density is
integrable by the Gaussian moment-generating function at time two. -/
theorem bohr_airy_tilt_measure_univ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {terminal : Ω → ℝ} (hMeas : Measurable terminal)
    (hTerminal : μ.map terminal = gaussianReal 0 2) :
    (μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-20*terminal ω-400)))) univ = 1 := by
  have hInt : Integrable (fun x : ℝ => Real.exp (-20*x)) (μ.map terminal) := by
    rw [hTerminal]
    exact integrable_exp_mul_gaussianReal (-20)
  have hComp : Integrable (fun ω => Real.exp (-20*terminal ω-400)) μ := by
    have h := (integrable_map_measure (by fun_prop :
      AEStronglyMeasurable (fun x : ℝ => Real.exp (-20*x)) (μ.map terminal))
      hMeas.aemeasurable).mp hInt
    simpa [Function.comp_def, sub_eq_add_neg, Real.exp_add] using h.mul_const (Real.exp (-400))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hComp (ae_of_all _ (fun ω => (Real.exp_pos _).le)),
    bohr_airy_tilt_normalization hTerminal, ENNReal.ofReal_one]

/-- A square process with the Brownian terminal second moment has
grid escape probability at most eight ninths at radius three halves. -/
theorem bohr_airy_grid_exit_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
    {B : ℕ → Ω → ℝ} (n : ℕ)
    (hSquare : Submartingale (fun k ω => (B k ω)^2) 𝒢 μ)
    (hMoment : (∫ ω, (B n ω)^2 ∂μ) ≤ 2) :
    μ {ω | ∃ k ≤ n, (3/2 : ℝ) < |B k ω|} ≤ (8/9 : ℝ≥0∞) := by
  let high := {ω | (9/4 : ℝ) ≤
      (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => (B k ω)^2)}
  have hSub : {ω | ∃ k ≤ n, (3/2 : ℝ) < |B k ω|} ⊆ high := by
    intro ω hω
    obtain ⟨k, hk, hB⟩ := hω
    have hSq : (9/4 : ℝ) ≤ (B k ω)^2 := by
      rw [← sq_abs]
      nlinarith only [hB, mul_nonneg (sub_nonneg.mpr hB.le) (abs_nonneg (B k ω))]
    exact hSq.trans (Finset.le_sup'
      (s := Finset.range (n+1)) (f := fun k => (B k ω)^2)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)))
  have hMax : (9/4 : ℝ≥0∞)*μ high ≤ ENNReal.ofReal (∫ ω in high, (B n ω)^2 ∂μ) := by
    simpa [high, ENNReal.smul_def] using
      (maximal_ineq (ε := (9/4 : ℝ≥0)) hSquare (fun _ _ => sq_nonneg _) n)
  have hInt : (∫ ω in high, (B n ω)^2 ∂μ) ≤ 2 :=
    (setIntegral_le_integral (hSquare.integrable n) (ae_of_all _ (fun ω => sq_nonneg (B n ω)))).trans hMoment
  have hMax' : (9/4 : ℝ≥0∞)*μ high ≤ 2 := hMax.trans (by exact_mod_cast ENNReal.ofReal_le_ofReal hInt)
  calc
    _ ≤ μ high := measure_mono hSub
    _ ≤ 2/(9/4 : ℝ≥0∞) := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))).2
      simpa only [mul_comm] using hMax'
    _ = _ := by
      have h : (2 : ℝ)/(9/4) = 8/9 := by norm_num
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9), ENNReal.ofReal_ofNat]
        using congrArg ENNReal.ofReal h

/-- A closed path tube is sufficient: the two existing Airy trial
forms are strictly below minus one even on its boundary. The dense
grid argument then uses no atomlessness of the Brownian maximum. -/
theorem bohr_airy_centered_tube_of_grids {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}
    (hPath : ∀ ω, Continuous (fun t => B t ω)) (hMeas : ∀ t, Measurable (B t))
    {τ : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {𝒢 : ℕ → Filtration ℕ ‹MeasurableSpace Ω›}
    (hSquare : ∀ n, Submartingale (fun k ω => (B (τ n k) ω)^2) (𝒢 n) μ)
    (hMoment : ∀ n, (∫ ω, (B (τ n (N n)) ω)^2 ∂μ) ≤ 2)
    (hNested : Monotone (fun n => (τ n) '' Iic (N n)))
    (hDense : Icc (0 : ℝ) 2 ⊆ closure (⋃ n, (τ n) '' Iic (N n))) :
    (1/9 : ℝ≥0∞) ≤ μ {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω| ≤ 3/2} := by
  let bad (n : ℕ) := {ω | ∃ k ≤ N n, (3/2 : ℝ) < |B (τ n k) ω|}
  have hBadMeas (n : ℕ) : MeasurableSet (bad n) := by
    have h : bad n = ⋃ k : ℕ, ⋃ _ : k ≤ N n, {ω | (3/2 : ℝ) < |B (τ n k) ω|} := by
      ext ω
      simp [bad]
    rw [h]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ =>
      measurableSet_lt measurable_const (hMeas (τ n k)).abs))
  have hMono : Monotone bad := by
    intro i j hij ω hw
    obtain ⟨k, hk, hval⟩ := hw
    obtain ⟨l, hl, hτ⟩ := hNested hij (Set.mem_image_of_mem (τ i) (show k ∈ Iic (N i) from hk))
    exact ⟨l, hl, hτ ▸ hval⟩
  have hAll : μ (⋃ n, bad n) ≤ (8/9 : ℝ≥0∞) := by
    rw [hMono.measure_iUnion]
    exact iSup_le (fun n => bohr_airy_grid_exit_bound (N n) (hSquare n) (hMoment n))
  have hGood : (⋃ n, bad n)ᶜ ⊆ {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω| ≤ 3/2} := by
    intro ω hω t ht
    let good := {s : ℝ | |B s ω| ≤ 3/2}
    have hClosed : IsClosed good := isClosed_le (hPath ω).abs continuous_const
    refine closure_minimal ?_ hClosed (hDense ht)
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := hn
    exact not_lt.mp (fun h => hω (Set.mem_iUnion.mpr ⟨n, k, hk, h⟩))
  calc
    (1/9 : ℝ≥0∞) = 1 - 8/9 := by
      have h : (1/9 : ℝ) = 1-8/9 := by norm_num
      simpa only [ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 8/9),
        ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9), ENNReal.ofReal_ofNat]
        using congrArg ENNReal.ofReal h
    _ ≤ μ (⋃ n, bad n)ᶜ := by
      rw [measure_compl (MeasurableSet.iUnion hBadMeas) (ne_of_lt (by finiteness)), measure_univ]
      exact tsub_le_tsub_left hAll _
    _ ≤ _ := measure_mono hGood

/-- On the physical drift tube, the endpoint likelihood costs at
most `exp(430)`. This transports the centered small-ball bound to
the original Brownian measure. -/
theorem bohr_airy_drift_tube_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ → Ω → ℝ}
    (letDensity : Ω → ℝ≥0∞)
    (hDensity : ∀ ω, letDensity ω = ENNReal.ofReal (Real.exp (-20*B 2 ω-400)))
    (hTubeMeas : MeasurableSet {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2})
    (hCentered : (1/9 : ℝ≥0∞) ≤
      (μ.withDensity letDensity) {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2}) :
    ENNReal.ofReal (Real.exp (-430))/9 ≤ μ {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2} := by
  let tube := {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2}
  have hBound : (μ.withDensity letDensity) tube ≤ ENNReal.ofReal (Real.exp 430)*μ tube := by
    rw [withDensity_apply _ hTubeMeas]
    calc
      _ ≤ ∫⁻ _ in tube, ENNReal.ofReal (Real.exp 430) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hTubeMeas] with ω hω
        rw [hDensity]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have h := (abs_le.mp (hω 2 ⟨by norm_num, le_rfl⟩)).1
        linarith
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hLower := mul_le_mul_right (hCentered.trans hBound) (ENNReal.ofReal (Real.exp (-430)))
  have hCancel : ENNReal.ofReal (Real.exp (-430)) * ENNReal.ofReal (Real.exp 430) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    norm_num
  rw [← mul_assoc, hCancel, one_mul] at hLower
  have hRatio : ENNReal.ofReal (Real.exp (-430))/9 =
      ENNReal.ofReal (Real.exp (-430))*(1/9) := by simp [div_eq_mul_inv]
  exact hRatio.symm ▸ hLower

/-- The finite-time tube probability used for the two Airy trials.
Its grid inputs are the squared submartingale and second moment on
the centered tilted law. The finite-increment tilt and normalization
are for the original Brownian path and terminal value. -/
theorem bohr_airy_wiener_tube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ → Ω → ℝ}
    (hPath : ∀ ω, Continuous (fun t => B t ω)) (hMeas : ∀ t, Measurable (B t))
    (hTerminal : μ.map (B 2) = gaussianReal 0 2)
    {τ : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {𝒢 : ℕ → Filtration ℕ ‹MeasurableSpace Ω›}
    (hNested : Monotone (fun n => (τ n) '' Iic (N n)))
    (hDense : Icc (0 : ℝ) 2 ⊆ closure (⋃ n, (τ n) '' Iic (N n)))
    (hTubeMeas : MeasurableSet {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2})
    (hGrid : let tilted := μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-20*B 2 ω-400)))
      (∀ n, Submartingale (fun k ω => (B (τ n k) ω+20*τ n k)^2) (𝒢 n) tilted) ∧
      (∀ n, (∫ ω, (B (τ n (N n)) ω+20*τ n (N n))^2 ∂tilted) ≤ 2)) :
    ENNReal.ofReal (Real.exp (-430))/9 ≤ μ {ω | ∀ t ∈ Icc (0 : ℝ) 2, |B t ω+20*t| ≤ 3/2} := by
  let density := fun ω => ENNReal.ofReal (Real.exp (-20*B 2 ω-400))
  haveI : IsProbabilityMeasure (μ.withDensity density) :=
    ⟨bohr_airy_tilt_measure_univ (hMeas 2) hTerminal⟩
  obtain ⟨hSquare, hMoment⟩ := hGrid
  apply bohr_airy_drift_tube_probability density (fun _ => rfl) hTubeMeas
  exact bohr_airy_centered_tube_of_grids (μ := μ.withDensity density) (B := fun t ω => B t ω+20*t)
    (fun ω => (hPath ω).add (continuous_const.mul continuous_id))
    (fun t => (hMeas t).add_const _) hSquare hMoment hNested hDense

#print axioms bohr_airy_gaussian_tilt
#print axioms bohr_airy_partition_tilt
#print axioms bohr_airy_partition_measure
#print axioms bohr_airy_centered_partition
#print axioms bohr_airy_tilt_normalization
#print axioms bohr_airy_tilt_measure_univ
#print axioms bohr_airy_grid_exit_bound
#print axioms bohr_airy_centered_tube_of_grids
#print axioms bohr_airy_drift_tube_probability
#print axioms bohr_airy_wiener_tube

end SixBirdsBH.Replica.Gravitational
