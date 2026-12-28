import SixBirdsBH.Replica.Gravitational.BohrTaggedEnsemble
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Borel tagged readouts for varying energy spectra. The entrywise
formula uses the exact coincidence condition between two gaps. -/
noncomputable section
open Matrix Finset MeasureTheory Set Filter
open scoped BigOperators Matrix Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance : MeasurableSpace (Matrix I I ℂ) := borel _
local instance : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

def bohrTagGapEntry (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (tag : ℝ → ℝ) (X : Matrix I I ℂ) (a b i j : I) : ℂ :=
  let w := E i - E a
  let c : ℂ := (g * Real.sqrt (emissionBath Ω w) : ℝ)
  if 0 < w ∧ E j - E b = w then (tag w : ℂ) * (c * O a i * X i j * star (c * O b j)) else 0

omit [DecidableEq I] in
private theorem bohr_tag_gap_entry_eq (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (tag : ℝ → ℝ) (X : Matrix I I ℂ) (a b i j : I) :
    (∑ ω : EmissionFrequency E, (tag ω.val : ℂ) *
      (bohrEmissionOperator E O g Ω ω a i * X i j * star (bohrEmissionOperator E O g Ω ω b j))) =
      bohrTagGapEntry E O g Ω tag X a b i j := by
  let w := E i - E a
  by_cases h : 0 < w ∧ E j - E b = w
  · let ω : EmissionFrequency E := ⟨w, mem_emission_frequencies.mpr ⟨h.1, i, a, rfl⟩⟩
    rw [Finset.sum_eq_single ω]
    · simp [bohrEmissionOperator, bohrTagGapEntry, w, h, ω]
    · intro k _ hne
      have hn : E i - E a ≠ k.val := fun he => hne (Subtype.ext he.symm)
      simp [bohrEmissionOperator, hn]
    · simp
  · rw [bohrTagGapEntry, if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hw : E i - E a = k.val
    · have hother : E j - E b ≠ k.val := fun he => h ⟨by
        change 0 < E i - E a
        rw [hw]
        exact (mem_emission_frequencies.mp k.property).1, he.trans hw.symm⟩
      simp [bohrEmissionOperator, hother]
    · simp [bohrEmissionOperator, hw]

omit [DecidableEq I] in
/-- In the entirely explicit double sum each positive gap is counted
once, with its coherent joint contribution when gaps coincide. -/
theorem bohr_tag_map_gap_formula (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (tag : ℝ → ℝ) (X : Matrix I I ℂ) (a b : I) :
    bohrTagMap (bohrEmissionOperator E O g Ω) (fun k => tag k.val) X a b =
      ∑ i, ∑ j, bohrTagGapEntry E O g Ω tag X a b i j := by
  let F (ω : EmissionFrequency E) (i j : I) := (tag ω.val : ℂ) *
    (bohrEmissionOperator E O g Ω ω a i * X i j * star (bohrEmissionOperator E O g Ω ω b j))
  calc
    _ = ∑ ω, ∑ j, ∑ i, F ω i j := by
      simp only [bohrTagMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, F]
    _ = ∑ j, ∑ ω, ∑ i, F ω i j := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ ω, F ω i j := by
      apply Finset.sum_congr rfl
      exact fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ ω, F ω i j := Finset.sum_comm
    _ = _ := by simp_rw [F, bohr_tag_gap_entry_eq]

variable {W : Type*} [MeasurableSpace W]

omit [DecidableEq I] in
private theorem bohr_measurable_entries {M : W → Matrix I I ℂ}
    (h : ∀ i j, Measurable (fun s => M s i j)) : Measurable M := by
  have hcast : Continuous (fun f : I → I → ℂ => (of f : Matrix I I ℂ)) :=
    continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
  exact hcast.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h i))

omit [Fintype I] [DecidableEq I] in
private theorem bohr_entry_measurable (i j : I) : Measurable (fun M : Matrix I I ℂ => M i j) :=
  ((continuous_id : Continuous (id : Matrix I I ℂ → Matrix I I ℂ)).matrix_elem i j).measurable

omit [DecidableEq I] in
theorem bohr_tag_map_measurable (E : W → I → ℝ) (O X : W → Matrix I I ℂ) (g Ω : ℝ)
    {tag : ℝ → ℝ} (hE : Measurable E) (hO : Measurable O) (hX : Measurable X)
    (htag : Measurable tag) :
    Measurable (fun s => bohrTagMap (bohrEmissionOperator (E s) (O s) g Ω)
      (fun ω => tag ω.val) (X s)) := by
  apply bohr_measurable_entries
  intro a b
  simp_rw [bohr_tag_map_gap_formula]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  let w (s : W) := E s i - E s a
  have hcoord (k : I) : Measurable (fun s => E s k) := (measurable_pi_apply k).comp hE
  have hw : Measurable w := (hcoord i).sub (hcoord a)
  have hm := hw.max (measurable_const (a := (0 : ℝ)))
  have hb : Measurable (fun s => emissionBath Ω (w s)) := hm.div (measurable_const.add hm)
  have hc : Measurable (fun s => (↑(g * Real.sqrt (emissionBath Ω (w s))) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_const.mul (Real.continuous_sqrt.measurable.comp hb))
  have hcond : MeasurableSet {s | 0 < w s ∧ E s j - E s b = w s} :=
    (measurableSet_lt measurable_const hw).inter (measurableSet_eq_fun ((hcoord j).sub (hcoord b)) hw)
  refine Measurable.ite hcond ?_ measurable_const
  have h₁ := hc.mul ((bohr_entry_measurable a i).comp hO)
  have h₂ := hc.mul ((bohr_entry_measurable b j).comp hO)
  exact (Complex.measurable_ofReal.comp (htag.comp hw)).mul
    ((h₁.mul ((bohr_entry_measurable i j).comp hX)).mul (continuous_star.measurable.comp h₂))

omit [DecidableEq I] in
private theorem bohr_trace_measurable : Measurable (Matrix.trace : Matrix I I ℂ → ℂ) := by
  exact Finset.measurable_sum _ fun i _ => bohr_entry_measurable i i

theorem bohr_rate_measurable (E : W → I → ℝ) (O : W → Matrix I I ℂ) (g Ω : ℝ)
    (hE : Measurable E) (hO : Measurable O) :
    Measurable (fun s => bohrEmissionRate (E s) (O s) g Ω) := by
  apply bohr_measurable_entries
  intro i j
  have hentry (s : W) : bohrEmissionRate (E s) (O s) g Ω i j =
      (bohrTagMap (bohrEmissionOperator (E s) (O s) g Ω)
        (fun _ => 1) (Matrix.single j i 1)).trace := by
    simp only [bohrEmissionRate, Matrix.sum_apply, bohrTagMap, Matrix.trace_sum,
      Complex.ofReal_one, one_smul]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_single]
    simp
  simp_rw [hentry]
  have hm := bohr_tag_map_measurable E O (fun _ => Matrix.single j i (1 : ℂ)) g Ω
    (tag := fun _ => 1) hE hO measurable_const measurable_const
  exact bohr_trace_measurable.comp hm

private theorem emission_kick_weight_continuous (δ : ℝ) : Continuous (emissionKickWeight δ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have he : emissionKickWeight δ =ᶠ[𝓝 r] fun _ => Real.sqrt δ := by
      filter_upwards [gt_mem_nhds hr] with x hx
      simp [emissionKickWeight, not_lt.mpr hx.le]
    exact continuousAt_const.congr_of_eventuallyEq he
  · have hExp : HasDerivAt (fun x : ℝ => Real.exp (-δ * x)) (-δ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-δ)).exp)
    have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-δ * x)) δ 0 := by
      simpa only [neg_neg] using hExp.const_sub 1
    have hright : Tendsto (fun x : ℝ => (1 - Real.exp (-δ * x)) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 δ) := by
      simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using hderiv.tendsto_slope_zero_right
    apply continuousAt_iff_continuous_left'_right'.mpr
    have hzero : emissionKickWeight δ 0 = Real.sqrt δ := by simp [emissionKickWeight]
    constructor
    · rw [ContinuousWithinAt, hzero]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
      exact (if_neg (not_lt.mpr hx.le)).symm
    · rw [ContinuousWithinAt, hzero]
      apply Tendsto.congr' _ (Real.continuous_sqrt.continuousAt.tendsto.comp hright)
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact (if_pos hx).symm
  · have he : emissionKickWeight δ =ᶠ[𝓝 r] fun x => Real.sqrt ((1 - Real.exp (-δ * x)) / x) := by
      filter_upwards [lt_mem_nhds hr] with x hx
      exact if_pos hx
    have hnum : Continuous (fun x : ℝ => 1 - Real.exp (-δ * x)) := by fun_prop
    have hc : ContinuousAt (fun x : ℝ => Real.sqrt ((1 - Real.exp (-δ * x)) / x)) r :=
      Real.continuous_sqrt.continuousAt.comp (hnum.continuousAt.div continuousAt_id hr.ne')
    exact hc.congr_of_eventuallyEq he

private theorem bohr_kick_measurable {R : W → Matrix I I ℂ} (hR : Measurable R)
    (hherm : ∀ s, IsSelfAdjoint (R s)) (δ : ℝ) :
    Measurable (fun s => cfc (emissionKickWeight δ) (R s)) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let H := {A : Matrix I I ℂ | IsSelfAdjoint A}
  have hc : ContinuousOn (cfc (emissionKickWeight δ)) H := by
    intro A hA
    let b := (‖A‖ + 1) * ‖(1 : Matrix I I ℂ)‖
    refine ContinuousWithinAt.cfc (p := IsSelfAdjoint) (isCompact_closedBall (0 : ℝ) b)
      (emissionKickWeight δ) hA continuousWithinAt_id ?_ ?_ (emission_kick_weight_continuous δ).continuousOn
    · have hnear : ∀ᶠ B : Matrix I I ℂ in 𝓝[H] A, ‖B‖ < ‖A‖ + 1 :=
        mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_lt continuousAt_const
          (lt_add_one _))
      filter_upwards [hnear] with B hB
      exact (spectrum.subset_closedBall_norm_mul B).trans
        (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _)))
    · exact eventually_mem_nhdsWithin
  exact (continuousOn_iff_continuous_restrict.mp hc).measurable.comp
    (hR.subtype_mk (p := IsSelfAdjoint) (h := hherm))

theorem bohr_finite_tag_map_factor (E : I → ℝ) (O X : Matrix I I ℂ) (g Ω δ : ℝ)
    (tag : ℝ → ℝ) :
    let U := emissionFreePhase E δ
    let F := cfc (emissionKickWeight δ) (bohrEmissionRate E O g Ω)
    bohrTagMap (fun ω => finiteEmissionOperations E O g Ω δ (some ω)) (fun ω => tag ω.val) X =
      U * bohrTagMap (bohrEmissionOperator E O g Ω) (fun ω => tag ω.val) (F * X * Fᴴ) * Uᴴ := by
  dsimp only
  simp only [bohrTagMap, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [finiteEmissionOperations, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- In the actual finite tagged operation the spectral weight is measurable
even at a zero rate, and the varying frequency labels retain exact gap coincidences. -/
theorem bohr_finite_tag_map_measurable (E : W → I → ℝ) (O X : W → Matrix I I ℂ) (g Ω δ : ℝ)
    {tag : ℝ → ℝ} (hE : Measurable E) (hO : Measurable O) (hX : Measurable X)
    (htag : Measurable tag) :
    Measurable (fun s => bohrTagMap (fun ω => finiteEmissionOperations (E s) (O s) g Ω δ (some ω))
      (fun ω => tag ω.val) (X s)) := by
  have hU : Measurable (fun s => emissionFreePhase (E s) δ) := by
    refine (show Continuous (fun x : I → ℝ => emissionFreePhase x δ) from ?_).measurable.comp hE
    unfold emissionFreePhase
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fun_prop
  have hF := bohr_kick_measurable (bohr_rate_measurable E O g Ω hE hO)
    (fun s => (bohr_emission_rate_positive (E s) (O s) g Ω).isHermitian) δ
  have ha : Continuous (fun A : Matrix I I ℂ => Aᴴ) := continuous_id.matrix_conjTranspose
  have hx := (hF.mul hX).mul (ha.measurable.comp hF)
  simp_rw [bohr_finite_tag_map_factor]
  exact (hU.mul (bohr_tag_map_measurable E O _ g Ω hE hO hx htag)).mul (ha.measurable.comp hU)

/-- On positive first-tag support the actual ensemble's one- and two-tag
clock limits give the normalized infinitesimal conditional rate. -/
theorem bohr_measurable_ensemble_conditional_limit (μ : Measure W)
    (E : W → I → ℝ) (O X : W → Matrix I I ℂ) (g Ω : ℝ) (tag₁ tag₂ : ℝ → ℝ)
    (hE : Measurable E) (hO : Measurable O) (hX : Measurable X)
    (hm₁ : Measurable tag₁) (hm₂ : Measurable tag₂)
    (htag₁ : ∀ t, tag₁ t ∈ Icc (0 : ℝ) 1) (htag₂ : ∀ t, tag₂ t ∈ Icc (0 : ℝ) 1)
    (hMoment₁ : Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ *
      SixBirdsQGGR.traceNorm (X s)) μ)
    (hMoment₂ : Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ ^ 2 *
      SixBirdsQGGR.traceNorm (X s)) μ) :
    let M (δ : ℝ) (s : W) (tag : ℝ → ℝ) := bohrTagMap
      (fun ω => finiteEmissionOperations (E s) (O s) g Ω δ (some ω)) (fun ω => tag ω.val)
    let L (s : W) (tag : ℝ → ℝ) := bohrTagMap
      (bohrEmissionOperator (E s) (O s) g Ω) (fun ω => tag ω.val)
    let A δ := ∫ s, (M δ s tag₁ (X s)).trace.re ∂μ
    let Q δ := ∫ s, (M δ s tag₂ (M δ s tag₁ (X s))).trace.re ∂μ
    let A₀ := ∫ s, (L s tag₁ (X s)).trace.re ∂μ
    let Q₀ := ∫ s, (L s tag₂ (L s tag₁ (X s))).trace.re ∂μ
    0 < A₀ → (∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ) ∧
      Tendsto (fun δ => (Q δ / A δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (Q₀ / A₀)) := by
  intro M L A Q A₀ Q₀ hA₀
  have htrace : Measurable (fun A : Matrix I I ℂ => A.trace.re) :=
    Complex.measurable_re.comp bohr_trace_measurable
  have hM₁ (δ : ℝ) : Measurable (fun s => M δ s tag₁ (X s)) :=
    bohr_finite_tag_map_measurable E O X g Ω δ hE hO hX hm₁
  have hM₂ (δ : ℝ) : Measurable (fun s => M δ s tag₂ (M δ s tag₁ (X s))) :=
    bohr_finite_tag_map_measurable E O _ g Ω δ hE hO (hM₁ δ) hm₂
  have h := bohr_tagged_ensemble_rate_limits μ E O g Ω tag₁ tag₂ X htag₁ htag₂
    (fun δ _ => (htrace.comp (hM₁ δ)).aestronglyMeasurable)
    (fun δ _ => (htrace.comp (hM₂ δ)).aestronglyMeasurable) hMoment₁ hMoment₂
  change Tendsto (fun δ => A δ / δ) _ (𝓝 A₀) ∧
    Tendsto (fun δ => Q δ / δ ^ 2) _ (𝓝 Q₀) at h
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  have ha : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ := by
    filter_upwards [hd, tendsto_const_nhds.eventually_lt h.1 hA₀] with δ hδ hpos
    exact (div_pos_iff_of_pos_right hδ).mp hpos
  refine ⟨ha, Tendsto.congr' ?_ (h.2.div h.1 hA₀.ne')⟩
  filter_upwards [hd, ha] with δ hδ ha
  change (Q δ / δ ^ 2) / (A δ / δ) = (Q δ / A δ) / δ
  field_simp [hδ.ne', ha.ne']

#print axioms bohr_tag_map_gap_formula
#print axioms bohr_tag_map_measurable
#print axioms bohr_rate_measurable
#print axioms bohr_finite_tag_map_measurable
#print axioms bohr_measurable_ensemble_conditional_limit

end SixBirdsBH.Replica.Gravitational
