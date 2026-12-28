import SixBirdsBH.Replica.Gravitational.RecordKernelBorn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

variable {g Ω δ F : ℝ}

theorem prior_bound (E : I → ℝ) (O : Matrix I I ℂ)
    (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hF : 0 ≤ F) {π : I → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i ≤ 1) {f : (Fin n → Option ℝ) → ℝ}
    (hf : ∀ r, |f r| ≤ F) :
    |bohrQuantumRecordExpectation E O g Ω δ π n f| ≤ F := by
  have ht := bohr_quantum_record_prior_l1_lip E O (g := g) hΩ hδ hF π (fun _ => 0) n f hf
  have he : bohrQuantumRecordExpectation E O g Ω δ (fun _ => 0) n f = 0 := by
    simp [bohrQuantumRecordExpectation]
  simp only [he,sub_zero,abs_of_nonneg (hπ _)] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hs hF).trans_eq (mul_one F))

theorem integrable_of_bound {f : W → ℝ} (μ : Measure W) [IsFiniteMeasure μ]
    (hm : Measurable f) (hf : ∀ w, |f w| ≤ F) : Integrable f μ :=
  (integrable_const F).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hf w)

/-- The bad event need not be Borel. A measurable hull preserves its
outer probability, and the observable itself must be measurable. -/
theorem split (μ : Measure W) [IsProbabilityMeasure μ] {f : W → ℝ}
    (hm : Measurable f) (hp : ∀ w, 0 ≤ f w) (hf : ∀ w, f w ≤ F)
    {ε : ℝ} (he : 0 ≤ ε) (A : Set W) (ha : ∀ w ∉ A, f w ≤ ε) :
    (∫ w, f w ∂μ) ≤ ε + μ.real A * F := by
  have hi := integrable_of_bound μ hm (F := F)
    (fun w => by simpa only [abs_of_nonneg (hp w)] using hf w)
  let B := toMeasurable μ A
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hx := (integrable_const (μ := μ) F).indicator hb
  calc
    _ ≤ ∫ w, ε + B.indicator (fun _ => F) w ∂μ := by
      refine integral_mono hi ((integrable_const ε).add hx) ?_
      intro w
      by_cases hw : w ∈ B
      · simpa only [indicator_of_mem hw] using (hf w).trans (le_add_of_nonneg_left he)
      · simp only [indicator_of_notMem hw,add_zero]
        exact ha w (fun h => hw (subset_toMeasurable μ A h))
    _ = _ := by
      rw [integral_add (integrable_const ε) hx,integral_const,probReal_univ,one_smul,
        integral_indicator hb,setIntegral_const,smul_eq_mul]
      simp only [B,measureReal_def,measure_toMeasurable]

theorem mean {μ : ℕ → Measure W} [∀ d, IsProbabilityMeasure (μ d)] {f : ℕ → W → ℝ}
    (hm : ∀ d, Measurable (f d)) (hp : ∀ d w, 0 ≤ f d w) (hf : ∀ d w, f d w ≤ F)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun d => (μ d).real {w | ε ≤ f d w}) atTop (𝓝 0)) :
    Tendsto (fun d => ∫ w, f d w ∂μ d) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hl := (h _ he).mul_const F
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_lt_const he] with d hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (hp d))]
  have hh := split (μ d) (hm d) (hp d) (hf d) he.le {w | ε/2 ≤ f d w}
    (fun w hw => (not_le.mp hw).le)
  exact hh.trans_lt ((add_lt_add_right hd (ε/2)).trans_eq (add_halves ε))

#print axioms prior_bound
#print axioms integrable_of_bound
#print axioms split
#print axioms mean
end SixBirdsBH.Replica.Gravitational.RecordKernel
