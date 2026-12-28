import SixBirdsBH.Replica.Gravitational.SourceLimitMoments

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {μ : ℕ → Measure W} {f g : ℕ → W → ℝ}

theorem Small.power (hf : Small μ f) {p : ℕ} (hp : 0 < p) :
    Small μ (fun d w => f d w ^ p) := by
  refine ⟨fun d => (hf.meas d).pow_const _,fun d w => pow_nonneg (hf.nn d w) _,?_,?_⟩
  · intro d hd k
    simp_rw [← pow_mul]
    exact hf.int d hd _
  · intro k hk
    simp_rw [← pow_mul]
    exact hf.lim _ (Nat.mul_pos hp hk)

theorem Small.mul (hf : Small μ f) (hg : Small μ g) :
    Small μ (fun d w => f d w * g d w) := by
  refine ((hf.power (by decide : 0 < 2)).add (hg.power (by decide : 0 < 2))).mono
    (fun d => (hf.meas d).mul (hg.meas d)) (fun d w => mul_nonneg (hf.nn d w) (hg.nn d w)) ?_
  intro d hd w
  nlinarith [sq_nonneg (f d w - g d w),sq_nonneg (f d w + g d w)]

theorem Small.fst (hf : Small μ f) {V : Type*} [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] :
    Small (fun d => (μ d).prod ν) (fun d w => f d w.1) := by
  have hp (d) := measurePreserving_fst (μ := μ d) (ν := ν)
  refine ⟨fun d => (hf.meas d).comp measurable_fst,fun d w => hf.nn d w.1,
    fun d hd p => (hp d).integrable_comp_of_integrable (hf.int d hd p),fun p h => ?_⟩
  refine (hf.lim p h).congr (fun d => ?_)
  conv_lhs => rw [← (hp d).map_eq]
  exact integral_map (hp d).measurable.aemeasurable
    (f := fun w => f d w ^ p) ((hf.meas d).pow_const p).aestronglyMeasurable

theorem Small.bound [∀ d, IsProbabilityMeasure (μ d)] (hf : Small μ f) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d, (∫ w, f d w ^ p ∂μ d) ≤ B := by
  by_cases hp : p = 0
  · exact ⟨1,zero_le_one,by simp [hp]⟩
  obtain ⟨B,hB⟩ := (hf.lim p (Nat.pos_of_ne_zero hp)).bddAbove_range
  exact ⟨max 0 B,le_max_left _ _,fun d => (hB ⟨d,rfl⟩).trans (le_max_right _ _)⟩

/-- A nonnegative price bounded by a fixed constant plus an error
vanishing in all fixed moments. It can multiply an error repeatedly. -/
structure Price (μ : ℕ → Measure W) (f : ℕ → W → ℝ) : Prop where
  meas : ∀ d, Measurable (f d)
  nn : ∀ d w, 0 ≤ f d w
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∃ g, Small μ g ∧ ∀ d, 2 ≤ d → ∀ w, f d w ≤ K + g d w

theorem Price.times (hg : Price μ g) (hf : Small μ f) : Small μ (fun d w => g d w * f d w) := by
  obtain ⟨K,hK,s,hs,h⟩ := hg.bound
  refine ((hf.scale hK).add (hs.mul hf)).mono (fun d => (hg.meas d).mul (hf.meas d))
    (fun d w => mul_nonneg (hg.nn d w) (hf.nn d w)) (fun d hd w => ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h d hd w) (hf.nn d w)

theorem Price.mono (hg : Price μ g) (hm : ∀ d, Measurable (f d))
    (hn : ∀ d w, 0 ≤ f d w) (h : ∀ d, 2 ≤ d → ∀ w, f d w ≤ g d w) : Price μ f := by
  obtain ⟨K,hK,s,hs,hh⟩ := hg.bound
  exact ⟨hm,hn,K,hK,s,hs,fun d hd w => (h d hd w).trans (hh d hd w)⟩

theorem Price.add (hf : Price μ f) (hg : Price μ g) : Price μ (fun d w => f d w + g d w) := by
  obtain ⟨K,hK,s,hs,hh⟩ := hf.bound
  obtain ⟨L,hL,t,ht,hu⟩ := hg.bound
  refine ⟨fun d => (hf.meas d).add (hg.meas d),fun d w => add_nonneg (hf.nn d w) (hg.nn d w),
    K+L,add_nonneg hK hL,_,hs.add ht,fun d hd w => ?_⟩
  exact (add_le_add (hh d hd w) (hu d hd w)).trans_eq (by ring)

theorem Price.mul (hf : Price μ f) (hg : Price μ g) : Price μ (fun d w => f d w * g d w) := by
  obtain ⟨K,hK,s,hs,hh⟩ := hf.bound
  obtain ⟨L,hL,t,ht,hu⟩ := hg.bound
  refine ⟨fun d => (hf.meas d).mul (hg.meas d),fun d w => mul_nonneg (hf.nn d w) (hg.nn d w),
    K*L,mul_nonneg hK hL,_,(ht.scale hK).add (hg.times hs),fun d hd w => ?_⟩
  have ha := mul_le_mul_of_nonneg_right (hh d hd w) (hg.nn d w)
  have hb := mul_le_mul_of_nonneg_left (hu d hd w) hK
  nlinarith only [ha,hb]

theorem Price.const [∀ d, IsProbabilityMeasure (μ d)] (hK : 0 ≤ K) :
    Price μ (fun _ _ => K) :=
  ⟨fun _ => measurable_const,fun _ _ => hK,K,hK,_,Small.deterministic
    (x := fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds,by simp⟩

theorem Price.power [∀ d, IsProbabilityMeasure (μ d)] (hf : Price μ f) (p : ℕ) :
    Price μ (fun d w => f d w ^ p) := by
  induction p with
  | zero => simp only [pow_zero]; exact Price.const zero_le_one
  | succ p ih => simp only [pow_succ]; exact ih.mul hf

theorem Price.integral [∀ d, IsProbabilityMeasure (μ d)] (hf : Price μ f) :
    (∀ d, 2 ≤ d → Integrable (f d) (μ d)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ d, 2 ≤ d → (∫ w, f d w ∂μ d) ≤ B := by
  obtain ⟨K,hK,s,hs,hh⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hs.bound 1
  simp only [pow_one] at hb
  have hi (d) (hd : 2 ≤ d) : Integrable (s d) (μ d) := by simpa using hs.int d hd 1
  have hu (d) (hd : 2 ≤ d) := under (hf.meas d) (hf.nn d) (hh d hd)
    ((integrable_const K).add (hi d hd))
  refine ⟨hu,K+B,add_nonneg hK hB,fun d hd => ?_⟩
  refine (integral_mono (hu d hd) ((integrable_const K).add (hi d hd)) (hh d hd)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const K) (hi d hd)]
  simpa using add_le_add (le_refl K) (hb d)

#print axioms Small.power
#print axioms Small.mul
#print axioms Small.fst
#print axioms Small.bound
#print axioms Price.times
#print axioms Price.mono
#print axioms Price.add
#print axioms Price.mul
#print axioms Price.const
#print axioms Price.power
#print axioms Price.integral
end SixBirdsBH.Replica.Gravitational.SourceLimit
