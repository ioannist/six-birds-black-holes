import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

/-- Nonnegative errors. The last field measures all fixed powers on the
given law, including all correlations of the frozen source. -/
structure Small (μ : ℕ → Measure W) (f : ℕ → W → ℝ) : Prop where
  meas : ∀ d, Measurable (f d)
  nn : ∀ d w, 0 ≤ f d w
  int : ∀ d, 2 ≤ d → ∀ p : ℕ, Integrable (fun w => f d w ^ p) (μ d)
  lim : ∀ p : ℕ, 0 < p → Tendsto (fun d => ∫ w, f d w ^ p ∂μ d) atTop (𝓝 0)

variable {μ : ℕ → Measure W} {f g : ℕ → W → ℝ}

theorem under {ν : Measure W} {x y : W → ℝ} (hm : Measurable x)
    (hx : ∀ w, 0 ≤ x w) (hy : ∀ w, x w ≤ y w) (hi : Integrable y ν) :
    Integrable x ν :=
  hi.mono' hm.aestronglyMeasurable (.of_forall fun w => by
    simpa only [Real.norm_of_nonneg (hx w)] using hy w)

theorem by_majorants (hm : ∀ d, Measurable (f d)) (hn : ∀ d w, 0 ≤ f d w)
    (k : ℕ → ℕ → W → ℝ)
    (hi : ∀ d, 2 ≤ d → ∀ p w, f d w ^ p ≤ k p d w)
    (hint : ∀ d, 2 ≤ d → ∀ p, Integrable (k p d) (μ d))
    (hl : ∀ p, 0 < p → Tendsto (fun d => ∫ w, k p d w ∂μ d) atTop (𝓝 0)) :
    Small μ f := by
  have int (d) (hd : 2 ≤ d) (p : ℕ) :=
    under ((hm d).pow_const p) (fun w => pow_nonneg (hn d w) p) (hi d hd p) (hint d hd p)
  refine ⟨hm,hn,int,fun p hp => squeeze_zero_norm' ?_ (hl p hp)⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  rw [Real.norm_of_nonneg (integral_nonneg (fun w => pow_nonneg (hn d w) p))]
  exact integral_mono (int d hd p) (hint d hd p) (hi d hd p)

theorem Small.mono (hg : Small μ g) (hm : ∀ d, Measurable (f d))
    (hn : ∀ d w, 0 ≤ f d w) (h : ∀ d, 2 ≤ d → ∀ w, f d w ≤ g d w) : Small μ f :=
  by_majorants hm hn (fun p d w => g d w ^ p)
    (fun d hd p w => pow_le_pow_left₀ (hn _ _) (h d hd w) p) hg.int hg.lim

theorem Small.add (hf : Small μ f) (hg : Small μ g) : Small μ (fun d w => f d w + g d w) := by
  refine by_majorants (fun d => (hf.meas d).add (hg.meas d))
    (fun d w => add_nonneg (hf.nn d w) (hg.nn d w))
    (fun p d w => (2:ℝ)^(p-1) * (f d w ^ p + g d w ^ p))
    (fun d _ p w => add_pow_le (hf.nn d w) (hg.nn d w) p)
    (fun d hd p => ((hf.int d hd p).add (hg.int d hd p)).const_mul _) ?_
  intro p hp
  have ht := ((hf.lim p hp).add (hg.lim p hp)).const_mul ((2:ℝ)^(p-1))
  rw [add_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  rw [integral_const_mul,integral_add (hf.int d hd p) (hg.int d hd p)]

theorem Small.scale (hf : Small μ f) {c : ℝ} (hc : 0 ≤ c) :
    Small μ (fun d w => c * f d w) := by
  refine by_majorants (fun d => (hf.meas d).const_mul _)
    (fun d w => mul_nonneg hc (hf.nn d w)) (fun p d w => c^p * f d w ^ p)
    (fun d _ p w => (mul_pow _ _ _).le) (fun d hd p => (hf.int d hd p).const_mul _) ?_
  intro p hp
  simp_rw [integral_const_mul]
  simpa only [mul_zero] using (hf.lim p hp).const_mul (c^p)

theorem Small.deterministic [∀ d, IsProbabilityMeasure (μ d)] {x : ℕ → ℝ}
    (hn : ∀ d, 0 ≤ x d) (hl : Tendsto x atTop (𝓝 0)) :
    Small μ (fun d _ => x d) := by
  refine ⟨fun _ => measurable_const,fun d _ => hn d,fun _ _ _ => integrable_const _,?_⟩
  intro p hp
  simpa [hp.ne'] using hl.pow p

#print axioms by_majorants
#print axioms Small.mono
#print axioms Small.add
#print axioms Small.scale
#print axioms Small.deterministic
end SixBirdsBH.Replica.Gravitational.SourceLimit
