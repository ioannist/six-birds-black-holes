import SixBirdsBH.Replica.Gravitational.WallFeatureGram

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock

open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sample_meas {a : W → I → ℝ × ℝ} (ha : Measurable a) (i : I) :
    Measurable fun p : W × (I → ℝ) => sampleField hl h₀ (a p.1) p.2 i :=
  draw_meas (fun w => sampleVector hl h₀ (a w)) (sample_gram_meas hl h₀ ha) i

omit [Fintype I] [DecidableEq I] in
theorem sample_variance_meas {a : W → I → ℝ × ℝ} (ha : Measurable a) (i : I) :
    Measurable fun w => (sampleVariance hl h₀ (a w) i : ℝ) := by
  simp only [sampleVariance,NNReal.coe_mk,← real_inner_self_eq_norm_sq]
  exact sample_gram_meas hl h₀ ha i i

theorem sample_fixed (a : I → ℝ × ℝ) (i : I) :
    Measurable fun z => sampleField hl h₀ a z i :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _

theorem sample_law (a : I → ℝ × ℝ) (c : I → ℝ) :
    (iid I).map (fun z => ∑ i, c i * sampleField hl h₀ a z i) =
      gaussianReal 0 ⟨‖∑ i, c i • sampleVector hl h₀ a i‖^2,sq_nonneg _⟩ :=
  isonormal _ _

theorem sample_marginal (a : I → ℝ × ℝ) (i : I) :
    (iid I).map (fun z => sampleField hl h₀ a z i) = gaussianReal 0 (sampleVariance hl h₀ a i) :=
  SoftClock.component _ _

#print axioms sample_meas
#print axioms sample_variance_meas
#print axioms sample_fixed
#print axioms sample_law
#print axioms sample_marginal
end SixBirdsBH.Replica.Gravitational.WallInverse
