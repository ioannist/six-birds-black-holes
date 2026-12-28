import SixBirdsBH.Replica.Gravitational.WallFeatureSpace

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

def sampleVector (hl : 0 < lam) (h₀ : 0 < b₀) (a : I → ℝ × ℝ) (i : I) :=
  transferVector hl h₀ (a i).1 (a i).2

def sampleVariance (hl : 0 < lam) (h₀ : 0 < b₀) (a : I → ℝ × ℝ) (i : I) : ℝ≥0 :=
  ⟨‖sampleVector hl h₀ a i‖ ^ 2,sq_nonneg _⟩

def sampleField (hl : 0 < lam) (h₀ : 0 < b₀) (a : I → ℝ × ℝ) :=
  draw (sampleVector hl h₀ a)

omit [Fintype I] [DecidableEq I] in
theorem sample_variance_price (a : I → ℝ × ℝ) (i : I) :
    (sampleVariance hl h₀ a i : ℝ) ≤ varianceBill hl b₀ := transfer_sq hl h₀ _ _

omit [Fintype I] [DecidableEq I] in
theorem sample_gram (a : I → ℝ × ℝ)
    (ha : ∀ i, |(a i).1| ≤ chamber lam ∧ |(a i).2| ≤ chamber lam) (i j : I) :
    inner ℝ (sampleVector hl h₀ a i) (sampleVector hl h₀ a j) =
      ∫ p, rawProbe lam (a i).1 (a i).2 p * rawProbe lam (a j).1 (a j).2 p
        ∂channelLaw lam b₀ := by
  rw [sampleVector,sampleVector,transfer_inner]
  apply integral_congr_ae
  have hh : ∀ᵐ p ∂(channelLaw lam b₀), p.1 ∈ Icc b₀ (lengthCap lam b₀) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hh] with p hp
  rw [probe_exact hl hp.1 (ha i).1 (ha i).2,probe_exact hl hp.1 (ha j).1 (ha j).2]

omit [Fintype I] [DecidableEq I] in
theorem sample_gram_meas {a : W → I → ℝ × ℝ} (ha : Measurable a) (i j : I) :
    Measurable fun w => inner ℝ (sampleVector hl h₀ (a w) i) (sampleVector hl h₀ (a w) j) := by
  letI : SFinite (channelLaw lam b₀) := by unfold channelLaw; infer_instance
  have he (k : I) : Measurable (fun p : W × Channel =>
      probe lam b₀ (a p.1 k).1 (a p.1 k).2 p.2) := by
    have hu : Measurable (fun p : W × Channel => a p.1 k) :=
      ((measurable_pi_apply k).comp ha).comp measurable_fst
    exact probe_meas hl h₀ hu.fst hu.snd measurable_snd
  have ht := ((he i).mul (he j)).stronglyMeasurable.integral_prod_right'
    (ν := channelLaw lam b₀)
  simp only [sampleVector,transfer_inner]
  exact ht.measurable

#print axioms sampleVector
#print axioms sampleVariance
#print axioms sampleField
#print axioms sample_variance_price
#print axioms sample_gram
#print axioms sample_gram_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
