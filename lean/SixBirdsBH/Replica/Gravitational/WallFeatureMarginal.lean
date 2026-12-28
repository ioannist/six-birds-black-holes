import SixBirdsBH.Replica.Gravitational.WallFeatureBudget
import SixBirdsBH.Replica.Gravitational.WallGaussianMarginal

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

variable {d : ℕ} {S : ℝ} {P : ℕ → ℝ → ℝ → ℝ}

variable (h : PairBudget hl b₀ P S d)

include h in
theorem PairBudget.probe_law (X : Fin d → ℝ) (a : I → ℝ × ℝ)
    (i : I) (hi : |(a i).1| ≤ chamber lam ∧ |(a i).2| ≤ chamber lam) :
    PairMarginal (iid I) d (grain d S)
      (wind lam (sourceImage lam b₀) X (a i).1 (a i).2) (P (pairHead d) (a i).1 (a i).2)
      (sampleVariance hl h₀ a i) (fun z => sampleField hl h₀ a z i) :=
  ⟨by exact_mod_cast h.dim,h.small,h.price X _ hi.1 _ hi.2,h.edit _ hi.1 _ hi.2,
    (div_le_div_of_nonneg_right (sample_variance_price hl h₀ a i) (sq_nonneg _)).trans
      h.variance,sample_fixed hl h₀ a i,sample_marginal hl h₀ a i⟩

#print axioms PairBudget.probe_law
end SixBirdsBH.Replica.Gravitational.WallInverse
