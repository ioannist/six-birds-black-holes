import SixBirdsBH.Replica.Gravitational.WallFeatureHead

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

theorem price_grain {z : ℝ} (hS : 1 ≤ S) (hz : z ≤ (d:ℝ)^(1/4:ℝ)) :
    z / (d:ℝ)^2 ≤ grain d S ^ 2 := by
  rw [grain,bohrLatentScale,mul_pow,div_pow,←rpow_mul_natCast (Nat.cast_nonneg d)]
  rw [show (1/8:ℝ)*(2:ℕ) = 1/4 by norm_num]
  exact (div_le_div_of_nonneg_right hz (sq_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS))

structure PairBudget (hl : 0 < lam) (b₀ : ℝ) (P : ℕ → ℝ → ℝ → ℝ) (S : ℝ) (d : ℕ) : Prop where
  dim : 0 < d
  small : grain d S ≤ 1
  price : ∀ X : Fin d → ℝ, ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam →
    |wind lam (sourceImage lam b₀) X x y| ≤ grain d S
  edit : ∀ x, |x| ≤ chamber lam → ∀ y, |y| ≤ chamber lam →
    |P (pairHead d) x y / (d:ℝ)^2| ≤ grain d S ^ 2
  variance : varianceBill hl b₀ / (d:ℝ)^2 ≤ grain d S ^ 2

include h₀ in
theorem pair_budget (hP : PairGrowth (chamber lam) P) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ᶠ d : ℕ in atTop, PairBudget hl b₀ P S d := by
  obtain ⟨S,hS,hs⟩ := winding_radius hl h₀
  refine ⟨S,hS,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),(grain_tends S).eventually_le_const zero_lt_one,
    hP.at_head,ht.eventually (eventually_ge_atTop (varianceBill hl b₀))] with d hd hr he hv
  refine ⟨hd,hr,hs d,?_,price_grain hS hv⟩
  intro x hx y hy
  rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact price_grain hS (he x hx y hy)

#print axioms price_grain
#print axioms PairBudget
#print axioms pair_budget
end SixBirdsBH.Replica.Gravitational.WallInverse
