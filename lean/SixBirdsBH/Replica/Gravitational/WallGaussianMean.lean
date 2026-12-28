import SixBirdsBH.Replica.Gravitational.WallGaussianCross

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

variable {C : Type*} [Fintype C]
variable {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}
variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G F : ∀ v, E v → ∀ u w, E u → E w → ℝ}
variable (hq : Core Q D M)

omit [Fintype C] [DecidableEq C] [∀ u, DecidableEq (E u)] in
theorem mean_shift (hn : 0 ≤ B)
    (h : ∀ v j u w i k, |F v j u w i k - G v j u w i k| ≤ B) (v u w : C) :
    |weightMean F v u w - weightMean G v u w| ≤ B := by
  let N := size (E u)*size (E v)*size (E w)
  have he : 0 ≤ N := by unfold N size; positivity
  unfold weightMean
  rw [← sub_div,abs_div,abs_of_nonneg he]
  by_cases hh : N = 0
  · rw [hh,div_zero]
    exact hn
  rw [div_le_iff₀ (lt_of_le_of_ne he (Ne.symm hh))]
  simp only [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : E v, ∑ i : E u, ∑ k : E w, B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h v j u w i k)
    _ = _ := by simp [size, N]; ring

include hq in
theorem summed_middle_price (v : C) :
    ∑ u, ∑ w, |cumulant Q D v u w| / (size (E v)+1) ≤ 1+M := by
  have hn := (sq_nonneg _).trans hq.norm
  have hv : 0 ≤ size (E v) := by unfold size; positivity
  simp only [←Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact (middle_price hq v).trans (by linarith)

#print axioms mean_shift
#print axioms summed_middle_price
end SixBirdsBH.Replica.Gravitational.WallInverse
