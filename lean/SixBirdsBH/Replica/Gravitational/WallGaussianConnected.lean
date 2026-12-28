import SixBirdsBH.Replica.Gravitational.WallGaussianMean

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

include hq

/-- All occupied cells at once. The price uses one power of the
resolution even when adjacent cells have very different sizes. -/
theorem connected_shift (hn : 0 ≤ B)
    (h : ∀ v j u w i k, |F v j u w i k - G v j u w i k| ≤ B) :
    |gamma F Q D - gamma G Q D| ≤ size C * (B * (1+M)) := by
  unfold gamma
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v, ∑ u, ∑ w, B * (|cumulant Q D v u w| / (size (E v)+1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      have hv : 0 ≤ size (E v) := by unfold size; positivity
      split
      · rw [← sub_div,←sub_mul,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ size (E v)+1),
          mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mean_shift hn h v u w) (by positivity)
      · rw [sub_zero,abs_zero]
        positivity
    _ ≤ ∑ _v : C, B * (1+M) := by
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (summed_middle_price hq v) hn
    _ = _ := by simp [size]

theorem uncorrelated_shift
    (h : ∀ v j u w i k, |F v j u w i k - G v j u w i k| ≤ B) :
    |uncorrelated F D / D - uncorrelated G D / D| ≤ B := by
  have hd := hq.positive
  unfold uncorrelated
  rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  simp only [←Finset.sum_sub_distrib,←sub_mul]
  calc
    _ ≤ ∑ v, ∑ _j : E v, ∑ u, ∑ w, ∑ _i : E u, ∑ _k : E w, B * (1/D^2) := by
      iterate 6
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/D^2)]
      exact mul_le_mul_of_nonneg_right (h _ _ _ _ _ _) (by positivity)
    _ = _ := by
      have hh := hq.dimension
      unfold size at hh
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
        ← Finset.sum_mul,hh]
      field_simp

#print axioms connected_shift
#print axioms uncorrelated_shift
end SixBirdsBH.Replica.Gravitational.WallInverse
