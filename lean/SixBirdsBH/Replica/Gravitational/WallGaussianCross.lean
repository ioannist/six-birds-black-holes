import SixBirdsBH.Replica.Gravitational.WallGaussianAverage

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
theorem zero_middle (v : C) [IsEmpty (E v)] (u w : C) :
    cumulant Q D v u w = 0 := by
  simp [cumulant,cross,Matrix.trace,size]

include hq

theorem cross_price (v u : C) (j : E v) :
    ∑ w, |cumulant Q D v u w| ≤ (1+M) * (size (E v) * size (E u) / D) := by
  have hd := hq.positive
  have hm := (sq_nonneg _).trans hq.norm
  have hu : 0 ≤ size (E u) := by unfold size; positivity
  have hv : 0 ≤ size (E v) := by unfold size; positivity
  have hb : ∑ w, cross (rows Q v u) (rows Q v w) ≤ M * (size (E v) * size (E u) / D) := by
    refine (cross_budget (budget_rows hq.norm v) (rows Q v u)).trans
      (mul_le_mul_of_nonneg_left ?_ hm)
    rw [hq.masses v j u]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by split <;> norm_num)) hd.le
  calc
    _ ≤ ∑ w, (cross (rows Q v u) (rows Q v w) +
        size (E u)*size (E v)*size (E w)/D^2) := by
      refine Finset.sum_le_sum fun w _ => ?_
      unfold cumulant
      have hw : 0 ≤ size (E w) := by unfold size; positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (cross_nn _ _),abs_of_nonneg (by positivity :
        0 ≤ size (E u)*size (E v)*size (E w)/D^2)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hq.dimension]
      refine (add_le_add_left hb _).trans_eq ?_
      field_simp
      ring

theorem middle_price (v : C) :
    ∑ u, ∑ w, |cumulant Q D v u w| ≤ (1+M)*size (E v) := by
  cases isEmpty_or_nonempty (E v) with
  | inl he => simp [zero_middle,size]
  | inr he =>
    obtain ⟨j⟩ := he
    refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => cross_price hq v u j).trans_eq ?_
    rw [← Finset.mul_sum,←Finset.sum_div,← Finset.mul_sum,hq.dimension,
      mul_div_cancel_right₀ _ hq.positive.ne']

#print axioms zero_middle
#print axioms cross_price
#print axioms middle_price
end SixBirdsBH.Replica.Gravitational.WallInverse
