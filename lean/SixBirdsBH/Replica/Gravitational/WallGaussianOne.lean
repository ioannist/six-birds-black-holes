import SixBirdsBH.Replica.Gravitational.WallGaussianFirst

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

open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {r : ℝ}

variable (A : Panel E μ D r) (P : ∀ u v, E u → E v → ℝ)
  (hP : ∀ u v i j, |P u v i j| ≤ B)
  (hz : ∀ v j, P v v j j = 0)

def oneGrid (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (s : W × Frames E) :=
  ∑ u, ∑ v, ∑ i, ∑ j, oneCost A P Q u v i j s
def oneAffine := ∑ u, ∑ v, ∑ i, ∑ j, P u v i j * (1+2*(A u v i j).wind) * (1/D)

omit [DecidableEq C] in
theorem one_integral (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    Integrable (oneGrid A P Q) (μ.prod (joint E)) ∧
    (∫ s, oneGrid A P Q s / D ∂μ.prod (joint E)) =
      (∑ u, ∑ v, ∑ i, ∑ j, (∫ s, oneCost A P Q u v i j s ∂μ.prod (joint E))) / D := by
  unfold oneGrid
  constructor
  · iterate 4
      refine integrable_finset_sum _ (fun _ _ => ?_)
    apply one_integrable
  · rw [integral_div]
    refine congrArg (· / D) ?_
    iterate 3
      rw [integral_finset_sum _ (by
        intro _ _
        repeat' first | apply one_integrable | refine integrable_finset_sum _ (fun _ _ => ?_))]
      refine Finset.sum_congr rfl fun _ _ => ?_
    exact integral_finset_sum _ (fun _ _ => one_integrable _ _ _ _ _ _ _)

include hq hP hz in
theorem field_once :
    |(∫ s, oneGrid A P Q s / D ∂μ.prod (joint E)) - oneAffine A P / D| ≤ B*(100*r^2) := by
  have hd := hq.positive
  rw [(one_integral A P Q).2,oneAffine,←sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u, ∑ v, ∑ _i : E u, ∑ _j : E v, B*(100*r^2)*(1/D) := by
      iterate 4
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      exact one_bound hq A P hP hz _ _ _ _
    _ = _ := by
      have hh := hq.dimension
      unfold size at hh
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
        ← Finset.sum_mul,hh]
      field_simp

#print axioms oneGrid
#print axioms oneAffine
#print axioms one_integral
#print axioms field_once
end SixBirdsBH.Replica.Gravitational.WallInverse
