import SixBirdsBH.Replica.Gravitational.WallGaussianTwo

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

def oneCost (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (u v : C) (i : E u) (j : E v) (s : W × Frames E) :=
  (P u v i j * (A u v i j).factor s.1) * intensity Q i j s.2

omit [DecidableEq C] in
theorem one_integrable (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (u v : C) (i : E u) (j : E v) :
    Integrable (oneCost A P Q u v i j) (μ.prod (joint E)) := by
  have ht : Integrable (intensity Q i j) (joint E) :=
    (intensity_cont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ((A u v i j).spec.single_mean.1.const_mul (P u v i j)).mul_prod ht

include hq hz in
theorem one_average (u v : C) (i : E u) (j : E v) :
    (∫ s, oneCost A P Q u v i j s ∂μ.prod (joint E)) =
      P u v i j * (∫ t, (A u v i j).factor t ∂μ) * (1/D) := by
  unfold oneCost
  rw [integral_prod_mul (fun t => P u v i j * (A u v i j).factor t)
      (intensity Q i j),integral_const_mul]
  by_cases hh : Sigma.mk u i = Sigma.mk v j
  · have h : u = v := congrArg Sigma.fst hh
    subst u
    have hij := heq_iff_eq.mp (Sigma.mk.inj hh).2
    subst i
    rw [hz,zero_mul,zero_mul,zero_mul]
  · rw [hq.off_mean j i hh]

include hq hz hP in
theorem one_bound (u v : C) (i : E u) (j : E v) :
    |(∫ s, oneCost A P Q u v i j s ∂μ.prod (joint E)) -
      P u v i j * (1+2*(A u v i j).wind) * (1/D)| ≤ B*(100*r^2)*(1/D) := by
  rw [one_average hq A P hz,←sub_mul,←mul_sub,abs_mul,abs_mul,
      abs_of_nonneg (one_div_nonneg.mpr hq.positive.le)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hP _ _ _ _)
    (A u v i j).spec.single_mean.2 (abs_nonneg _) ((abs_nonneg _).trans (hP u v i j)))
      (one_div_nonneg.mpr hq.positive.le)

#print axioms oneCost
#print axioms one_integrable
#print axioms one_average
#print axioms one_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
