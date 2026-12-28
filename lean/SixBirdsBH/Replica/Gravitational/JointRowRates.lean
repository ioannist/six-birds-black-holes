import SixBirdsBH.Replica.Gravitational.JointRowTriple

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}

variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G : ∀ v, E v → ∀ u w, E u → E w → ℝ}

variable (F : ∀ v, E v → ∀ u w, E u → E w → ℝ)

def twice (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (V : Frames E) :=
  ∑ v, ∑ j : E v, ∑ u, ∑ w, ∑ i : E u, ∑ k : E w,
    F v j u w i k * (intensity Q i j V * intensity Q j k V)

def uncorrelated (D : ℝ) :=
  ∑ v, ∑ j, ∑ u, ∑ w, ∑ i, ∑ k, F v j u w i k * (1/D^2)

omit [Fintype C] [DecidableEq C] in
@[fun_prop] theorem intensity_cont (i : E u) (j : E v) :
    Continuous (intensity Q i j) := by
  unfold intensity amplitude
  fun_prop

variable {T : Type*} [Fintype T]
omit [DecidableEq C] in
theorem integrate (f : T → Frames E → ℝ) (hf : ∀ t, Continuous (f t)) :
    (∫ V, ∑ t, f t V ∂joint E) = ∑ t, ∫ V, f t V ∂joint E :=
  integral_finset_sum _ fun t _ =>
    (hf t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [DecidableEq C] in
theorem integrate_twice :
    (∫ V, twice F Q V ∂joint E) - uncorrelated F D =
      ∑ v, ∑ j, ∑ u, ∑ w, correction j (F v j) Q D u w := by
  unfold twice uncorrelated correction
  simp (disch := (intro t; fun_prop)) only [integrate,integral_const_mul,
      ←Finset.sum_sub_distrib,mul_sub]

#print axioms twice
#print axioms uncorrelated
#print axioms intensity_cont
#print axioms integrate
#print axioms integrate_twice
end SixBirdsBH.Replica.Gravitational.Joint
