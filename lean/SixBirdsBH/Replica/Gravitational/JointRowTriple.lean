import SixBirdsBH.Replica.Gravitational.JointRowScale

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

def weightMean (v u w : C) :=
  (∑ j, ∑ i, ∑ k, F v j u w i k) /
    (size (E u)*size (E v)*size (E w))

def gamma (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D : ℝ) :=
  ∑ v, ∑ u, ∑ w, if u ≠ v ∧ w ≠ v ∧ u ≠ w then
    weightMean F v u w * cumulant Q D v u w / (size (E v)+1) else 0

omit [Fintype C] [∀ u, DecidableEq (E u)] in
theorem triple (v u w : C) :
    (∑ j, principal (F v j) Q D v u w) =
      if u ≠ v ∧ w ≠ v ∧ u ≠ w then
        weightMean F v u w * cumulant Q D v u w / (size (E v)+1) else 0 := by
  by_cases hd : u ≠ v ∧ w ≠ v ∧ u ≠ w
  · simp only [principal, if_pos hd,←Finset.sum_mul,←Finset.sum_div,weightMean]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · simp [principal,hd]

omit [∀ u, DecidableEq (E u)] in
theorem gamma_eq :
    gamma F Q D = ∑ v, ∑ j, ∑ u, ∑ w, principal (F v j) Q D v u w := by
  unfold gamma
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm (f := fun j u => ∑ w, principal (F v j) Q D v u w)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (f := fun j w => principal (F v j) Q D v u w)]
  simp_rw [triple]

#print axioms weightMean
#print axioms gamma
#print axioms triple
#print axioms gamma_eq
end SixBirdsBH.Replica.Gravitational.Joint
