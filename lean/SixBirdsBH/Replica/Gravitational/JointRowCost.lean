import SixBirdsBH.Replica.Gravitational.JointRowLoss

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

variable {K : Type*} [Fintype K] [DecidableEq K] {M D : ℝ}
variable {Q : ∀ u, Matrix I (E u) ℂ}

theorem mass_columns (X : Matrix I J ℂ) :
    mass X = ∑ k, power (fun i => X i k) := by
  unfold mass
  simp only [Matrix.trace,diag_apply,Complex.re_sum,power]
  rw [Finset.sum_comm (f := fun k i => Complex.normSq (X i k))]
  exact Finset.sum_congr rfl fun i _ => by rw [←mass_diag X i,Complex.ofReal_re]

omit [DecidableEq I] in
theorem cross_cost (X : Matrix I J ℂ) (Y : Matrix I K ℂ) :
    cross X Y = ∑ k, power (Yᴴ *ᵥ (fun i => X i k)) := by
  have he : cross X Y = mass (Yᴴ * X) := by
    unfold cross gram mass
    rw [gram,conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc (X * Xᴴ),
      Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [he,mass_columns];rfl

omit [DecidableEq I] in
theorem cross_nn (X : Matrix I J ℂ) (Y : Matrix I K ℂ) : 0 ≤ cross X Y := by
  rw [cross_cost]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

def budget (Q : ∀ u, Matrix I (E u) ℂ) (M : ℝ) :=
  ∀ x : I → ℂ, ∑ u, power ((Q u)ᴴ *ᵥ x) ≤ M * power x

theorem cross_budget (hQ : budget Q M) (X : Matrix I J ℂ) :
    ∑ u, cross X (Q u) ≤ M * mass X := by
  simp_rw [cross_cost]
  rw [Finset.sum_comm,mass_columns,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hQ _

#print axioms mass_columns
#print axioms cross_cost
#print axioms cross_nn
#print axioms cross_budget
end SixBirdsBH.Replica.Gravitational.Joint
