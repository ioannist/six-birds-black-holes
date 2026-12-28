import SixBirdsBH.Replica.Gravitational.JointRowSubset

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

variable (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ)
variable {M D : ℝ}

variable (F : ∀ u w, R u → R w → ℝ)
variable {r b : ℝ}

def tagged (D : ℝ) (u w : C) := ∑ i, ∑ k, F u w i k *
  ((∫ V, entry j (Q u) i V * entry j (Q w) k V ∂joint (Full A R)) - 1/D^2)

theorem weight_bound (f : I → J → ℝ) (hf : ∀ i k, |f i k| ≤ r)
    (hr : 0 ≤ r) (c : ℝ) (hc : 0 ≤ c) (hs : size I * size J ≤ c) (x : ℝ) :
    |∑ i, ∑ k, f i k * (x/c)| ≤ r*|x| := by
  by_cases he : c = 0
  · simpa [he] using mul_nonneg hr (abs_nonneg x)
  have hp := lt_of_le_of_ne hc (Ne.symm he)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k _ => show |f i k * (x/c)| ≤ r * |x/c| from ?_)))).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf i k) (abs_nonneg _)
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,abs_div,abs_of_pos hp]
    unfold size at hs
    rw [←mul_assoc,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hs (mul_nonneg hr (abs_nonneg x))).trans_eq (by ring)

#print axioms tagged
#print axioms weight_bound
end SixBirdsBH.Replica.Gravitational.Joint
