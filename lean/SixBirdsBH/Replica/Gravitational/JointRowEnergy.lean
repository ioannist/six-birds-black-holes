import SixBirdsBH.Replica.Gravitational.JointRowCost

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

def stack (Q : ∀ u, Matrix I (E u) ℂ) : Matrix I (Σ u, E u) ℂ :=
  Matrix.of fun i p => Q p.1 i p.2

omit [DecidableEq I] in
theorem power_estimate (X : Matrix I J ℂ) (z : J → ℂ) :
    power (X *ᵥ z) ≤ ‖X‖^2 * power z := by
  let x : EuclideanSpace ℂ J := (EuclideanSpace.equiv J ℂ).symm z
  have he := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at he
  simpa [x,EuclideanSpace.equiv,power,Complex.normSq_eq_norm_sq] using he

theorem budget_stack [DecidableEq C] (hb : ‖stack Q‖ ^ 2 ≤ M) : budget Q M := by
  intro x
  have hn : 0 ≤ power x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have he := power_estimate (stack Q)ᴴ x
  rw [Matrix.l2_opNorm_conjTranspose] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right hb hn))
  unfold power
  rw [Fintype.sum_sigma]
  exact le_rfl

theorem energy (V : U I) (i : I) :
    power (fun k => V.valᴴ k i) = 1 := by
  have hh : V.val * V.valᴴ = 1 := V.property.2
  apply Complex.ofReal_injective
  simp only [power,conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
  rw [mass_diag,gram,hh,Matrix.one_apply_eq,Complex.ofReal_one]

#print axioms power_estimate
#print axioms budget_stack
#print axioms energy
end SixBirdsBH.Replica.Gravitational.Joint
