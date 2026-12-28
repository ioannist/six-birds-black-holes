import SixBirdsBH.Replica.Gravitational.JointRowDirection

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

variable (x : I → ℂ) (i j : I)

theorem one : (∫ W, beam x i W ∂frameHaar) = power x / size I := by
  obtain ⟨V,hV⟩ := direction x i
  simp_rw [hV]
  rw [integral_const_mul, integral_mul_left_eq_self (fun W : U I => Complex.normSq (W.val i i)),
    frameHaar_row_second_moment]
  unfold size;ring

theorem two (hij : i ≠ j) :
    (∫ W, beam x i W * beam x j W ∂frameHaar) =
      power x * power x / (size I * (size I + 1)) := by
  obtain ⟨V,hV⟩ := direction x i
  simp_rw [hV, mul_mul_mul_comm (power x) _ (power x)]
  rw [integral_const_mul,integral_mul_left_eq_self
    (fun W : U I => Complex.normSq (W.val i i)*Complex.normSq (W.val i j)),
    frameHaar_row_fourth_moment,if_neg hij]
  unfold size;ring

#print axioms one
#print axioms two
end SixBirdsBH.Replica.Gravitational.Joint
