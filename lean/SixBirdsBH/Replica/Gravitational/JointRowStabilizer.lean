import SixBirdsBH.Replica.Gravitational.JointRowMoments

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

def spin (J : Type*) [Fintype J] [DecidableEq J] (W : U I) : U (J ⊕ I) := by
  refine ⟨fromBlocks 1 0 0 W.valᴴ, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,fromBlocks_conjTranspose,
    fromBlocks_multiply]
  have hw : W.valᴴ * W.val = 1 := W.property.1
  simp [hw,fromBlocks_one]

theorem spin_id : spin J (1 : U I) = 1 := by
  apply Subtype.ext
  change fromBlocks (1 : Matrix J J ℂ) 0 0 (1 : Matrix I I ℂ)ᴴ = 1
  rw [conjTranspose_one,fromBlocks_one]

theorem fixes (W : U I) (j : J) (V : U (J ⊕ I)) (k : J ⊕ I) :
    (spin J W * V).val (.inl j) k = V.val (.inl j) k := by
  change (fromBlocks (1 : Matrix J J ℂ) 0 0 W.valᴴ * V.val) (.inl j) k = _
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem rotates {K : Type*} (W : U I) (M : Matrix K (J ⊕ I) ℂ) (j : K) (i : I) :
    (M * (spin J W).valᴴ) j (.inr i) = ∑ k, M j (.inr k) * W.val k i := by
  change (M * (fromBlocks (1 : Matrix J J ℂ) 0 0 W.valᴴ)ᴴ) j (.inr i) = _
  rw [fromBlocks_conjTranspose,conjTranspose_conjTranspose]
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

#print axioms spin
#print axioms spin_id
#print axioms fixes
#print axioms rotates
end SixBirdsBH.Replica.Gravitational.Joint
