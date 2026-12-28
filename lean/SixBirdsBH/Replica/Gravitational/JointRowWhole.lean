import SixBirdsBH.Replica.Gravitational.JointRowContraction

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

variable {C : Type*}
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : Matrix (Full A R v) (Full A R u) ℂ)
  (P : Matrix (Full A R v) (Full A R w) ℂ)

def whole (V : Frames (Full A R)) :=
  ∑ i, Complex.normSq (block Q V (.inl j) i)
def loss (V : Frames (Full A R)) :=
  ∑ i : A u, Complex.normSq (block Q V (.inl j) (.inl i))
def gram (M : Matrix I J ℂ) := M * Mᴴ

theorem split (V : Frames (Full A R)) :
    whole j Q V = loss j Q V + total j Q V := Fintype.sum_sum_type _

theorem whole_cont : Continuous (whole j Q) := by
  apply continuous_finset_sum
  intro i _
  unfold block
  fun_prop

theorem loss_cont : Continuous (loss j Q) := by
  apply continuous_finset_sum
  intro i _
  unfold block
  fun_prop

omit [Fintype I] in
theorem mass_diag (M : Matrix I J ℂ) (i : I) :
    ((∑ k, Complex.normSq (M i k) : ℝ) : ℂ) = gram M i i := by
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_sum]

theorem gram_id (M : Matrix I J ℂ) (V : U I) (W : U J) :
    gram (V.val * M * W.valᴴ) = V.val * gram M * V.valᴴ := by
  have hw : W.valᴴ * W.val = 1 := W.property.1
  simp only [gram,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc W.valᴴ,hw,Matrix.one_mul]

theorem whole_cast (V : Frames (Full A R)) :
    (whole j Q V : ℂ) = ((V v).val * gram Q * (V v).valᴴ) (.inl j) (.inl j) := by
  rw [whole,mass_diag,block,gram_id]

#print axioms split
#print axioms whole_cont
#print axioms loss_cont
#print axioms mass_diag
#print axioms gram_id
#print axioms whole_cast
end SixBirdsBH.Replica.Gravitational.Joint
