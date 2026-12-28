import SixBirdsBH.Replica.Gravitational.JointRowRelabel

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

variable (f : ∀ u, A u ≃ E u)

def transport : Frames E ≃ᵐ Frames A where
  toFun V i := labelU (f i) (V i)
  invFun W i := labelU (f i).symm (W i)
  left_inv V := funext fun i => label_left (f i) (V i)
  right_inv W := funext fun i => label_left (f i).symm (W i)
  measurable_toFun := measurable_pi_lambda _ fun i =>
    (cont_label (f i)).measurable.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i =>
    (cont_label (f i).symm).measurable.comp (measurable_pi_apply i)

theorem transport_preserves :
    MeasurePreserving (transport f) (joint E) (joint A) :=
  measurePreserving_pi (fun _ => frameHaar) (fun _ => frameHaar)
    (f := fun i => labelU (f i)) fun i => label_preserves (f i)

/-- The change of coordinates can depend on the deterministic choice of
slot. Every integral comes from the same labelled law. -/
theorem move_joint (g : Frames A → ℝ) :
    (∫ V, g (transport f V) ∂joint E) = ∫ V, g V ∂joint A :=
  (transport_preserves f).integral_comp' g

def rename (Q : ∀ u, Matrix (E v) (E u) ℂ) (u : C) :=
  (Q u).submatrix (f v) (f u)

omit [DecidableEq I] [DecidableEq J] in
theorem trace_move (W : Matrix I I ℂ) (e : J ≃ I) :
    (W.submatrix e e).trace = W.trace :=
  e.sum_comp fun i => W i i

omit [Fintype C] [∀ u, DecidableEq (E u)] [∀ u, DecidableEq (A u)] in
theorem gram_move (Q : ∀ u, Matrix (E v) (E u) ℂ) (u : C) :
    gram (rename f Q u) = (gram (Q u)).submatrix (f v) (f v) := by
  rw [gram,rename,conjTranspose_submatrix,submatrix_mul_equiv,gram]

omit [Fintype C] [∀ u, DecidableEq (E u)] [∀ u, DecidableEq (A u)] in
theorem cross_move (Q : ∀ u, Matrix (E v) (E u) ℂ) (u w : C) :
    cross (rename f Q u) (rename f Q w) = cross (Q u) (Q w) := by
  rw [cross,gram_move,gram_move,submatrix_mul_equiv,trace_move,cross]

include f in
omit [Fintype C] [∀ u, DecidableEq (E u)] [∀ u, DecidableEq (A u)] in
theorem size_move (u : C) : size (A u) = size (E u) := by
  unfold size
  rw [Fintype.card_congr (f u)]

#print axioms transport
#print axioms transport_preserves
#print axioms move_joint
#print axioms rename
#print axioms trace_move
#print axioms gram_move
#print axioms cross_move
#print axioms size_move
end SixBirdsBH.Replica.Gravitational.Joint
