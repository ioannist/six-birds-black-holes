import SixBirdsBH.Replica.Gravitational.JointRowCells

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

def amplitude (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (V : Frames E) (v u : C) :=
  (V v).val * rows Q v u * (V u).valᴴ

def intensity (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (j : E v) (i : E u) (V : Frames E) :=
  Complex.normSq (amplitude Q V v u j i)

theorem Core.reverse (h : Core Q D M) (j : E v) (i : E u) (V : Frames E) :
    intensity Q i j V = intensity Q j i V := by
  have hh : (rows Q v u)ᴴ = rows Q u v := by
    rw [rows,conjTranspose_submatrix,h.self_adjoint.eq,rows]
  have ha : amplitude Q V u v = (amplitude Q V v u)ᴴ := by
    simp only [amplitude,conjTranspose_mul,conjTranspose_conjTranspose,hh,Matrix.mul_assoc]
  simp only [intensity,ha,conjTranspose_apply,Complex.star_def,Complex.normSq_conj]

omit [Fintype C] in
theorem move_entry (j : E v) (i : Others ⟨v,j⟩ u) (V : Frames E) :
    entry (chosen j) (rename (identify ⟨v,j⟩) (rows Q v) u) i
        (transport (identify ⟨v,j⟩) V) = intensity Q j i.val V := by
  let f := identify (Sigma.mk v j)
  change Complex.normSq (((V v).val.submatrix (f v) (f v) *
    (rows Q v u).submatrix (f v) (f u) * ((V u).val.submatrix (f u) (f u))ᴴ)
      (.inl (chosen j)) (.inr i)) = _
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

theorem Core.off_mean (h : Core Q D M) (j : E v) (i : E u)
    (hi : Sigma.mk u i ≠ Sigma.mk v j) :
    (∫ V, intensity Q i j V ∂joint E) = 1/D := by
  have hh := (h.split j).single_mean u ⟨i,hi⟩
  rw [←move_joint (identify ⟨v,j⟩)] at hh
  simp_rw [move_entry] at hh
  simp_rw [h.reverse j i]
  exact hh

theorem Core.off_pair (h : Core Q D M) (j : E v) (i : Others ⟨v,j⟩ u)
    (k : Others ⟨v,j⟩ w) :
    (∫ V, intensity Q i.val j V * intensity Q j k.val V ∂joint E) =
      let f := identify (Sigma.mk v j)
      let Y := rename f (rows Q v)
      ∫ W, entry (chosen j) (Y u) i W * entry (chosen j) (Y w) k W
        ∂joint (Full (Slot ⟨v,j⟩) (Others ⟨v,j⟩)) := by
  dsimp only
  rw [←move_joint (identify ⟨v,j⟩)]
  simp_rw [move_entry,h.reverse j i.val]

#print axioms amplitude
#print axioms intensity
#print axioms Core.reverse
#print axioms move_entry
#print axioms Core.off_mean
#print axioms Core.off_pair
end SixBirdsBH.Replica.Gravitational.Joint
