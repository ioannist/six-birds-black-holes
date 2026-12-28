import SixBirdsBH.Replica.Gravitational.JointRowLabelled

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

variable (j : E v) (F : ∀ u w, E u → E w → ℝ)

omit [Fintype C] in
theorem trim (f : E u → ℝ) (hz : ∀ i, Sigma.mk u i = Sigma.mk v j → f i = 0) :
    ∑ i, f i = ∑ i : Others ⟨v,j⟩ u, f i.val := by
  rw [←(identify ⟨v,j⟩ u).sum_comp f,Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun i _ => hz i.val i.property),zero_add]
  rfl

omit [Fintype C] in
theorem trim_pair (u w : C) (h : ∀ i k, Sigma.mk u i = Sigma.mk v j ∨
    Sigma.mk w k = Sigma.mk v j → F u w i k = 0) :
    ∑ i, ∑ k, F u w i k =
      ∑ i : Others ⟨v,j⟩ u, ∑ k : Others ⟨v,j⟩ w, F u w i.val k.val := by
  rw [trim j (fun i => ∑ k, F u w i k) (fun i hi =>
    Finset.sum_eq_zero fun k _ => h i k (.inl hi))]
  exact Finset.sum_congr rfl fun i _ =>
    trim j (F u w i.val) fun k hk => h i.val k (.inr hk)

def cut (u w : C) (i : Others ⟨v,j⟩ u) (k : Others ⟨v,j⟩ w) := F u w i.val k.val

/-- Pair-subtracted two-jump intensity on the original labels. -/
def correction (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D : ℝ) (u w : C) :=
  ∑ i, ∑ k, F u w i k *
    ((∫ V, intensity Q i j V * intensity Q j k V ∂joint E) - 1/D^2)

theorem Core.trim_correction (h : Core Q D M) (u w : C)
    (hz : ∀ i k, Sigma.mk u i = Sigma.mk v j ∨ Sigma.mk w k = Sigma.mk v j →
       F u w i k = 0) :
    correction j F Q D u w = tagged (chosen j)
      (rename (identify ⟨v,j⟩) (rows Q v)) (cut j F) D u w := by
  unfold correction
  rw [trim_pair j (fun a b i k => F a b i k *
    ((∫ V, intensity Q i j V * intensity Q j k V ∂joint E) - 1/D^2)) u w
    (fun i k he => by simp only [hz i k he,zero_mul])]
  unfold tagged cut
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [h.off_pair j i k]

#print axioms trim
#print axioms trim_pair
#print axioms cut
#print axioms correction
#print axioms Core.trim_correction
end SixBirdsBH.Replica.Gravitational.Joint
