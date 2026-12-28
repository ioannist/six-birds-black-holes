import SixBirdsBH.Replica.Gravitational.JointRowSum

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

def cumulant (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D : ℝ) (v u w : C) :=
  cross (rows Q v u) (rows Q v w) - size (E u)*size (E v)*size (E w)/D^2

def principal (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D : ℝ) (v u w : C) :=
  if u ≠ v ∧ w ≠ v ∧ u ≠ w then
    ((∑ i, ∑ k, F u w i k) / (size (E u)*size (E w))) *
    (cumulant Q D v u w / (size (E v)*(size (E v)+1)))
  else 0

omit [Fintype C] in
theorem principal_move (u w : C) :
    principal F Q D v u w =
      retained (rename (identify ⟨v,j⟩) (rows Q v)) (cut j F) D u w := by
  by_cases hd : u ≠ v ∧ w ≠ v ∧ u ≠ w
  · have hs := trim_pair j F u w (by
      rintro i k (hi|hk)
      · exact (hd.1 (congrArg Sigma.fst hi)).elim
      · exact (hd.2.1 (congrArg Sigma.fst hk)).elim)
    simp only [principal,hd,ite_true,retained,connected,cumulant,cross_move,cut,hs,
      size_move (identify ⟨v,j⟩)]
  · simp only [principal,retained,if_neg hd]

theorem Core.pay (h : Core Q D M)
    (hz : ∀ u w i k, Sigma.mk u i = Sigma.mk v j ∨ Sigma.mk w k = Sigma.mk v j →
       F u w i k = 0)
    {r b : ℝ} (hs : Small v (cut j F) r b) :
    ∑ u, ∑ w, |correction j F Q D u w - principal F Q D v u w| ≤
      6 * (1+M) * r / D + 4*(1+M)*b / size (E v) := by
  have hh := (h.split j).bill hs
  rw [size_move (identify ⟨v,j⟩)] at hh
  simp_rw [h.trim_correction j F _ _ (hz _ _),principal_move j F]
  exact hh

#print axioms cumulant
#print axioms principal
#print axioms principal_move
#print axioms Core.pay
end SixBirdsBH.Replica.Gravitational.Joint
