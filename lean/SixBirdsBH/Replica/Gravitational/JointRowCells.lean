import SixBirdsBH.Replica.Gravitational.JointRowFullBudget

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

abbrev Slot (p : Σ u, E u) (u : C) := {i : E u // Sigma.mk u i = p}
abbrev Others (p : Σ u, E u) (u : C) := {i : E u // Sigma.mk u i ≠ p}

def identify (p : Σ u, E u) (u : C) : Full (Slot p) (Others p) u ≃ E u :=
  Equiv.sumCompl (fun i : E u => Sigma.mk u i = p)

def chosen (j : E v) : Slot ⟨v,j⟩ v := ⟨j,rfl⟩

omit [Fintype C] [∀ u, Fintype (E u)] in
theorem slot_single (j : E v) : Subsingleton (Slot ⟨v,j⟩ v) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  exact eq_of_heq (Sigma.mk.inj (a.property.trans b.property.symm)).2

omit [Fintype C] [∀ u, Fintype (E u)] in
theorem slot_empty (j : E v) (hu : u ≠ v) : IsEmpty (Slot ⟨v,j⟩ u) :=
  ⟨fun a => hu (congrArg Sigma.fst a.property)⟩

omit [Fintype C] in
theorem slot_size (j : E v) (u : C) :
    size (Slot ⟨v,j⟩ u) = if u = v then 1 else 0 := by
  by_cases hu : u = v
  · subst u
    letI : Unique (Slot ⟨v,j⟩ v) :=
      ⟨⟨chosen j⟩,fun i => (slot_single j).allEq i (chosen j)⟩
    simp [size]
  · haveI := slot_empty j hu
    simp [hu,size]

/-- Joint partition given by actual nonuniform block fibres. No bound
from a postulated subblock, conditional distribution or covariance. -/
structure Core (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ) (D M : ℝ) : Prop where
  self_adjoint : Q.IsHermitian
  dimension : ∑ u, size (E u) = D
  positive : 0 < D
  norm : ‖Q‖^2 ≤ M
  center : ∀ v, (rows Q v v).trace = 0
  /-- Index diagonal subtractions only by occupied middle cells. -/
  masses : ∀ v, E v → ∀ u, mass (rows Q v u) =
    (size (E v)*size (E u) - (if u=v then 1 else 0))/D

theorem Core.split (h : Core Q D M) (j : E v) :
    Calibrated (chosen j) (rename (identify ⟨v,j⟩) (rows Q v)) D M := by
  refine ⟨slot_single j, fun _ => slot_empty j, ?_,h.positive,
    le_trans (sq_nonneg _) h.norm, budget_change _ (budget_rows h.norm v),?_,?_⟩
  · simp_rw [size_move (identify ⟨v,j⟩)]
    exact h.dimension
  · rw [rename,trace_move,h.center]
  · intro u
    rw [mass,gram_move,trace_move,←mass,h.masses v j u,slot_size]
    simp_rw [size_move (identify ⟨v,j⟩)]

#print axioms Slot
#print axioms Others
#print axioms identify
#print axioms chosen
#print axioms slot_single
#print axioms slot_empty
#print axioms slot_size
#print axioms Core.split
end SixBirdsBH.Replica.Gravitational.Joint
