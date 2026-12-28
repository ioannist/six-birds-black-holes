import SixBirdsBH.Closure.Smoothness.RetimedRegulatedHistory
import SixBirdsBH.Closure.Smoothness.GuardedGuide

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console Retimed
open SixBirdsBH.Closure.Approximate
open SixBirdsBH.Access.TerminalField
namespace Narrow
variable [DecidableEq C]

/-- The selected reference is untouched. The visible classical
factor is read diagonally only after grouping the eligible records. -/
abbrev Output (R C F : Type) := (R × C) × F

def pointer (c : C) := Matrix.single c c (1:ℂ)

theorem pointer_complete : ∑ c : C, (pointer c)ᴴ * pointer c = 1 := by
  simp only [pointer,Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
  ext i j
  simp [Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and,eq_comm]

def observe (C F : Type) [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F] :
    FactorizedCQStep C F where
  m := Fintype.card C
  K i := pointer ((Fintype.equivFin C).symm i)
  hK := by
    change ∑ i, (pointer ((Fintype.equivFin C).symm i))ᴴ *
      pointer ((Fintype.equivFin C).symm i) = 1
    rw [Equiv.sum_comp (Fintype.equivFin C).symm (fun c => (pointer c)ᴴ * pointer c)]
    exact pointer_complete
  uComp := 1
  uComp_unitary := by simp

/-- The argument ρ is the real joint pre-read state. No hypothesis
of diagonality of its classical factor is necessary. -/
def place (x : C × ((R × F) × J)) : Output R C (F × J) :=
  ((x.2.1.1,x.1),x.2.1.2,x.2.2)

def unpack (x : Output R C (F × J)) : C × ((R × F) × J) :=
  (x.1.2,(x.1.1,x.2.1),x.2.2)

def showAt (ρ : Density (C × (R × F) × J)) :=
  ρ.matrix.submatrix unpack unpack

def column (x : C) : CMatrix (Output R C (F × J)) ((R × F) × J) :=
  basisEncoding (fun y => place (x,y))

theorem column_iso (x : C) : IsEncoding (column (R:=R) (F:=F) (J:=J) x) := by
  apply basisEncoding_isometry
  intro a b h
  exact congrArg (fun z => (unpack z).2) h

def segment (c : C) (X : CMatrix ((R × F) × J) ((R × F) × J)) :=
  let A := column (R:=R) (F:=F) (J:=J) c
  A * X * Aᴴ

theorem entry (c : C) (X : CMatrix ((R × F) × J) ((R × F) × J))
    (i j : Output R C (F × J)) :
    segment c X i j =
      if i.1.2 = c ∧ j.1.2 = c then X (unpack i).2 (unpack j).2 else 0 := by
  have he (v : Output R C (F × J)) (z : (R × F) × J) :
      column c v z = if v.1.2 = c then (if (unpack v).2 = z then 1 else 0) else 0 := by
    have hh : v = place (c,z) ↔ v.1.2 = c ∧ (unpack v).2 = z := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; rfl
    simp [column,basisEncoding,hh,ite_and]
  by_cases hi : i.1.2 = c <;> by_cases hj : j.1.2 = c <;>
    simp [segment,Matrix.mul_apply,Matrix.conjTranspose_apply,he,hi,hj,ite_mul,apply_ite]

end Narrow

#print axioms Narrow.pointer_complete
#print axioms Narrow.observe
#print axioms Narrow.column_iso
#print axioms Narrow.entry
end SixBirdsBH.Closure.Smoothness.ProtectedReader
