import SixBirdsBH.Closure.Smoothness.GuardedSegment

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
def testColumn (R F J : Type) [Fintype R] [DecidableEq R] [DecidableEq F] [DecidableEq J]
    (c : C) : CMatrix (Output R C (F × J)) (Output R C (F × J)) :=
  ((1 : CMatrix R R) ⊗ₖ pointer c) ⊗ₖ (1 : CMatrix (F × J) (F × J))

variable (ρ : Density (C × (R × F) × J))

theorem at_label (c : C) :
    testColumn R F J c * showAt ρ * (testColumn R F J c)ᴴ = segment c (record ρ c) := by
  ext i j
  have hh (i k : Output R C (F × J)) :
      testColumn R F J c i k = if i = k then (if i.1.2 = c then 1 else 0) else 0 := by
    by_cases h : i = k
    · subst k
      simp [testColumn,pointer,Matrix.single_apply,eq_comm]
    · rw [if_neg h]
      simp only [testColumn,Matrix.kroneckerMap_apply,pointer,Matrix.one_apply,
        Matrix.single_apply,ite_mul,mul_ite]
      split_ifs <;> simp_all [Prod.ext_iff] <;> grind
  rw [entry]
  by_cases hi : i.1.2 = c <;> by_cases hj : j.1.2 = c <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hh,hi,hj,ite_mul,apply_ite,
      showAt,unpack,record]

def branches := applyCQWord [observe C (F × J)] [showAt ρ]

theorem ordered :
    branches ρ = (List.finRange (Fintype.card C)).map fun i =>
      let c := (Fintype.equivFin C).symm i
      segment c (record ρ c) := by
  simp only [branches,applyCQWord,applyCQStep,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact List.map_congr_left fun i _ => at_label ρ _

theorem count : (branches ρ).length = Fintype.card C := by
  rw [ordered]
  simp

def index : Fin (branches ρ).length ≃ C :=
  (finCongr (count ρ)).trans (Fintype.equivFin C).symm

theorem event (i : Fin (branches ρ).length) :
    (branches ρ).get i = segment (index ρ i) (record ρ (index ρ i)) := by
  have h (k : ℕ) (hk : k < (branches ρ).length) (h' : k < Fintype.card C) :
      (branches ρ)[k] = segment ((Fintype.equivFin C).symm ⟨k,h'⟩)
        (record ρ ((Fintype.equivFin C).symm ⟨k,h'⟩)) := by
    simp [ordered]
  exact h i.val i.isLt (i.isLt.trans_eq (count ρ))

end Narrow

#print axioms Narrow.at_label
#print axioms Narrow.ordered
#print axioms Narrow.count
#print axioms Narrow.event
end SixBirdsBH.Closure.Smoothness.ProtectedReader
