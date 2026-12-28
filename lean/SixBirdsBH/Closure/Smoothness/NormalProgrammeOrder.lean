import SixBirdsBH.Closure.Smoothness.NormalProgrammeScript

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

namespace NormalProgrammeWord

def branch {A B : Type} [Fintype A] (T : CMatrix B A) (X : CMatrix A A) :=
  T * X * Tᴴ

/-- Rectangular, and before forgetting either outcome. In particular
this slides the two exclusive early handoffs past the DF block on
joint matrix units even when the remaining field is entangled. -/
theorem interchange (A : CMatrix R I) (B : CMatrix O J) (X : CMatrix (I × J) (I × J)) :
    branch ((1 : CMatrix R R) ⊗ₖ B) (branch (A ⊗ₖ (1 : CMatrix J J)) X) =
    branch (A ⊗ₖ (1 : CMatrix O O)) (branch ((1 : CMatrix I I) ⊗ₖ B) X) := by
  have hh {D E F : Type} [Fintype D] [Fintype E]
      (T : CMatrix F E) (U : CMatrix E D) (Z : CMatrix D D) :
      branch T (branch U Z) = branch (T*U) Z := by
    simp only [branch,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hh,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Every diagonal block survives passage from the source coin to
the initial private record with its original probability. -/
theorem old_bit (f : I → Qubit) (ρ : Density I) (a : Qubit) (i j : I) :
    let τ := ((Executed.remember f).apply ρ).marginalRight
    ((Executed.remember f).apply τ).matrix (i,a) (j,a) =
      ((Executed.remember f).apply ρ).matrix (i,a) (j,a) := by
  intro τ
  have ht : τ.matrix i j = if f i = f j then ρ.matrix i j else 0 := by
    dsimp only [τ]
    rw [Executed.forget_history,Executed.phase_split]
    simp only [Fin.sum_univ_two,Matrix.add_apply,Executed.proj,Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
    generalize f i = u
    generalize f j = v
    fin_cases u <;> fin_cases v <;> simp
  rw [Executed.branch_entry,Executed.branch_entry]
  simp only [Executed.proj,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Pi.star_apply,ht]
  by_cases hu : f i = a <;> by_cases hv : f j = a <;> simp [hu,hv]

end NormalProgrammeWord

#print axioms NormalProgrammeWord.interchange
#print axioms NormalProgrammeWord.old_bit
end SixBirdsBH.Closure.Smoothness.NormalProgramme
