import SixBirdsBH.Closure.Smoothness.NormalProgrammeStop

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

open OrderedBareHistory HeldDiary

abbrev Last (F : Type) := (Flags × (F → Qubit)) × Qubit
abbrev Secret (R : Type) := (R × Flags) × Qubit

def mark : Data F (Port R) ≃ Last F × Secret R where
  toFun x := ((((bChart x.1.2.2).1,fun i => x.2 (some i)),x.2 none),
    ((x.1.2.1,(bChart x.1.2.2).2),x.1.1))
  invFun x := ((x.2.2,x.2.1.1,bChart.symm (x.1.1.1,x.2.1.2)),
    fun i => i.elim x.1.2 x.1.1.2)
  left_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  right_inv _ := rfl

def observed (Y : Mat (Data F (Port R))) := partialTraceRight (relocate mark Y)

def formation (σ : Density (Port R)) (f : F → Qubit) :=
  σ.tensor (basisState f)

omit [DecidableEq R] in
theorem identity_cut (σ : Density (Port R)) (f : F → Qubit) :
    observed (bellInput (formation σ f).matrix) =
      (late (outer (ports σ)) f).matrix := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨i,j⟩,k⟩
  simp only [observed,partialTraceRight,relocate,Matrix.submatrix_apply,mark,
    Equiv.coe_fn_symm_mk,bellInput,Equiv.symm_symm,regroup,Equiv.coe_fn_mk,
    Option.elim,formation,Density.tensor,Matrix.kronecker_apply,
    late,outer,ports,Density.marginalRight,Density.reindex,
    Equiv.prodComm_symm,Equiv.prodComm_apply,Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k' _
  simp only [Prod.swap_prod_mk]
  apply Finset.sum_congr rfl
  intro r' _
  ring

#print axioms identity_cut
end SixBirdsBH.Closure.Smoothness.NormalProgramme
