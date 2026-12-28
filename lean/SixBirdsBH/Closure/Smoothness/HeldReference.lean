import SixBirdsBH.Closure.Smoothness.HeldCalibration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

abbrev Pair := Qubit × Qubit
abbrev Side (F R : Type) := R × (F → Qubit)
abbrev Data (F R : Type) := (Qubit × R) × Word F
abbrev Mat (J : Type) := CMatrix J J

/-- Order of the paired readout is the held diary, then the original
reference. R includes the retained stopped source and formation purifier. -/
def regroup : Data F R ≃ Pair × Side F R where
  toFun x := ((x.2 none, x.1.1), x.1.2, fun i => x.2 (some i))
  invFun x := ((x.1.2,x.2.1), fun i => i.elim x.1.1 x.2.2)
  left_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  right_inv _ := rfl

def bellInput (σ : Mat (Side F R)) : Mat (Data F R) :=
  relocate regroup.symm ((bellDensity Qubit).matrix ⊗ₖ σ)

def pair (Y : Mat (Data F R)) : Mat Pair :=
  partialTraceRight (relocate regroup Y)

omit [DecidableEq R] in
theorem original (σ : Density (Side F R)) :
    pair (bellInput σ.matrix) = (bellDensity Qubit).matrix := by
  have hu (X : Mat (Pair × Side F R)) : relocate regroup (relocate regroup.symm X) = X :=
    relocate_symm (regroup (F:=F) (R:=R)).symm X
  rw [pair,bellInput,hu]
  ext i j
  simp only [partialTraceRight,Matrix.kronecker_apply,← Finset.mul_sum]
  change _ * σ.matrix.trace = _
  rw [σ.trace_one,mul_one]

theorem smaller (Y Z : Mat (Data F R)) :
    traceNorm (pair Y - pair Z) ≤ traceNorm (Y-Z) := by
  apply le_trans _ (partial_traceNorm_le regroup (Y-Z))
  apply le_of_eq
  congr 1
  ext i j
  simp [pair,partialTraceRight,relocate,Finset.sum_sub_distrib]

/-- At every raw cutoff use the completion *including* its off-code
columns. The bounds are on the entire joint output before restriction. -/
theorem reduced (σ : Density (Side F R)) (f r : Word F)
    (Y : Mat ((Qubit × R) × Rails F n)) :
    let U := lift (Qubit × R) (occupy (F:=F) (n:=n))
    traceNorm (pair (read (send f r Y)) - (bellDensity Qubit).matrix) ≤
      traceNorm (Y - U * bellInput σ.matrix * Uᴴ) := by
  intro U
  let X := bellInput σ.matrix
  have he : read (send f r (U * X * Uᴴ)) = X := by
    rw [ideal f r,logical]
  have h := (smaller (read (send f r Y)) (read (send f r (U * X * Uᴴ)))).trans
    ((ignore_waste _ _).trans (same f r Y (U * X * Uᴴ)).le)
  rw [he,original] at h
  exact h

#print axioms original
#print axioms smaller
#print axioms reduced
end SixBirdsBH.Closure.Smoothness.HeldDiary
