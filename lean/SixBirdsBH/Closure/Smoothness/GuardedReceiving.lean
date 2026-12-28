import SixBirdsBH.Closure.Smoothness.GuardedDigits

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

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

/- Z is the full device, including hidden slots. F includes both
the raw exterior and all quantum references. The extra letter is a
string of actual receiving targets, separate from the local device. -/
variable {Z : Type} [Fintype Z] [DecidableEq Z] [DecidableEq C]

def duplicate (F : Type) (b : Z → I) : CMatrix ((F × Z) × I) (F × Z) := by
  classical
  exact basisEncoding (fun x => (x,b x.2))

omit [Fintype I] in
theorem diagonal (b : Z → I) (X : CMatrix (F × Z) (F × Z)) (i j : F) (z : Z) (w : I) :
    (duplicate F b * X * (duplicate F b)ᴴ) ((i,z),w) ((j,z),w) =
      if w = b z then X (i,z) (j,z) else 0 := by
  have he (v : F × Z) (y : I) (x : F × Z) : duplicate F b (v,y) x =
      if v = x then (if y = b v.2 then 1 else 0) else 0 := by
    by_cases h : v = x
    · subst v; simp [duplicate,basisEncoding]
    · simp [duplicate,basisEncoding,h]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,he]
  by_cases h : w = b z <;> simp [h,ite_mul,apply_ite]

def localView (label : Z → C) (X : CMatrix (F × Z) (F × Z)) : CQ C F :=
  fun c i j => ∑ z, if label z = c then X (i,z) (j,z) else 0

def receiving (read : I → C) (Y : CMatrix ((F × Z) × I) ((F × Z) × I)) : CQ C F :=
  fun c i j => ∑ z, ∑ w, if read w = c then Y ((i,z),w) ((j,z),w) else 0

omit [Fintype C] in
theorem nominal_delivery (label : Z → C) (b : Z → I) (read : I → C)
    (h : ∀ z, read (b z) = label z) (X : CMatrix (F × Z) (F × Z)) :
    receiving read (duplicate F b * X * (duplicate F b)ᴴ) = localView label X := by
  funext c i j
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (b z)]
  · simp [diagonal,h]
  · intro w _ hw; simp [diagonal,hw]
  · simp

theorem real_total (read : I → C) (Y : Density ((F × Z) × I)) :
    (∑ c, (receiving read Y.matrix c).trace) = 1 := by
  simp only [receiving,Matrix.trace,Matrix.diag_apply]
  rw [← Y.trace_one]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  simp

omit [Fintype C] in
/-- Reading a received copy and keeping the true local register
is a refinement of the same comparison. -/
theorem nominal_joint (label : Z → C) (b : Z → I) (read : I → C)
    (h : ∀ z, read (b z) = label z) (X : CMatrix (F × Z) (F × Z))
    (i j : F) (z : Z) (c : C) :
    (∑ w, if read w = c then (duplicate F b * X * (duplicate F b)ᴴ) ((i,z),w) ((j,z),w)
        else 0) = if label z = c then X (i,z) (j,z) else 0 := by
  rw [Finset.sum_eq_single (b z)]
  · simp [diagonal,h]
  · intro w _ hw; simp [diagonal,hw]
  · simp

end Mail

#print axioms Mail.diagonal
#print axioms Mail.nominal_delivery
#print axioms Mail.real_total
#print axioms Mail.nominal_joint
end SixBirdsBH.Closure.Smoothness.ProtectedReader
