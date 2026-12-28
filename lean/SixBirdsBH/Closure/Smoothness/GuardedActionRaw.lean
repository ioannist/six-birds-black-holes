import SixBirdsBH.Closure.Smoothness.GuardedActionPinch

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

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField
open Executed

variable [Fintype Z] [DecidableEq Z] [DecidableEq C]

/-- Type of the state at a receiving mark after tracing ordinary
    hidden factors. The last component is the old unobserved board.
    w is the *actual* arriving value, including any failure. -/
def face (D : CMatrix ((F × I) × Z) ((F × I) × Z)) :=
  D.submatrix (fun v : (F × Z) × I => ((v.1.1,v.2),v.1.2))
    (fun v : (F × Z) × I => ((v.1.1,v.2),v.1.2))

theorem from_face (read : I → C) (D : CMatrix ((F × I) × Z) ((F × I) × Z)) :
    deliver (localRead F Z read) D = receiving read (face D) := by
  rw [stopped]
  funext c i j
  simp only [localView,partialTraceSpec,Matrix.of_apply,face,Matrix.submatrix_apply,receiving]
  rw [Finset.sum_comm (f:=fun a : Z => fun w : I =>
    if read w = c then D ((i,w),a) ((j,w),a) else 0)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hh : read w = c <;> simp [hh]

theorem from_diagonal (read : I → C)
    {D Y : CMatrix ((F × I) × Z) ((F × I) × Z)}
    (h : ∀ i j w z, D ((i,w),z) ((j,w),z) = Y ((i,w),z) ((j,w),z)) :
    deliver (localRead F Z read) D = deliver (localRead F Z read) Y := by
  rw [from_face,from_face]
  funext c i j
  simp only [receiving,face,Matrix.submatrix_apply,h]

/-- Supply D by the forward action. Only compare the two-leg
    entries before grouping. Relative phases between different
    local board values or between different destinations need
    not agree. -/
theorem ready_face (read : I → C) (b : Z → I) (X : CMatrix (F × Z) (F × Z))
    (D : CMatrix ((F × I) × Z) ((F × I) × Z))
    (h : ∀ i j w z, D ((i,w),z) ((j,w),z) =
       if w=b z then X (i,z) (j,z) else 0) :
    deliver (localRead F Z read) D = receiving read (duplicate F b * X * (duplicate F b)ᴴ) := by
  rw [from_face]
  funext c i j
  simp only [receiving,face,Matrix.submatrix_apply,h,diagonal]

end Mail

#print axioms Mail.face
#print axioms Mail.from_face
#print axioms Mail.from_diagonal
#print axioms Mail.ready_face
end SixBirdsBH.Closure.Smoothness.ProtectedReader
