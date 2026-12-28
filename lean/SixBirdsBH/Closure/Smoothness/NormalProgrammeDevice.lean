import SixBirdsBH.Closure.Smoothness.NormalProgrammeSlices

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

namespace Console
open PhysicalProcessor SpectralContact CompleteSuffix
variable [DecidableEq C] [DecidableEq K]

def cleanDevice (M : Instrument I I C K) : Instrument I I C K where
  op c k := row M none (some (c,k))
  complete := M.complete

theorem cleanDevice_eq (M : Instrument I I C K) :
    cleanDevice M = M := rfl

/-- On a wrongly prepared input the unused slot need not vanish.
Keep it as a private Kraus label and report a fixed visible result. -/
def allRows (M : Instrument I I C K) (z : Device C K) :
    Instrument I I (Device C K) Unit where
  op e _ := row M z e
  complete := by simpa only [Fintype.sum_unique] using every M z

def tag (c₀ : C) (x : Device C K) := x.elim c₀ Prod.fst

def output (M : Instrument I I C K) (z : Device C K) (c₀ : C) :=
  Executed.group (tag c₀) (allRows M z)

theorem clean_branch (M : Instrument I I C K) (c₀ c : C) (X : CMatrix (R × I) (R × I)) :
    ((output M none c₀).withReference R).branch c X = (M.withReference R).branch c X := by
  classical
  have h : row M none none = 0 := rfl
  have g (a : C) (b : K) : row M none (some (a,b)) = M.op a b := rfl
  simp only [Instrument.branch,krausMap,Instrument.withReference,output,
    Executed.group,allRows,Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_option,
    tag,Option.elim,h,g]
  simp [apply_ite,eq_comm]

/-- Every visible and hidden block, before any choice of handler. -/
theorem invalid_kept (M : Instrument I I C K) (z : Device C K) (c₀ : C)
    (ρ : Density I) :
    ∑ c, ((deliver (output M z c₀) ρ.matrix c).trace).re = 1 :=
  normalized _ _

end Console

#print axioms Console.cleanDevice_eq
#print axioms Console.clean_branch
#print axioms Console.invalid_kept
end SixBirdsBH.Closure.Smoothness.NormalProgramme
