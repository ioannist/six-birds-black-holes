import SixBirdsBH.Closure.Smoothness.NormalProgrammeTemplate
import SixBirdsBH.Closure.Smoothness.NormalProgrammeChannel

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

open Executed WholeRadiationChart
/-- Every terminal is a complete instrument, including the readings
after discarding the emitting body. The second frame at a local call
contains all rows reachable from the clean input under *either* action.
The remaining suffix has to accept the entire output space. -/
inductive Chain (p : Accuracy) {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] :
    {I : Type} → [Fintype I] → [DecidableEq I] → Density I →
    {K : Type} → [Fintype K] → Instrument I O C K → CQ C O → ℕ → Prop
 | read {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (ρ : Density I)
     (M : Instrument I O C K) : Chain p ρ M (deliver M ρ.matrix) 0
 | move {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype K] [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
     {M : Instrument J O C K} {Y n}
     (q : Chain p (E.apply ρ) M Y n) :
     Chain p ρ (prepend E M) Y n
 | field {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype K] [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
     {σ : Density J} {M : Instrument J O C K} {Y n}
     {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
     (a : ℝ) (v : HeldDiary.Variation H
       (prob (deliver M (E.apply ρ).matrix)) (prob (deliver M σ.matrix))
       (HeldDiary.dial (6*p.b) a * a))
     (q : Chain p σ M Y n) :
     Chain p ρ (prepend E M) Y (1+n)
 /-- Reprice an already executed drive at the lab reference reached at this cut.
 Its matrix remains inside the preceding step. No inverse is applied. -/
 | vary {I J R K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
     [Fintype R] [DecidableEq R] [Fintype K]
     (ρ : Density (R × I)) (D : Frame (R × I) J) {U V : CMatrix I I} (d : Issued p U V)
     {M : Instrument J O C K} {Y n}
     (q : Chain p (D.push (changed d ρ)) M Y n) :
     Chain p (D.push (labState d ρ)) M Y (1+n)
 | blank {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (ρ : Density I)
     {M : Instrument (I × Qubit) O C K} {Y n}
     (q : Chain p (ρ.tensor (basisState (0:Qubit))) M Y n) :
     Chain p ρ (prepend (Executed.prepare I p) M) Y (1+n)
 | gate {I G J R K : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
     [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] [Fintype K]
     (ρ : Density (R × I)) (A : Frame (R × I) G) (D : Frame (R × I) J) (E : Frame G J)
     {U V : CMatrix I I} (d : Issued p U V)
     (run : E.V * A.V = D.V * ((1 : CMatrix R R) ⊗ₖ U))
     {M : Instrument J O C K} {Y n}
     (q : Chain p (D.push (changed d ρ)) M Y n) :
     Chain p (A.push ρ) (via E M) Y (1+n)


theorem evaluate {p : Accuracy} {ρ : Density I} {M : Instrument I O C K} {Y n}
    (h : Chain p ρ M Y n) : Route p n (deliver M ρ.matrix) Y := by
  induction h with
  | read ρ M => exact .issue (.idle _)
  | move ρ E q ih => rw [run_prepend]; exact ih
  | field ρ E a v q ih =>
    rw [run_prepend]
    exact .seq (.pass _ _ a v) ih
  | @vary I J R K _ _ _ _ _ _ _ ρ D U V d M Y n q ih =>
    have h := Word.pulse ρ (via D M) d
    rw [run_via D _ (act ρ V),run_via D _ (act ρ U)] at h
    exact .seq (.issue h) ih
  | blank ρ q ih =>
    rw [run_prepend,prepared]
    exact .seq (.issue (Word.thermal (ρ.tensor (basisState (0:Qubit)))
      (ρ.tensor (basisState (1:Qubit))) _)) ih
  | @gate I G J R K _ _ _ _ _ _ _ _ _ ρ A D E U V d run M Y n q ih =>
    rw [on_reached ρ A D E run]
    have h := Word.pulse ρ (via D M) d
    rw [run_via D _ (act ρ V)] at h
    exact .seq (.issue h) ih

#print axioms evaluate
end SixBirdsBH.Closure.Smoothness.NormalProgramme
