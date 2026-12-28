import SixBirdsBH.Closure.Smoothness.NormalProgrammeChain
import SixBirdsBH.Closure.Smoothness.JointFlagTerminal
import SixBirdsBH.Closure.Smoothness.SourceFlagBlocks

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

/-- A run starts on a chosen input and ends with the terminal
instrument. The physical expression at the inlet is calculated by
prepending the real commands, down to the last Kraus label. -/
inductive Execution (p : Accuracy) {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] :
    ℕ → CQ C O → CQ C O → Prop
 | run {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (ρ : Density I)
     (M : Instrument I O C K) {Y n} (q : Chain p ρ M Y n) :
     Execution p n (deliver M ρ.matrix) Y

/-- Only fields are approximated by changing finite reference spaces.
The charged length does not depend on these spaces. -/
def Sequence (N n : ℕ) (X Y : CQ C O) :=
  ∃ X' Y' : ℕ → CQ C O, (∀ i, Execution (tune N) n (X' i) (Y' i)) ∧
    Coeff X' X ∧ Coeff Y' Y

def Change (N n : ℕ) (A B : Density O) :=
  Sequence N n (fun _ : Unit => A.matrix) (fun _ => B.matrix)

theorem run_cost {p : Accuracy} {X Y : CQ C O}
    (e : Execution p n X Y) : Route p n X Y := by
  cases e with
  | run ρ M q => exact evaluate q

theorem limit_cost {X Y : CQ C O} (h : Sequence N n X Y) (hn : n ≤ N) : Runs N X Y := by
  obtain ⟨_,_,hq,hx,hy⟩ := h
  exact normal (fun i => run_cost (hq i)) hn hx hy

theorem on_cut {A B : Density O} (h : Change N n A B) (hn : n ≤ N) : Carries N A B :=
  limit_cost h hn

/-- A finite word can also be used without any field cutoff. -/
theorem local_word {ρ : Density I} {M : Instrument I O C K} {Y}
    (h : Chain (tune N) ρ M Y n) : Sequence N n (deliver M ρ.matrix) Y :=
  ⟨_,_,fun _ => .run ρ M h, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩

#print axioms run_cost
#print axioms limit_cost
#print axioms on_cut
#print axioms local_word
end SixBirdsBH.Closure.Smoothness.NormalProgramme
