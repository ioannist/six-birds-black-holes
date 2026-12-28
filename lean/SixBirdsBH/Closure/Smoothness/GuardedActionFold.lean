import SixBirdsBH.Closure.Smoothness.GuardedActionStroke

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

variable {p : Accuracy} {τ : Density F} {ρ : Density I}
def Pull.pack {T : CQ C O} (M : Instrument I O C K) {j e}
    (h : Executed.Program p ρ M T j e) : Pull p ρ T :=
  ⟨K,inferInstance,j,e,M,h⟩

/-- Each constructor prepends the entire physical action, without
    restricting it to the matrix reached by the comparison. A laboratory
    substitution only changes the reference of the preceding field step. -/
def Stroke.close (w : Stroke p τ ρ) (M : Instrument F O C K) :
    Pull p ρ (deliver M τ.matrix) := by
  induction w with
  | halt => exact Pull.pack M (.read _ M)
  | move σ E _ ih =>
    letI := ih.finite
    exact Pull.pack (prepend E ih.actual) (.move σ E ih.program)
  | blank σ _ ih =>
    letI := ih.finite
    exact Pull.pack (prepend (Executed.prepare _ p) ih.actual) (.blank σ ih.program)
  | pulse σ A s _ ih =>
    letI := ih.finite
    exact Pull.pack (via (execute A s) ih.actual) (deployed σ A s ih.program)
  | field σ E η e f _ ih =>
    letI := ih.finite
    exact Pull.pack (prepend E ih.actual) (.field σ E f ih.program)
  | lab σ A s _ ih =>
    letI := ih.finite
    exact Pull.pack ih.actual (.vary σ A s ih.program)

theorem Stroke.stopped (w : Stroke p τ ρ) (M : Instrument F O C K) :
    let a := w.close M
    letI := a.finite
    Executed.Program p ρ a.actual (deliver M τ.matrix) a.count a.fields :=
  (w.close M).program

/-- A concatenation is legal only with the very same intermediate
    chart and entire density. No reset at bank or calendar changes. -/
def Stroke.join {σ : Density J} (v : Stroke p σ ρ) (w : Stroke p τ σ) :
    Stroke p τ ρ := by
  induction v with
  | halt => exact w
  | move t E _ ih => exact .move t E ih
  | blank t _ ih => exact .blank t ih
  | pulse t A s _ ih => exact .pulse t A s ih
  | field t E η e f _ ih => exact .field t E η e f ih
  | lab t A s _ ih => exact .lab t A s ih

end Mail

#print axioms Mail.Pull.pack
#print axioms Mail.Stroke.close
#print axioms Mail.Stroke.stopped
#print axioms Mail.Stroke.join
end SixBirdsBH.Closure.Smoothness.ProtectedReader
