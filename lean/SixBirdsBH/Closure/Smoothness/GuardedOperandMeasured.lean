import SixBirdsBH.Closure.Smoothness.GuardedOperandEndpoint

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

open HeldDiary
open Retimed SixBirdsBH.Closure.Approximate
variable (c : Legal) (X : Density (Inlet 1 R)) {t k : ℕ}

namespace Motor

variable {m₀ : ℕ} {E : Fin m₀ → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (σ : Density I) {hu : 0 < u} {hs : u ≤ 1} {r : ℝ} (t n : ℕ)
    (Y : CQ (Letterbox c) (Image 1 t R n))


/-- Use the actual, matrix-valued forward fold of the emitted word in
    the terminal chart of the calibrated stroke. No extra equality of
    matrix elements, comparator or budgeted instrument is supplied. -/
theorem ordinary
    (w : Stroke (dial N hu hs) (landed c X (dial N hu hs) t n id)
      (injectCell (E:=E) σ (fun _ => none))) (hn : m₀ ≤ N) :
    let a := w.close (localRead (Image 1 t R n) (Tape c.2.val) (capWord c).label)
    letI := a.finite
    physical Y (burn (dial N hu hs) σ a.actual) r →
    a.count ≤ N → r+a.fields ≤ d → Instance c X N u d hu hs t n Y :=
  at_ordinary c X σ t n Y _ w hn (measured_local c X _ t n)

theorem arrived {h : ℕ} (hp : (capWord c).q ≤ h)
    (old : Option (Fin (capWord c).q))
    (w : Stroke (dial N hu hs) (landed c X (dial N hu hs) t n (transmit c hp old))
      (injectCell (E:=E) σ (fun _ => none))) (hn : m₀ ≤ N) :
    let a := w.close (localRead (Image 1 t R n) (Tape c.2.val) (project c hp old))
    letI := a.finite
    physical Y (burn (dial N hu hs) σ a.actual) r →
    a.count ≤ N → r+a.fields ≤ d → Instance c X N u d hu hs t n Y :=
  at_mark c X σ t n Y _ _ (pointer_read c hp old) _ w hn
    (measured_mark c X _ t n _)

end Motor

end Mail

#print axioms Mail.Motor.ordinary
#print axioms Mail.Motor.arrived
end SixBirdsBH.Closure.Smoothness.ProtectedReader
