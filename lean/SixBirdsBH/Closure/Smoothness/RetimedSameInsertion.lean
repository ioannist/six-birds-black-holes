import SixBirdsBH.Closure.Smoothness.RetimedCommonRead
import SixBirdsBH.Closure.Smoothness.RetimedSourceOnPath

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact
open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
attribute [local instance] readSet readEq spentSet spentEq
open Contexts SixBirdsBH.Access.TerminalField
open HeldDiary SixBirdsBH.Closure.Approximate Mail
namespace Spine
open SixBirdsBH.Singularity.MatchedSource Scale
attribute [local instance] Sheet.finite Sheet.dec
variable {P S : Type} {X : Density (Inlet 1 R)}
attribute [local instance] Space.finite Space.dec
variable {n m k t N : ℕ}
variable {Y Λ G : Type} [AddCommGroup G] [Module ℝ G] {L : Filter Λ}
variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]
open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b α : ℝ} {w : Clock}
open SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
namespace Installation
variable {a : Λ → Trial S P X} (B : Installation a Y G L) {c : Legal} {i : Λ}
    (h : Stop (a i) c t n m k)
    {s l r d u δ : ℝ} {e : Travel E} {z : Date p b α w} {v : Visit H 𝒜}
    (all : IssuedAll z v s l r e)
    (hu : 0 < u) (hs : u ≤ 1) (hE : energy h.state ≤ m*δ)
    (hδ : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (hp : Mail.Instance c X N u d hu hs t n h.delivered)
    (j : Trains (Stop.carrier (a i)) (SpanAt t n m k) ↪ O)
include all hu hs hE hδ hp

def reachedValue (y : Y) (c : Legal) : Form :=
  fun i j => limUnder L (fun k => (B.sample k y).value c i j)

/-- No independent tensor argument. Use the measured setting of
the same family at every regulator, including the stop regulator. -/
theorem inside (y : Y) (g g' A : Form) (p₁ q κ cap : ℝ)
    (law : B.history.Inside y Unit Unit Unit g g' A p₁ q κ cap)
    (ops : Fin 8 → FactorizedCQStep (Letterbox c)
      (Trains (Stop.carrier (a i)) (SpanAt t n m k))) (d₁ d₂ : Fin 4)
    (μ ν : Fin 8 → Bool) :
    Positive (kinetic g (remainder g g' A (B.reachedValue y c) κ) p₁) ∧
    Joint z v s l r e h.cutAt h.incoming j (d+2*u+ProtectedReader.cost m δ) ∧
    Reading h.cutAt (B.history.compactSlots y ops g g' κ q d₁ d₂) (cap/2)
      (compactRead g g' κ q (B.reachedValue y c) d₁ d₂) μ ν :=
  Run.compact (h.recorded all hu hs hE hδ hp j).2 B.history y g g' A p₁ q κ law c ops
    d₁ d₂ μ ν

end Installation
end Spine

#print axioms Spine.Installation.reachedValue
#print axioms Spine.Installation.inside
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
