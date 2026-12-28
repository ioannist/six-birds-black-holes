import SixBirdsBH.Closure.Smoothness.RetimedObservedCut
import SixBirdsBH.Closure.Smoothness.GuardedOperandMeasured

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
variable (c : Legal) (X : Density (Inlet 1 R)) {t k m n N : ℕ} {u d δ : ℝ}

abbrev SpanAt (t n m k : ℕ) := Ports (Live 1 t) n × Far m k

def issued (a : I) (ρ : Density (Letterbox c × Image 1 t R n × Far m k)) :
    Cut (Qubit × R) (Letterbox c) ((I × I) × SpanAt t n m k) :=
  Cut.inChart (inclusion a _) (inclusion_iso a _) (reindex ρ)
    (liftIdeal ρ (padded m k (original (localOp 1) c X t n)))

theorem issued_price (a : I) {hu : 0 < u} {hs : u ≤ 1}
    (ρ : Density (Letterbox c × Image 1 t R n × Far m k))
    (hE : energy ρ ≤ m*δ) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Mail.Instance c X N u d hu hs t n (ProtectedReader.native ρ)) :
    (issued c X a ρ).distance ≤ d+2*u+ProtectedReader.cost m δ :=
  (same_price (inclusion a _) (showAt ρ) (liftIdeal ρ
    (padded m k (original (localOp 1) c X t n))) (inclusion_iso a _)).trans
    (Mail.paid_list c X ρ hE hspec h)

theorem issued_record (a : I) (ρ : Density (Letterbox c × Image 1 t R n × Far m k)) :
    (issued c X a ρ).base.matrix = (marginal (reindex ρ)).matrix :=
  same_marginal _ (inclusion_iso a _) _

#print axioms SpanAt
#print axioms issued
#print axioms issued_price
#print axioms issued_record
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
