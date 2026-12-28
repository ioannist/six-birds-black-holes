import SixBirdsBH.Closure.Smoothness.RetimedOneStop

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
namespace Stop
variable {a : Trial S P X} {c : Legal} (h : Stop a c t n m k)

def point (ρ : Density I) : I := Classical.choice (by
  by_contra ht
  have he : ρ.matrix.trace = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact (ht ⟨i⟩).elim
  exact one_ne_zero (ρ.trace_one.symm.trans he))

abbrev carrier (a : Trial S P X) := Common a.B.ix Unit a.J.ix

def index (a : Trial S P X) (c : Legal) : carrier a :=
  let v := (point (a.σ c)).2.2
  (v.1.1,(),v.2)

def incoming := liftAt (point h.state).1 (point (reindex h.state)).2 (a.σ c)
def departing := liftAt (point h.state).1 (point (reindex h.state)).2
    ((a.timeline c).released a.origin)
def cutAt := issued c X (index a c) h.state

theorem same_station :
    let V := foldFull (Ref:=Qubit × R) (inbound (Letterbox c) (carrier a) (SpanAt t n m k))
    h.departing.matrix = V * h.incoming.matrix * Vᴴ :=
  mounted_both (a.timeline c) a.origin (point h.state).1 (point (reindex h.state)).2

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]
open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b a₀ : ℝ} {w : Clock}
variable {s l r d u δ : ℝ} {e : Travel E} {z : Date p b a₀ w} {v : Visit H 𝒜}

/-- Use the scheduled density in its true chart. The master has
no additional free initial, station or measured matrix here. -/
theorem recorded (all : IssuedAll z v s l r e)
    (hu : 0 < u) (hs : u ≤ 1) (hE : energy h.state ≤ m*δ)
    (hδ : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (hp : Mail.Instance c X N u d hu hs t n h.delivered)
    (j : Trains (carrier a) (SpanAt t n m k) ↪ O) :
    h.cutAt.base.matrix = (marginal (reindex h.state)).matrix ∧
    Run h.cutAt (Joint z v s l r e h.cutAt h.incoming j (d+2*u+ProtectedReader.cost m δ)) := by
  rw [← h.on_time] at hp
  exact all (carrier a) R O c X t n m k N u d δ hu hs (index a c) h.state hE hδ hp h.incoming j

end Stop
end Spine

#print axioms Spine.Stop.point
#print axioms Spine.Stop.same_station
#print axioms Spine.Stop.recorded
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
