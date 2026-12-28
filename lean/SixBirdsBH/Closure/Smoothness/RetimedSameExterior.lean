import SixBirdsBH.Closure.Smoothness.RetimedSameInsertion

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

variable [NeBot L] {budget K ℓ M B₀ : ℝ} {env : Fin 8 → Envelope}

theorem outside (y : Y) (law : Pieces.ExteriorPoint G Unit Unit Unit env budget K ℓ M B₀)
    (W D γ r₀ Y₀ z₀ t₀ κ : ℝ) (hw : 0 < W) (hd : 0 ≤ D)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hr : budget*W ≤ r₀) (hz : budget*(W+D) ≤ z₀)
    (ht : budget*W ≤ t₀+Y₀) :
    let allowance := fun i => Scale.share 7 budget+(env i).raw K ℓ M B₀
    let terms := fun i => κ • (B.history.model y).terms i
    (terms 0)ᵀ = terms 0 → quarterᵀ*terms 0*quarter = terms 0 →
    Base W D (allowance 0) (terms 0) γ →
    (∀ i : Fin 7, let F := terms i.succ
                  let b := allowance i.succ
                  Fᵀ = F ∧ |F 0 0| ≤ b*W ∧ |F 1 1| ≤ b*(W+D) ∧
                  |Sphere.joint F| ≤ b*SixBirdsBH.Singularity.MatchedSource.rate γ W (W+D) ∧
                  (∀ a j, |alAnisotropy F a j| ≤ b*SixBirdsBH.Singularity.MatchedSource.rate γ W (W+D)) ∧
                  sides F 0/W + sides F 1/(W+D) ≤ b^2*W) →
    (let T := Sphere.block r₀ Y₀ z₀ t₀-rev nullMetric4D nullMetric4D (κ • B.reachedValue y c)
     Positive (kinetic nullMetric4D T (step T γ))) ∧
    ∀ (ops : Fin 8 → FactorizedCQStep (Letterbox c)
        (Trains (Stop.carrier (a i)) (SpanAt t n m k))) (d₁ : Axis) (μ ν : Fin 8 → Bool),
      Joint z v s l r e h.cutAt h.incoming j (d+2*u+ProtectedReader.cost m δ) ∧
      Reading h.cutAt (B.history.exteriorSlots y ops W D γ κ d₁) (budget/64)
        (d₁.read W D γ (κ • B.reachedValue y c)) μ ν := by
  intro allowance terms sym fixed base rest
  exact Run.outside (h.recorded all hu hs hE hδ hp j).2 B.history y law
    W D γ r₀ Y₀ z₀ t₀ κ hw hd hg hg' hr hz ht sym fixed base rest c
end Installation
end Spine

#print axioms Spine.Installation.outside
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
