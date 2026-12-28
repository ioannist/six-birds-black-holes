import SixBirdsBH.Closure.Smoothness.RetimedUniformReading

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

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]
open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b a : ℝ} {w : Clock}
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

def IssuedAll (z : Date p b a w) (v : Visit H 𝒜) (s l r : ℝ) (e : Travel E) : Prop :=
  ∀ (I R O : Type) [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
      [Fintype O] [DecidableEq O] (c : Legal) (X : Density (Inlet 1 R))
      (t n m k N : ℕ) (u d δ : ℝ) (hu : 0 < u) (hs : u ≤ 1) (a₀ : I)
      (ρ : Density (Letterbox c × Image 1 t R n × Far m k)),
    energy ρ ≤ m*δ → (m:ℝ)*δ ≤ (1/1025:ℝ)^2 →
    Mail.Instance c X N u d hu hs t n (ProtectedReader.native ρ) →
    ∀ (σ : Density ((Qubit × R) × Letterbox c × Trains I (SpanAt t n m k)))
      (j : Trains I (SpanAt t n m k) ↪ O),
    let f := issued c X a₀ ρ
    f.base.matrix = (marginal (reindex ρ)).matrix ∧
    Run f (Joint z v s l r e f σ j (d+2*u+ProtectedReader.cost m δ))

def Ready (p : Frozen) (b a : ℝ) (w : Clock) (v : Visit H 𝒜) (e : Travel E) : Prop :=
  ∃ (z : Date p b a w) (s l r : ℝ), v.picked s l r ∧ IssuedAll z v s l r e

/-- The tube, terminal date, and spacelike visit are fixed before
the word, input, reference, cut, outgoing tests or angular components. -/
theorem prepare (tube : Tube p b) (ha : 0 < a) (hk : a < p.k) (hw : w.Fits)
    (v : Visit H 𝒜) (e : Travel E) : Ready p b a w v e := by
  obtain ⟨hm,⟨z⟩⟩ := select tube ha hk hw
  obtain ⟨s,l,r,hv⟩ := v.choose
  refine ⟨z,s,l,r,hv,?_⟩
  intro I R O fI dI fR dR fO dO c X t n m k N u d δ hu hs a₀ ρ hE hspec h σ j f
  exact ⟨issued_record c X a₀ ρ,run tube hw hm z v hv e f σ j
    (issued_price c X a₀ ρ hE hspec h)⟩

#print axioms IssuedAll
#print axioms Ready
#print axioms prepare
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
