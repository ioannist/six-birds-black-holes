import SixBirdsBH.Closure.Smoothness.RetimedMasterApplied
import SixBirdsBH.Closure.Smoothness.RetimedExteriorWitness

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

/-- The measured scalar component is independent of the finite
record charts. Its bound is tested on just one normalized trace. -/
def scalar (u : Fin 8 → ℝ) (cap value : ℝ) : Prop :=
  Source.Live.Observed Unit (fun i => slot (observe Unit Unit) (u i)) cap value

def tags (ops : Fin 8 → FactorizedCQStep C J) (u : Fin 8 → ℝ) :=
  fun i => slot (ops i) (u i)

theorem readEntry (slots : Fin 8 → MatchedStressSlot C)
    (ρ : Density (R × C)) (m : Fin 8 → Bool) :
    ∑ i,slotUnconditionedStress (slots i) (m i) ρ.matrix =
    ∑ i, ((slots i).stressVal:ℂ) :=
  (retimed_chronological_capture_inverse_replay_and_stress
    (Ref:=R) (Sys:=C) (Comp:=Unit) [] 0 [] 0
    slots ρ.matrix ρ.trace_one m m).2.2.1

theorem scalar.arbitrary {u : Fin 8 → ℝ} {cap value : ℝ}
    (h : scalar u cap value) (ops : Fin 8 → FactorizedCQStep C J) :
    Source.Live.Observed R (tags ops u) cap value := by
  refine ⟨h.1,fun m ρ => ?_⟩
  let ρ₀ : Density (Unit × Unit) := basisState ((),())
  exact (readEntry _ ρ m).trans ((readEntry _ ρ₀ m).symm.trans (h.2 m ρ₀))

def Run (d : Cut R C (Trains I J)) (P : Prop) : Prop :=
  ∀ (u : Fin 8 → ℝ) (cap value : ℝ), scalar u cap value →
    ∀ (ops : Fin 8 → FactorizedCQStep C (Trains I J)) (m n : Fin 8 → Bool),
      P ∧ Reading d (tags ops u) cap value m n

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]
open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b a : ℝ} {w : Clock}

theorem run (tube : Tube p b) (hw : w.Fits) (hm : 0 < total p b a)
    (z : Date p b a w) (v : Visit H 𝒜) {s l r : ℝ} (hv : v.picked s l r)
    (e : Travel E) (d : Cut R C (Trains I J)) (σ : Density (R × C × Trains I J))
    (j : Trains I J ↪ O) {ε : ℝ} (hp : d.distance ≤ ε) :
    Run d (Joint z v s l r e d σ j ε) :=
  fun _ _ _ obs ops m n => together tube hw hm z v hv e d σ j _
    (obs.arbitrary ops) hp m n

#print axioms scalar
#print axioms tags
#print axioms readEntry
#print axioms scalar.arbitrary
#print axioms Run
#print axioms run
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
