import SixBirdsBH.Closure.Smoothness.RetimedTerminalCharts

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

abbrev Trains (I J : Type) := (I × I) × J

def inbound (C I J : Type) [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] : List (FactorizedStep C (Trains I J)) :=
  [capture (both I J)]

def exchange (x : R × C × Trains I J) :=
  (x.1,x.2.1,(both I J) x.2.2)

variable (d : Cut R C (Trains I J))
  (σ : Density (R × C × Trains I J))

def Replay (σ : Density (R × C × Trains I J)) : Prop :=
  let U := foldFull (Ref:=R) (inbound C I J)
  let V := foldFull (Ref:=R) (reverseReplay (inbound C I J))
  (∀ i j, (U * σ.matrix * Uᴴ) (exchange i) (exchange j) = σ.matrix i j) ∧
  V * U = 1 ∧ V * (U * σ.matrix * Uᴴ) * Vᴴ = σ.matrix

def Preserved (d : Cut R C (Trains I J)) : Prop :=
  (d.blocks.map Matrix.trace).sum = 1 ∧
  (∀ T : CMatrix R R, let W := (T ⊗ₖ (1 : CMatrix C C)) ⊗ₖ
      (1 : CMatrix (Trains I J) (Trains I J))
    (d.blocks.map fun X => Matrix.trace (W * X)).sum = Matrix.trace (W * d.state.matrix))

theorem chronology (slots : Fin 8 → MatchedStressSlot C) (m n : Fin 8 → Bool) :
    Replay σ ∧ Preserved d := by
  have hh := retimed_chronological_capture_inverse_replay_and_stress
    (inbound C I J) σ.matrix [observe C (Trains I J)] d.state.matrix
    slots d.base.matrix d.base.trace_one m n
  exact ⟨⟨cut (both I J) σ.matrix,hh.1.2⟩,
    hh.2.1.1.trans d.state.trace_one,hh.2.1.2⟩

#print axioms Trains
#print axioms inbound
#print axioms exchange
#print axioms Replay
#print axioms Preserved
#print axioms chronology
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
