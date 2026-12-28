import SixBirdsBH.Closure.Smoothness.RetimedJointReference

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

structure Cut (R C Z : Type) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z] where
  state : Density ((R × C) × Z)
  ideal : Fin (applyCQWord [observe C Z] [state.matrix]).length →
    CMatrix ((R × C) × Z) ((R × C) × Z)

namespace Cut
variable (p : Cut R C Z)
def blocks := applyCQWord [observe C Z] [p.state.matrix]
abbrev Outcome := Fin p.blocks.length
def distance := (1/2:ℝ) * ∑ i, traceNorm (p.blocks.get i - p.ideal i)
def base := marginal p.state

def inChart (A : CMatrix Z J) (h : Aᴴ * A = 1) (ρ : Density ((R × C) × J))
    (Y : Fin (applyCQWord [observe C J] [ρ.matrix]).length →
      CMatrix ((R × C) × J) ((R × C) × J)) : Cut R C Z where
  state := represented A h ρ
  ideal := idealIn A ρ.matrix Y

theorem correlator (A : CMatrix Z J) (h : Aᴴ * A = 1)
    (X Y : CMatrix (R × J) (R × J)) :
    Matrix.trace (enlarge A X * enlarge A Y) = Matrix.trace (X * Y) := by
  let V := extend R A
  have he : Vᴴ * V = 1 := extend_iso _ h
  change Matrix.trace (V * X * Vᴴ * (V * Y * Vᴴ)) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V*X) Vᴴ V,
    he, Matrix.mul_one,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,he,Matrix.one_mul]

theorem isometry (A : CMatrix Z J) (h : Aᴴ * A = 1) (ρ : Density ((R × C) × J))
    (Y : Fin (applyCQWord [observe C J] [ρ.matrix]).length →
      CMatrix ((R × C) × J) ((R × C) × J)) :
    let q := inChart A h ρ Y
    q.base.matrix = (marginal ρ).matrix ∧
    q.distance ≤ (1/2:ℝ) * ∑ i, traceNorm
      ((applyCQWord [observe C J] [ρ.matrix]).get i - Y i) ∧
    ∀ (i : q.Outcome) (B : CMatrix ((R × C) × J) ((R × C) × J)),
      Matrix.trace (enlarge A B * q.blocks.get i) =
        Matrix.trace (B * (applyCQWord [observe C J] [ρ.matrix]).get (unlift A ρ.matrix i)) := by
  intro q
  refine ⟨same_marginal A h ρ,same_price A ρ.matrix Y h,?_⟩
  intro i B
  change Matrix.trace (enlarge A B * (readIn A ρ.matrix).get i) = _
  rw [same_block,correlator _ h]
end Cut

#print axioms Cut
#print axioms Cut.blocks
#print axioms Cut.Outcome
#print axioms Cut.distance
#print axioms Cut.base
#print axioms Cut.inChart
#print axioms Cut.correlator
#print axioms Cut.isometry
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
