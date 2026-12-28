import SixBirdsBH.Replica.Gravitational.LaunchWord
import SixBirdsBH.Replica.Gravitational.BohrSoftStreamingNativeReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order)

def surviving (order : W ≃ Fin (n+1)) (t : ℕ) :=
  (physicalCut order t).trans (Equiv.sumComm _ _)

omit [Fintype W] [DecidableEq W] in
theorem tail_placement (c : Fin n) :
    S.fullSuffixBlock c =
    liftNativeWord (Function.Embedding.inl.trans
      (surviving order (c.val+1)).symm.toEmbedding) (S.suffix c) := by
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

/-- All previously emitted polarization indices are spectators.
The clock-zero word acts while every wire is still active. -/
theorem untouched (c : Fin n) :
    let t : Fin (n+1) := ⟨c.val+1,by omega⟩
    let e := wireSplitBasisEquiv (surviving order (c.val+1))
    (tickMatrix S t).submatrix e.symm e.symm =
      nativeListMatrix (S.suffix c) ⊗ₖ
        (1 : CMatrix (Basis (Radiation order (c.val+1))) (Basis (Radiation order (c.val+1)))) := by
  intro t e
  have hh : tickWord S t = S.fullSuffixBlock c := by
    dsimp [t,tickWord]
  rw [tickMatrix,hh,tail_placement]
  exact nativeListMatrix_lift_equiv _ _

omit [Fintype W] [DecidableEq W] in
theorem next_bit (t : Fin (n+1)) (x : Basis W) :
    let y := cutBasisEquiv (physicalCut order (t.val+1)) x
    y.1 ⟨order.symm t,by simp⟩ = x (order.symm t) := rfl

#print axioms surviving
#print axioms tail_placement
#print axioms untouched
#print axioms next_bit
end SixBirdsBH.Replica.Gravitational.ControlledMM
