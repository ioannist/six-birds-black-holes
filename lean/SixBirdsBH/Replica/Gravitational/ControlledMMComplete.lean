import SixBirdsBH.Replica.Gravitational.ControlledMMWavepacket
import SixBirdsBH.Replica.Gravitational.ControlledMMSwitch

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

theorem free_star (I : Type) [Fintype I] [DecidableEq I] :
    (free I)ᴴ = free I := by
  simp [free,Matrix.conjTranspose_smul,add_comm]

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order)
variable {B O D : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup D] [Module ℂ D]
variable (f : Frame (Column order) B O)

def mark (κ : ℝ) (t : ℕ) := t * quarter κ

theorem pulse_clock {κ : ℝ} (hk : 0 < κ) (t : ℕ) :
    mark κ t < mark κ (t+1) ∧ mark κ (t+1) - mark κ t = quarter κ := by
  have hh : 0 < quarter κ := by unfold quarter; positivity
  simp only [mark,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  constructor <;> linarith

/-- At every emitted mark use arbitrary dyads between different
reference indices; in the joint background use arbitrary vectors.
The last map is the adjoint native removal onto the empty sector. -/
theorem controlled {κ : ℝ} (hk : 0 < κ) :
    (∀ x, outgoing S f x = applyTo (S.prefixMatrix (n+1)) x ∧
      ∀ t : Fin (n+1), evolving S f x t =
        (onLead f t).pack (applyTo (chain S κ t.val) x)) ∧
    (∀ i : Fin (n+1), let U := tickMatrix S i
      let X := inlet (Basis W)
      let Y := photon (Basis W) * U
      let H := free (Basis W)
      (drive X Y H κ)ᴴ = drive X Y H κ ∧
      driven U κ * (X * chain S κ i.val) = photon (Basis W) * S.prefixMatrix (i.val+1) ∧
      Xᴴ * (drive X Y H κ * X) = 0 ∧ Yᴴ * (drive X Y H κ * Y) = -((2:ℂ) • 1)) ∧
    ∀ t ≤ n+1, ∀ (R : Type) [Fintype R] [DecidableEq R]
      (ρ : CMatrix (R × Basis W) (R × Basis W)),
      let e := cutBasisEquiv (physicalCut order t)
      let W₁ := (1 : CMatrix R R) ⊗ₖ Launch.arrange e (chain S κ t)
      let W₂ := (1 : CMatrix R R) ⊗ₖ Launch.arrange e (S.prefixMatrix t)
      W₁ * ρ * W₁ᴴ = W₂ * ρ * W₂ᴴ := by
  refine ⟨fun x => ⟨terminal S f x,(driven_terminal S f x hk).2⟩,?_,?_⟩
  · intro i U X Y H
    exact ⟨selfadjoint H (free_star _) κ,reached S hk i,work U (tick_isometry S i) κ⟩
  · intro t ht R _ _ ρ
    rw [prefix_eq S hk t ht]

#print axioms free_star
#print axioms mark
#print axioms pulse_clock
#print axioms controlled
end SixBirdsBH.Replica.Gravitational.ControlledMM
