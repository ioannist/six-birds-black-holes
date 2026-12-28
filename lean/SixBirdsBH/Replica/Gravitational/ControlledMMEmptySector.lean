import SixBirdsBH.Replica.Gravitational.ControlledMMPhysicalFrame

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
variable {B O D : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup D] [Module ℂ D]
variable (f : Frame (Column order) B O) (x : Basis W → B)

/-- Chronological product on the actual open sector. Its index
contains only already occupied polarizations. -/
def evolving : (t : Fin (n+1)) → Basis (Radiation order t.val) → O :=
  Fin.induction ((onLead f 0).pack x)
    (fun i z => (onLead f i.castSucc).native (onLead f i.succ)
      (tickMatrix S i.castSucc) z)

/-- Terminal step into the empty sector with the polar adjoint,
not a new copy of the prepared vector. -/
def outgoing : Basis W → B :=
  (onLead f (Fin.last n)).remove (tickMatrix S (Fin.last n))
    (evolving S f x (Fin.last n))

theorem open_at (t : Fin (n+1)) :
    evolving S f x t = (onLead f t).pack (applyTo (S.prefixMatrix t.val) x) := by
  induction t using Fin.induction with
  | zero =>
    have hh : applyTo (S.prefixMatrix 0) x = x := by
      funext i
      simp [S.zero_prefix,applyTo,Matrix.one_apply,ite_smul]
    exact congrArg (onLead f 0).pack hh.symm
  | succ i ih =>
    change (onLead f i.castSucc).native (onLead f i.succ) (tickMatrix S i.castSucc)
      (evolving S f x i.castSucc) = _
    rw [ih,Frame.agreement,product,prefixMatrix_step]
    rfl

theorem terminal :
    outgoing S f x = applyTo (S.prefixMatrix (n+1)) x := by
  rw [outgoing,open_at,Frame.empty,product,prefixMatrix_step]
  rfl

theorem driven_terminal {κ : ℝ} (hk : 0 < κ) :
    outgoing S f x = applyTo (chain S κ (n+1)) x ∧
    ∀ t : Fin (n+1), evolving S f x t =
      (onLead f t).pack (applyTo (chain S κ t.val) x) := by
  rw [prefix_eq S hk _ le_rfl]
  exact ⟨terminal S f x,fun t => by rw [prefix_eq S hk _ t.isLt.le,open_at]⟩

#print axioms evolving
#print axioms outgoing
#print axioms open_at
#print axioms terminal
#print axioms driven_terminal
end SixBirdsBH.Replica.Gravitational.ControlledMM
