import SixBirdsBH.Replica.Gravitational.ControlledMMModes
import SixBirdsBH.Replica.Gravitational.ControlledMMSuffix
import SixBirdsBH.Replica.Gravitational.LaunchReceiving

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def driven (U : CMatrix I I) (κ : ℝ) :=
  propagator (inlet I) (photon I * U) (free I) κ

def exitAt (U : CMatrix I I) (κ : ℝ) :=
  (photon I)ᴴ * (driven U κ * inlet I)

theorem exact_pulse (U : CMatrix I I) (hu : Uᴴ*U = 1) {κ : ℝ} (hk : 0 < κ) :
    driven U κ * inlet I = photon I * U ∧ exitAt U κ = U ∧
    driven U κ * inlet I = photon I * exitAt U κ := by
  have hh : driven U κ * inlet I = photon I * U :=
    (active I).program hu (free I) hk
  have ha : exitAt U κ = U := by
    rw [exitAt,hh,← Matrix.mul_assoc,(active I).right,Matrix.one_mul]
  exact ⟨hh,ha,by rw [ha,hh]⟩

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    (S : NativeSchedule order)

/-- Outgoing occupied coordinates of the product of the actual
quarter-turn pulses. Free propagation is included in the old basis. -/
def chain (κ : ℝ) : ℕ → CMatrix (Basis W) (Basis W)
  | 0 => 1
  | t+1 => if h : t < n+1 then exitAt (tickMatrix S ⟨t,h⟩) κ * chain κ t else chain κ t

variable {κ : ℝ}

theorem prefix_eq (hk : 0 < κ) (t : ℕ) (ht : t ≤ n+1) :
    chain S κ t = S.prefixMatrix t := by
  induction t with
  | zero => rw [chain,S.zero_prefix]
  | succ t ih =>
    have hh : t < n+1 := by omega
    rw [chain,dif_pos hh,(exact_pulse _ (tick_isometry S _) hk).2.1,ih hh.le]
    exact prefixMatrix_step S ⟨t,hh⟩

theorem reached (hk : 0 < κ) (t : Fin (n+1)) :
    driven (tickMatrix S t) κ * (inlet (Basis W) * chain S κ t.val) =
      photon (Basis W) * S.prefixMatrix (t.val+1) := by
  rw [← Matrix.mul_assoc,(exact_pulse _ (tick_isometry S t) hk).1,
    prefix_eq S hk t.val t.isLt.le, Matrix.mul_assoc,prefixMatrix_step]

open LogicalEmission NativePurityCone

theorem at_cut (hk : 0 < κ) (t : ℕ) (ht : t ≤ n+1)
    (ρ : CMatrix (Basis W) (Basis W)) :
    let e := cutBasisEquiv (physicalCut order t)
    partialTraceRight (Launch.arrange e (chain S κ t) * ρ * (Launch.arrange e (chain S κ t))ᴴ) =
    partialTraceRight ((S.prefixMatrix t * ρ * (S.prefixMatrix t)ᴴ).submatrix e.symm e.symm) := by
  intro e
  rw [Launch.deposit,prefix_eq S hk t ht]

#print axioms driven
#print axioms exitAt
#print axioms exact_pulse
#print axioms chain
#print axioms prefix_eq
#print axioms reached
#print axioms at_cut
end SixBirdsBH.Replica.Gravitational.ControlledMM
