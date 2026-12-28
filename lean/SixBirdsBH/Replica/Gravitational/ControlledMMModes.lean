import SixBirdsBH.Replica.Gravitational.ControlledMMCounterdrive

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

abbrev Modes (I : Type) := I ⊕ I ⊕ I
def inlet (I : Type) [DecidableEq I] : CMatrix (Modes I) I := basisEncoding Sum.inl
def photon (I : Type) [DecidableEq I] : CMatrix (Modes I) I :=
  basisEncoding (fun x => Sum.inr (Sum.inl x))
def spare (I : Type) [DecidableEq I] : CMatrix (Modes I) I :=
  basisEncoding (fun x => Sum.inr (Sum.inr x))

theorem active (I : Type) [Fintype I] [DecidableEq I] : Pair (inlet I) (photon I) := by
  refine ⟨basisEncoding_isometry _ Sum.inl_injective,
    basisEncoding_isometry _ (Sum.inr_injective.comp Sum.inl_injective),?_⟩
  ext i j
  simp [inlet,photon,Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding]

theorem spare_left (I : Type) [Fintype I] [DecidableEq I] :
    Pair (inlet I) (spare I) := by
  refine ⟨(active I).left,
    basisEncoding_isometry _ (Sum.inr_injective.comp Sum.inr_injective),?_⟩
  ext i j
  simp [inlet,spare,Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding]

theorem spare_right (I : Type) [Fintype I] [DecidableEq I] :
    Pair (photon I) (spare I) := by
  refine ⟨(active I).right,(spare_left I).right,?_⟩
  ext i j
  simp [photon,spare,Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding]

/-- Matrix of ω on vacuum and the two wavepacket columns g,h.
The only free columns used by the drive are the vacuum and g. -/
def free (I : Type) [Fintype I] [DecidableEq I] : CMatrix (Modes I) (Modes I) :=
  (2:ℂ) • (photon I * (photon I)ᴴ + spare I * (spare I)ᴴ) +
  ((Real.sqrt 3:ℂ)⁻¹) • (spare I * (photon I)ᴴ + photon I * (spare I)ᴴ)

theorem vacuum (I : Type) [Fintype I] [DecidableEq I] : free I * inlet I = 0 := by
  simp [free,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,
    (active I).swap.sep,(spare_left I).swap.sep]

theorem packet (I : Type) [Fintype I] [DecidableEq I] :
    free I * photon I = (2:ℂ) • photon I + ((Real.sqrt 3:ℂ)⁻¹) • spare I := by
  simp [free,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,(active I).right,
    (spare_right I).swap.sep]

#print axioms Modes
#print axioms inlet
#print axioms photon
#print axioms spare
#print axioms active
#print axioms spare_left
#print axioms spare_right
#print axioms free
#print axioms vacuum
#print axioms packet
end SixBirdsBH.Replica.Gravitational.ControlledMM
