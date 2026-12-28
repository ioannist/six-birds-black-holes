import SixBirdsBH.Access.ChannelPartner

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

variable {A E K : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype K]

/-- Keep every inaccessible complement and all early wires. -/
def fullChannelPartner (D : KrausFamily E Qubit K) :=
  ((channelPartnerInstrument D).withReference Qubit).withReference A

def channelOutgoingPOVM : FinitePOVM (A × (Qubit × E)) Qubit :=
  referencePOVM (leftPOVM zPOVM)

theorem channel_outgoing_projective (z : Qubit) :
    (channelOutgoingPOVM (A:=A) (E:=E)).effect z*channelOutgoingPOVM.effect z=
      channelOutgoingPOVM.effect z :=
  reference_povm_projective _ (leftPOVM_projective zPOVM zPOVM_projective) z

theorem full_channel_partner_positive (D : KrausFamily E Qubit K) (t : Qubit) :
    ((fullChannelPartner (A:=A) D).op t ()).PosSemidef :=
  Matrix.PosSemidef.one.kronecker
    (Matrix.PosSemidef.one.kronecker (square_root_positive (channelPartnerPOVM D) t))

theorem full_channel_partner_commute (D : KrausFamily E Qubit K) (t z : Qubit) :
    Commute ((fullChannelPartner (A:=A) D).op t ()) (channelOutgoingPOVM.effect z) := by
  change ((1 : CMatrix A A) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ _))*
      (1 ⊗ₖ (zPOVM.effect z ⊗ₖ (1 : CMatrix E E)))=
    (1 ⊗ₖ (zPOVM.effect z ⊗ₖ (1 : CMatrix E E)))*
      ((1 : CMatrix A A) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ _))
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- The local decoded-Bell hypothesis suffices even when the original source
has arbitrary correlations with its inaccessible complement. -/
theorem full_channel_partner_joint (D : KrausFamily E Qubit K)
    (ρ : Density (A × (Qubit × E)))
    (hBell : (D.withReference Qubit).apply (localMarginal ρ)=bellDensity Qubit) (t z : Qubit) :
    ((fullChannelPartner D).comp (luders channelOutgoingPOVM channel_outgoing_projective)).probability (t,z) ρ=
      if t=z then 1/2 else 0 := by
  rw [positive_projective_joint_probability _ (full_channel_partner_positive D) _
    channel_outgoing_projective (full_channel_partner_commute D)]
  change (Matrix.trace (((1 : CMatrix A A) ⊗ₖ (zPOVM.effect z ⊗ₖ (1 : CMatrix E E)))*
    (((1 : CMatrix A A) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ (squareRootInstrument (channelPartnerPOVM D)).op t ()))*
      ((1 : CMatrix A A) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ (squareRootInstrument (channelPartnerPOVM D)).op t ())))*
    ρ.matrix)).re=_
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,square_root_square]
  rw [right_effect_trace]
  exact channel_partner_joint_probability D (localMarginal ρ) hBell z t

/-- Equality is of the complete recorded densities on the same original
source. This substitutes the canonical positive readout instrument, not the
coherent/destructive decoder channel itself. -/
theorem full_channel_partner_recorded (D : KrausFamily E Qubit K)
    (ρ : Density (A × (Qubit × E)))
    (hBell : (D.withReference Qubit).apply (localMarginal ρ)=bellDensity Qubit) :
    (fullChannelPartner D).recorded.apply ρ=
      (luders channelOutgoingPOVM channel_outgoing_projective).recorded.apply ρ := by
  apply positive_matched_recorded _ (full_channel_partner_positive D) _ channel_outgoing_projective
    (full_channel_partner_commute D) ρ
  intro t z he
  rw [full_channel_partner_joint D ρ hBell,if_neg he]

/-- Every subsequent physical instrument has the same complete recorded
output after the substitution, including conditional quantum states. -/
theorem full_channel_partner_continuation {O Ψ L : Type*} [Fintype O] [DecidableEq O]
    [Fintype Ψ] [DecidableEq Ψ] [Fintype L]
    (D : KrausFamily E Qubit K) (ρ : Density (A × (Qubit × E)))
    (hBell : (D.withReference Qubit).apply (localMarginal ρ)=bellDensity Qubit)
    (N : Instrument (A × (Qubit × E)) O Ψ L) :
    ((fullChannelPartner D).comp N).recorded.apply ρ=
      ((luders channelOutgoingPOVM channel_outgoing_projective).comp N).recorded.apply ρ := by
  rw [Instrument.comp_recorded,Instrument.comp_recorded]
  unfold Instrument.sequential
  rw [full_channel_partner_recorded D ρ hBell]

end SixBirdsBH.Access
