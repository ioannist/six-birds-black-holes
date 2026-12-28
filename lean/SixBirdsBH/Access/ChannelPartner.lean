import SixBirdsBH.Access.BellRecords
import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Instruments.ReferenceProjective
import SixBirdsBH.Instruments.SquareRoot
import SixBirdsBH.Recovery.PullbackPOVM

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

variable {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K]

/-- The declared decoded Z readout, pulled back through the actual early
channel. No inverse, projectivity or efficient implementation is assumed. -/
def channelPartnerPOVM (D : KrausFamily E Qubit K) := pullbackPOVM D zPOVM

theorem joint_pullback_effect (D : KrausFamily E Qubit K) (z t : Qubit) :
    (pullbackPOVM (D.withReference Qubit) (basisPOVM (Qubit × Qubit))).effect (z,t)=
      zPOVM.effect z ⊗ₖ (channelPartnerPOVM D).effect t := by
  change (∑ k,((1 : CMatrix Qubit Qubit) ⊗ₖ D.op k)ᴴ*
    (basisState (z,t)).matrix*((1 : CMatrix Qubit Qubit) ⊗ₖ D.op k))=_
  rw [← basisState_tensor z t]
  simp only [Density.tensor,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨b,e⟩ ⟨c,f⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,channelPartnerPOVM,pullbackPOVM,zPOVM]
  exact (Finset.mul_sum _ _ _).symm

/-- The Bell-output hypothesis is on the actual channel, not on the target
measurement law; its matching classical joint law is a consequence. -/
theorem channel_partner_joint_probability (D : KrausFamily E Qubit K)
    (ρ : Density (Qubit × E)) (hBell : (D.withReference Qubit).apply ρ=bellDensity Qubit)
    (z t : Qubit) :
    (Matrix.trace ((zPOVM.effect z ⊗ₖ (channelPartnerPOVM D).effect t)*ρ.matrix)).re=
      if t=z then 1/2 else 0 := by
  rw [← joint_pullback_effect]
  change outcomeProbability (pullbackPOVM (D.withReference Qubit) (basisPOVM _)) (z,t) ρ=_
  rw [pullback_probability,hBell,basis_probability,bell_density_entry]
  fin_cases z <;> fin_cases t <;> norm_num

/-- This instrument keeps the early Hilbert space. Its classical law agrees
with destructive decoding followed by Z; its quantum output need not agree. -/
def channelPartnerInstrument (D : KrausFamily E Qubit K) :=
  squareRootInstrument (channelPartnerPOVM D)

theorem channel_partner_readout (D : KrausFamily E Qubit K) (ρ : Density E) (t : Qubit) :
    (channelPartnerInstrument D).probability t ρ=outcomeProbability zPOVM t (D.apply ρ) := by
  rw [channelPartnerInstrument,square_root_probability,channelPartnerPOVM,pullback_probability]

end SixBirdsBH.Access
