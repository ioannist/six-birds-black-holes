import SixBirdsBH.Evaporation.UniformNormalizerChannels.Channels
import SixBirdsBH.Foundation.ClockLaw

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

def uniformFrameLaw : FiniteLaw (SignedFrame W) := FiniteLaw.uniform _
def uniformChannelLaw : FiniteLaw (PhysicalNormalizerChannel W) :=
  (uniformFrameLaw (W:=W)).push frameChannel

theorem frameChannel_fiber_singleton (F : SignedFrame W) (C : PhysicalNormalizerChannel W) :
    frameChannel F=C ↔ F=frameChannelEquiv.symm C := by
  constructor
  · intro h
    apply frameChannel_injective
    exact h.trans (frameChannelEquiv.apply_symm_apply C).symm
  · intro h
    rw [h]
    exact frameChannelEquiv.apply_symm_apply C

/-- The actual channel law has ONE equal atom per distinct physical process.
The singleton fibers and complete channel carrier are proved upstream here. -/
theorem uniformChannel_mass (C : PhysicalNormalizerChannel W) :
    (uniformChannelLaw (W:=W)).mass C=(Fintype.card (PhysicalNormalizerChannel W) : ℝ)⁻¹ := by
  simp [uniformChannelLaw,uniformFrameLaw,FiniteLaw.push,FiniteLaw.uniform,
    frameChannel_fiber_singleton,channel_card_eq_frame_card]

theorem uniformChannel_eq_uniform :
    uniformChannelLaw (W:=W)=FiniteLaw.uniform (PhysicalNormalizerChannel W) := by
  apply FiniteLaw.ext
  intro C
  exact uniformChannel_mass C

theorem uniformChannel_positive (C : PhysicalNormalizerChannel W) :
    0<(uniformChannelLaw (W:=W)).mass C := by
  rw [uniformChannel_mass]
  apply inv_pos.mpr
  exact_mod_cast Fintype.card_pos (α:=PhysicalNormalizerChannel W)

theorem uniformChannel_total : ∑ C,(uniformChannelLaw (W:=W)).mass C=1 :=
  (uniformChannelLaw (W:=W)).total

/-- A different actual word for each frame induces the identical physical law.
No uniform word multiplicity premise or choice-dependent weighting is used. -/
theorem uniformChannel_choice_independent (words : SignedFrame W→List (CliffordGate W))
    (hw:∀F i,pauliAfter (words F) (inputAxis i)=F.val i) :
    (uniformFrameLaw (W:=W)).push (fun F=>normalizerChannel (cliffordCircuitMatrix (words F))
      (cliffordCircuit_isClifford _))=uniformChannelLaw := by
  have he : (fun F=>normalizerChannel (cliffordCircuitMatrix (words F))
      (cliffordCircuit_isClifford _))=frameChannel :=
    funext (fun F=>frameChannel_realizer_independent F (words F) (hw F))
  rw [he]
  rfl

theorem empty_frame_subsingleton [IsEmpty W] : Subsingleton (SignedFrame W) := by
  constructor
  intro F G
  apply Subtype.ext
  funext i
  exact isEmptyElim i.2

theorem empty_channel_subsingleton [IsEmpty W] : Subsingleton (PhysicalNormalizerChannel W) := by
  letI := empty_frame_subsingleton (W:=W)
  constructor
  intro C D
  apply frameChannelEquiv.symm.injective
  exact Subsingleton.elim _ _

theorem uniformChannel_empty_mass [IsEmpty W] (C : PhysicalNormalizerChannel W) :
    (uniformChannelLaw (W:=W)).mass C=1 := by
  letI := empty_channel_subsingleton (W:=W)
  letI : Unique (PhysicalNormalizerChannel W) :=
    {default:=normalizerChannel 1 identity_isWireClifford,uniq:=fun _=>Subsingleton.elim _ _}
  rw [uniformChannel_mass,Fintype.card_unique]
  norm_num

#print axioms frameChannel_fiber_singleton
#print axioms uniformChannel_mass
#print axioms uniformChannel_eq_uniform
#print axioms uniformChannel_positive
#print axioms uniformChannel_total
#print axioms uniformChannel_choice_independent
#print axioms empty_channel_subsingleton
#print axioms uniformChannel_empty_mass
end SixBirdsBH.Evaporation.UniformNormalizerChannels
