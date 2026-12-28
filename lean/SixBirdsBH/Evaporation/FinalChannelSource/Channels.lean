import SixBirdsBH.Evaporation.UniformNormalizerChannels.Law

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A representative actual H/S/CX word, chosen BEFORE any input or reference. -/
def channelWord (C : PhysicalNormalizerChannel W) : List (CliffordGate W) :=
  frameWord (frameChannelEquiv.symm C)

theorem channelWord_channel (C : PhysicalNormalizerChannel W) :
    normalizerChannel (cliffordCircuitMatrix (channelWord C)) (cliffordCircuit_isClifford _)=C :=
  frameChannelEquiv.apply_symm_apply C

def channelMul (A B : PhysicalNormalizerChannel W) : PhysicalNormalizerChannel W :=
  normalizerChannel (cliffordCircuitMatrix (channelWord A)*cliffordCircuitMatrix (channelWord B))
    (isWireClifford_mul _ _ (cliffordCircuit_isClifford _) (cliffordCircuit_isClifford _))

theorem channelMul_apply (A B : PhysicalNormalizerChannel W) (M : CMatrix (Basis W) _) :
    (channelMul A B).val M=A.val (B.val M) := by
  have hA := congrArg (fun C : PhysicalNormalizerChannel W=>C.val) (channelWord_channel A)
  have hB := congrArg (fun C : PhysicalNormalizerChannel W=>C.val) (channelWord_channel B)
  change conjugate (cliffordCircuitMatrix (channelWord A))=A.val at hA
  change conjugate (cliffordCircuitMatrix (channelWord B))=B.val at hB
  change conjugate (_*_) M=_
  rw [← hA,← hB]
  simp only [normalizerChannel,conjugate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem channel_value_injective (A : PhysicalNormalizerChannel W) : Function.Injective A.val := by
  obtain ⟨U,hU⟩ := A.property
  rw [hU]
  intro M N he
  have h := congrArg (fun X=>U.valᴴ*X*U.val) he
  have hi := U.property.1
  have cancel (X : CMatrix (Basis W) _) : U.valᴴ*conjugate U.val X*U.val=X := by
    calc
      _=(U.valᴴ*U.val)*X*(U.valᴴ*U.val) := by simp only [conjugate,Matrix.mul_assoc]
      _=X := by rw [hi]; simp
  dsimp only at h
  rw [cancel,cancel] at h
  exact h

theorem channelMul_left_injective (A : PhysicalNormalizerChannel W) :
    Function.Injective (channelMul A) := by
  intro B C he
  apply Subtype.ext
  funext M
  apply channel_value_injective A
  simpa only [channelMul_apply] using congrArg (fun D : PhysicalNormalizerChannel W=>D.val M) he

/-- Actual physical left translation is bijective, earned by cancellation and
finiteness; neither a scalar-center claim nor a counting formula is supplied. -/
def channelLeftEquiv (A : PhysicalNormalizerChannel W) :
    PhysicalNormalizerChannel W ≃ PhysicalNormalizerChannel W :=
  Equiv.ofBijective (channelMul A)
    ⟨channelMul_left_injective A,Finite.surjective_of_injective (channelMul_left_injective A)⟩

theorem uniform_left_translation (A : PhysicalNormalizerChannel W) :
    (uniformChannelLaw (W:=W)).push (channelMul A)=uniformChannelLaw := by
  rw [uniformChannel_eq_uniform]
  apply FiniteLaw.ext
  intro B
  have he (C : PhysicalNormalizerChannel W) : channelMul A C=B ↔ C=(channelLeftEquiv A).symm B := by
    exact (channelLeftEquiv A).apply_eq_iff_eq_symm_apply
  simp [FiniteLaw.push,FiniteLaw.uniform,he]

/-- This also covers the empty wire type: there is exactly one physical channel. -/
theorem empty_translation [IsEmpty W] (A B : PhysicalNormalizerChannel W) :
    channelMul A B=B := by
  letI := empty_channel_subsingleton (W:=W)
  exact Subsingleton.elim _ _

#print axioms channelWord_channel
#print axioms channelMul_apply
#print axioms channel_value_injective
#print axioms channelMul_left_injective
#print axioms uniform_left_translation
#print axioms empty_translation
end SixBirdsBH.Evaporation.FinalChannelSource
