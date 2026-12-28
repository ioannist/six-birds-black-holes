import SixBirdsBH.Evaporation.UniformNormalizerChannels.Law

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

def identityChannel : PhysicalNormalizerChannel W := normalizerChannel 1 identity_isWireClifford

def hadamardChannel (c : W) : PhysicalNormalizerChannel W :=
  normalizerChannel (cliffordCircuitMatrix [.single .h c]) (cliffordCircuit_isClifford _)

/-- Two actual physical normalizers differ, witnessed by the response to Z.
No assumed channel labels or group cardinalities enter this control. -/
theorem identity_hadamard_distinct (c : W) : identityChannel≠hadamardChannel c := by
  intro h
  have he := congrArg (fun C : PhysicalNormalizerChannel W=>C.val (inputZ c).matrix) h
  change conjugate 1 (inputZ c).matrix=conjugate (cliffordCircuitMatrix [.single .h c]) (inputZ c).matrix at he
  simp only [conjugate,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,
    pauliAfter_matrix,(hadamard_axes c).1] at he
  have hp := pauli_matrix_injective he
  have hx := congrArg (fun p : Pauli W=>p.x c) hp
  simp [inputZ,inputX] at hx

theorem canonical_frame_channel_identity : frameChannel (canonicalSignedFrame (W:=W))=identityChannel := by
  symm
  apply frameChannel_recognition 1 identity_isWireClifford
  intro i
  simp [conjugate,canonicalSignedFrame]

def duplicatedChannel (i : SignedFrame W ⊕ Unit) : PhysicalNormalizerChannel W :=
  frameChannel (Sum.elim id (fun _=>canonicalSignedFrame) i)

def duplicatedIndexLaw : FiniteLaw (PhysicalNormalizerChannel W) :=
  (FiniteLaw.uniform (SignedFrame W ⊕ Unit)).push duplicatedChannel

theorem duplicatedChannel_surjective : Function.Surjective (duplicatedChannel (W:=W)) := by
  intro C
  obtain ⟨F,hF⟩ := frameChannel_surjective C
  exact ⟨.inl F,hF⟩

/-- Uniform indices over a COMPLETE, surjective representation still overweight
a duplicated actual physical channel. -/
theorem duplicatedIndex_mass (C : PhysicalNormalizerChannel W) :
    (duplicatedIndexLaw (W:=W)).mass C=
      (1+(if frameChannel canonicalSignedFrame=C then 1 else 0 : ℝ))/
        (Fintype.card (SignedFrame W)+1 : ℝ) := by
  simp only [duplicatedIndexLaw,FiniteLaw.push,FiniteLaw.uniform,Fintype.sum_sum_type,
    Fintype.card_sum,Fintype.card_unique,Nat.cast_add,Nat.cast_one,duplicatedChannel,
    Sum.elim_inl,Sum.elim_inr,frameChannel_fiber_singleton]
  try simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Fintype.card_unique,Nat.cast_one,one_mul]
  split_ifs <;> simp_all [div_eq_mul_inv] <;> ring

theorem duplicatedIndex_base_mass :
    (duplicatedIndexLaw (W:=W)).mass (frameChannel canonicalSignedFrame)=
      2/(Fintype.card (SignedFrame W)+1 : ℝ) := by
  rw [duplicatedIndex_mass]
  norm_num

theorem duplicate_uniform_indices_not_uniform_channels (c : W) :
    duplicatedIndexLaw (W:=W)≠uniformChannelLaw := by
  have hn : 1<Fintype.card (PhysicalNormalizerChannel W) :=
    Fintype.one_lt_card_iff.mpr ⟨identityChannel,hadamardChannel c,identity_hadamard_distinct c⟩
  rw [channel_card_eq_frame_card] at hn
  have hnR : (1 : ℝ)<Fintype.card (SignedFrame W) := by exact_mod_cast hn
  intro h
  have he := congrArg (fun μ : FiniteLaw (PhysicalNormalizerChannel W)=>μ.mass (frameChannel canonicalSignedFrame)) h
  dsimp only at he
  rw [duplicatedIndex_base_mass,uniformChannel_mass,channel_card_eq_frame_card] at he
  have h0 : (Fintype.card (SignedFrame W) : ℝ)≠0 := by positivity
  have h1 : (Fintype.card (SignedFrame W)+1 : ℝ)≠0 := by positivity
  field_simp at he
  nlinarith

theorem duplicated_one_wire_nonuniform :
    duplicatedIndexLaw (W:=Unit)≠uniformChannelLaw :=
  duplicate_uniform_indices_not_uniform_channels ()

#print axioms identity_hadamard_distinct
#print axioms canonical_frame_channel_identity
#print axioms duplicatedChannel_surjective
#print axioms duplicatedIndex_mass
#print axioms duplicatedIndex_base_mass
#print axioms duplicate_uniform_indices_not_uniform_channels
#print axioms duplicated_one_wire_nonuniform
end SixBirdsBH.Evaporation.UniformNormalizerChannels
