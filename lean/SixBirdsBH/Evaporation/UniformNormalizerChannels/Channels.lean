import SixBirdsBH.Evaporation.UniformNormalizerChannels.Injectivity

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

def NormalizerUnitary (W : Type*) [Fintype W] [DecidableEq W] :=
  {U : CMatrix (Basis W) (Basis W) // IsWireClifford U}

/-- The actual image of ALL physical normalizer superoperators. Equality is
pointwise on every complex matrix; no finite tag or selected-word carrier. -/
def PhysicalNormalizerChannel (W : Type*) [Fintype W] [DecidableEq W] :=
  {Φ : CMatrix (Basis W) (Basis W)→CMatrix (Basis W) (Basis W) //
    ∃ U : NormalizerUnitary W,Φ=conjugate U.val}

def normalizerChannel (U : CMatrix (Basis W) (Basis W)) (hU:IsWireClifford U) :
    PhysicalNormalizerChannel W := ⟨conjugate U,⟨⟨U,hU⟩,rfl⟩⟩

def frameWord (F : SignedFrame W) : List (CliffordGate W) :=
  Classical.choose (complete_frame_hscx_realization F.val F.property)

theorem frameWord_syntax (F : SignedFrame W) : ∀g∈frameWord F,HSCX g :=
  (Classical.choose_spec (complete_frame_hscx_realization F.val F.property)).1

theorem frameWord_axes (F : SignedFrame W) (i : FrameIndex W) :
    pauliAfter (frameWord F) (inputAxis i)=F.val i :=
  (Classical.choose_spec (complete_frame_hscx_realization F.val F.property)).2 i

def frameChannel (F : SignedFrame W) : PhysicalNormalizerChannel W :=
  normalizerChannel (cliffordCircuitMatrix (frameWord F)) (cliffordCircuit_isClifford _)

theorem frameChannel_axes (F : SignedFrame W) (i : FrameIndex W) :
    (frameChannel F).val (inputAxis i).matrix=(F.val i).matrix := by
  change conjugate _ _=_
  rw [conjugate,pauliAfter_matrix,frameWord_axes]

theorem frameChannel_recognition (U : CMatrix (Basis W) (Basis W)) (hU:IsWireClifford U)
    (F : SignedFrame W) (he:∀i,conjugate U (inputAxis i).matrix=(F.val i).matrix) :
    normalizerChannel U hU=frameChannel F := by
  apply Subtype.ext
  funext P
  apply generator_eq_all_complex U _ hU.1 (cliffordCircuit_isClifford _).1
  exact common_actual_frame_generator_eq U _ F.val he (frameChannel_axes F)

/-- Choice of actual word realizer cannot change the physical channel. -/
theorem frameChannel_realizer_independent (F : SignedFrame W)
    (word : List (CliffordGate W)) (hw:∀i,pauliAfter word (inputAxis i)=F.val i) :
    normalizerChannel (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word)=
      frameChannel F := by
  apply frameChannel_recognition
  intro i
  rw [conjugate,pauliAfter_matrix,hw]

theorem frameChannel_injective : Function.Injective (frameChannel (W:=W)) := by
  intro F G h
  apply Subtype.ext
  funext i
  apply pauli_matrix_injective
  calc
    _=(frameChannel F).val (inputAxis i).matrix := (frameChannel_axes F i).symm
    _=(frameChannel G).val (inputAxis i).matrix := congrArg (fun C : PhysicalNormalizerChannel W=>C.val (inputAxis i).matrix) h
    _=_ := frameChannel_axes G i

def normalizerFrame (U : CMatrix (Basis W) (Basis W)) (hU:IsWireClifford U) :
    SignedFrame W := ⟨normalizerRows U hU,(normalizer_complete_frame U hU).1⟩

theorem normalizer_frame_channel (U : CMatrix (Basis W) (Basis W)) (hU:IsWireClifford U) :
    normalizerChannel U hU=frameChannel (normalizerFrame U hU) :=
  frameChannel_recognition U hU _ (normalizerRows_images U hU)

theorem frameChannel_surjective : Function.Surjective (frameChannel (W:=W)) := by
  intro C
  obtain ⟨U,hU⟩ := C.property
  refine ⟨normalizerFrame U.val U.property,?_⟩
  calc
    _=normalizerChannel U.val U.property := (normalizer_frame_channel U.val U.property).symm
    _=C := Subtype.ext hU.symm

/-- The bijection is DERIVED from physical equality, P104 validity, and P110
actual word coverage. It is not an input to the probability construction. -/
def frameChannelEquiv : SignedFrame W ≃ PhysicalNormalizerChannel W :=
  Equiv.ofBijective frameChannel ⟨frameChannel_injective,frameChannel_surjective⟩

instance physicalChannelFintype : Fintype (PhysicalNormalizerChannel W) :=
  Fintype.ofEquiv (SignedFrame W) frameChannelEquiv
instance physicalChannelDecidableEq : DecidableEq (PhysicalNormalizerChannel W) := Classical.decEq _
instance physicalChannelNonempty : Nonempty (PhysicalNormalizerChannel W) :=
  ⟨normalizerChannel 1 identity_isWireClifford⟩

theorem frameChannel_inverse_of_normalizer (U : CMatrix (Basis W) (Basis W))
    (hU:IsWireClifford U) : frameChannelEquiv.symm (normalizerChannel U hU)=normalizerFrame U hU := by
  apply frameChannelEquiv.symm_apply_eq.mpr
  exact normalizer_frame_channel U hU

theorem channel_card_eq_frame_card :
    Fintype.card (PhysicalNormalizerChannel W)=Fintype.card (SignedFrame W) :=
  (Fintype.card_congr frameChannelEquiv).symm

/-- The representative is chosen from the actual frame before R and ρ. Its
all-reference action is derived from full physical generator identities. -/
theorem frameWord_reference_of_normalizer (U : CMatrix (Basis W) (Basis W))
    (hU:IsWireClifford U) :
    ∀ (R : Type*) [Fintype R] [DecidableEq R] (ρ : Density (R × Basis W)),
      ((isometryFamily U hU.1).withReference R).apply ρ=
        ((isometryFamily (cliffordCircuitMatrix (frameWord (normalizerFrame U hU)))
          (cliffordCircuit_isClifford _).1).withReference R).apply ρ := by
  intro R _ _ ρ
  apply generator_eq_reference_density
  apply common_actual_frame_generator_eq U _ (normalizerFrame U hU).val
    (normalizerRows_images U hU) (frameChannel_axes _)

#print axioms frameWord_axes
#print axioms frameChannel_realizer_independent
#print axioms frameChannel_injective
#print axioms frameChannel_surjective
#print axioms frameChannel_inverse_of_normalizer
#print axioms channel_card_eq_frame_card
#print axioms frameWord_reference_of_normalizer
end SixBirdsBH.Evaporation.UniformNormalizerChannels
