import SixBirdsBH.Evaporation.NormalizerFrames.Frame
import SixBirdsBH.Evaporation.GeneratorFaithfulness.Reference

noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.GeneratorFaithfulness
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Choose ONLY actual Pauli images from the existing FULL matrix-normalizer
property. No validity/Gram/basis condition is chosen or assumed. -/
def normalizerRows (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) :
    FrameIndex W → Pauli W := fun i=>Classical.choose (hU.2 (inputAxis i))

theorem normalizerRows_images (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U)
    (i : FrameIndex W) : conjugate U (inputAxis i).matrix=(normalizerRows U hU i).matrix :=
  Classical.choose_spec (hU.2 (inputAxis i))

/-- EVERY physical Pauli normalizer earns the actual complete signed frame. -/
theorem normalizer_complete_frame (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) :
    ValidSignedFrame (normalizerRows U hU) ∧ (∀ i,(normalizerRows U hU i).binary≠0) ∧
      LinearIndependent (ZMod 2) (fun i=>(normalizerRows U hU i).binary) ∧
        Submodule.span (ZMod 2) (Set.range (fun i=>(normalizerRows U hU i).binary))=⊤ :=
  actual_images_complete_frame U hU.1 (normalizerRows U hU) (normalizerRows_images U hU)

/-- Coupling to P100: matching actual full frame witnesses, not just matching
binary labels, determines the whole physical channel. -/
theorem common_actual_frame_generator_eq (U V : CMatrix (Basis W) (Basis W))
    (rows : FrameIndex W → Pauli W)
    (hU : ∀ i,conjugate U (inputAxis i).matrix=(rows i).matrix)
    (hV : ∀ i,conjugate V (inputAxis i).matrix=(rows i).matrix) : GeneratorImageEq U V := by
  constructor
  · intro w
    exact (hU (false,w)).trans (hV (false,w)).symm
  · intro w
    exact (hU (true,w)).trans (hV (true,w)).symm

theorem normalizer_same_frame_all_complex (U V : CMatrix (Basis W) (Basis W))
    (hU : IsWireClifford U) (hV : IsWireClifford V)
    (hf : normalizerRows U hU=normalizerRows V hV) (P : CMatrix (Basis W) (Basis W)) :
    U*P*Uᴴ=V*P*Vᴴ := by
  apply generator_eq_all_complex U V hU.1 hV.1
  apply common_actual_frame_generator_eq U V (normalizerRows U hU) (normalizerRows_images U hU)
  intro i
  rw [hf]
  exact normalizerRows_images V hV i

theorem normalizer_same_frame_reference {R : Type*} [Fintype R] [DecidableEq R]
    (U V : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) (hV : IsWireClifford V)
    (hf : normalizerRows U hU=normalizerRows V hV) (ρ : Density (R × Basis W)) :
    ((isometryFamily U hU.1).withReference R).apply ρ=
      ((isometryFamily V hV.1).withReference R).apply ρ := by
  apply generator_eq_reference_density U V hU.1 hV.1
  apply common_actual_frame_generator_eq U V (normalizerRows U hU) (normalizerRows_images U hU)
  intro i
  rw [hf]
  exact normalizerRows_images V hV i

#print axioms normalizerRows_images
#print axioms normalizer_complete_frame
#print axioms common_actual_frame_generator_eq
#print axioms normalizer_same_frame_all_complex
#print axioms normalizer_same_frame_reference
end SixBirdsBH.Evaporation.NormalizerFrames
