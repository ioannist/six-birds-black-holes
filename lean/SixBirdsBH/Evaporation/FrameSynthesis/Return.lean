import SixBirdsBH.Evaporation.FrameSynthesis.Alphabet
import SixBirdsBH.Evaporation.NormalizerFrames.Return

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- ALL actual unitary Pauli normalizers are represented projectively by literal
H/S/CX words on the SAME finite W. The signed frame is earned by P104 and
realized here; this theorem does not receive a census/coverage oracle. -/
theorem normalizer_hscx_generator_realization (U : CMatrix (Basis W) (Basis W))
    (hU:IsWireClifford U) :
    ∃ word : List (CliffordGate W),(∀g∈word,HSCX g) ∧
      GeneratorImageEq U (cliffordCircuitMatrix word) := by
  obtain ⟨word,hs,hw⟩ := complete_frame_hscx_realization (normalizerRows U hU)
    (normalizer_complete_frame U hU).1
  refine ⟨word,hs,?_⟩
  apply common_actual_frame_generator_eq U (cliffordCircuitMatrix word)
    (normalizerRows U hU) (normalizerRows_images U hU)
  intro i
  rw [conjugate,pauliAfter_matrix,hw]

/-- Equality on EVERY complex matrix, rather than on selected states. Empty W
is included in the construction and the actual tomography return. -/
theorem normalizer_hscx_complete_channel (U : CMatrix (Basis W) (Basis W))
    (hU:IsWireClifford U) :
    ∃ word : List (CliffordGate W),(∀g∈word,HSCX g) ∧
      ∀ P : CMatrix (Basis W) (Basis W),
        U*P*Uᴴ=cliffordCircuitMatrix word*P*(cliffordCircuitMatrix word)ᴴ := by
  obtain ⟨word,hs,hg⟩ := normalizer_hscx_generator_realization U hU
  exact ⟨word,hs,generator_eq_all_complex U _ hU.1 (cliffordCircuit_isClifford word).1 hg⟩

/-- ONE literal word gives the same full state on an arbitrary correlated
reference. The word is chosen before the reference and input, not per input. -/
theorem normalizer_hscx_reference_channel (U : CMatrix (Basis W) (Basis W))
    (hU:IsWireClifford U) :
    ∃ word : List (CliffordGate W),(∀g∈word,HSCX g) ∧
      ∀ (R : Type*) [Fintype R] [DecidableEq R] (ρ : Density (R × Basis W)),
        ((isometryFamily U hU.1).withReference R).apply ρ=
          ((isometryFamily (cliffordCircuitMatrix word)
            (cliffordCircuit_isClifford word).1).withReference R).apply ρ := by
  obtain ⟨word,hs,hg⟩ := normalizer_hscx_generator_realization U hU
  exact ⟨word,hs,fun _ _ _ ρ=>generator_eq_reference_density U _ hU.1
    (cliffordCircuit_isClifford word).1 hg ρ⟩

#print axioms normalizer_hscx_generator_realization
#print axioms normalizer_hscx_complete_channel
#print axioms normalizer_hscx_reference_channel
end SixBirdsBH.Evaporation.FrameSynthesis
