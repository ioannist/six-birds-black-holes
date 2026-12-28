import SixBirdsBH.Evaporation.NormalizerFrames.Return

/-! Direct normalizer/census return. The finite ALL-valid-frame coverage and
actual representative-word image equations remain explicit census obligations.
Neither is replaced by naming a generated orbit a normalizer group. -/
noncomputable section
open scoped BigOperators Matrix Kronecker CharTwo
namespace SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.GeneratorFaithfulness
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I]

theorem complete_frame_word_realizer (words : I → List (CliffordGate W))
    (frames : I → FrameIndex W → Pauli W)
    (hword : ∀ i q,conjugate (cliffordCircuitMatrix (words i)) (inputAxis q).matrix=(frames i q).matrix)
    (hcover : ∀ rows : FrameIndex W → Pauli W,ValidSignedFrame rows → ∃ i,frames i=rows)
    (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) :
    ∃ i,GeneratorImageEq U (cliffordCircuitMatrix (words i)) := by
  obtain ⟨i,hi⟩ := hcover (normalizerRows U hU) (normalizer_complete_frame U hU).1
  refine ⟨i,common_actual_frame_generator_eq U (cliffordCircuitMatrix (words i))
    (normalizerRows U hU) (normalizerRows_images U hU) ?_⟩
  intro q
  rw [←hi]
  exact hword i q

/-- Every FULL physical normalizer is covered as an ALL-complex-matrix channel
once actual finite word realizers cover every independently valid signed frame. -/
theorem normalizer_census_all_complex (words : I → List (CliffordGate W))
    (frames : I → FrameIndex W → Pauli W)
    (hword : ∀ i q,conjugate (cliffordCircuitMatrix (words i)) (inputAxis q).matrix=(frames i q).matrix)
    (hcover : ∀ rows : FrameIndex W → Pauli W,ValidSignedFrame rows → ∃ i,frames i=rows)
    (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) :
    ∃ i,∀ P : CMatrix (Basis W) (Basis W),
      U*P*Uᴴ=cliffordCircuitMatrix (words i)*P*(cliffordCircuitMatrix (words i))ᴴ := by
  obtain ⟨i,hg⟩ := complete_frame_word_realizer words frames hword hcover U hU
  exact ⟨i,generator_eq_all_complex U _ hU.1 (cliffordCircuit_isClifford (words i)).1 hg⟩

/-- The SAME word index works for every input matrix and every density on the
entire fixed arbitrary-reference carrier, with all correlations retained. -/
theorem normalizer_census_complete_channel {R : Type*} [Fintype R] [DecidableEq R]
    (words : I → List (CliffordGate W)) (frames : I → FrameIndex W → Pauli W)
    (hword : ∀ i q,conjugate (cliffordCircuitMatrix (words i)) (inputAxis q).matrix=(frames i q).matrix)
    (hcover : ∀ rows : FrameIndex W → Pauli W,ValidSignedFrame rows → ∃ i,frames i=rows)
    (U : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) :
    ∃ i,(∀ P : CMatrix (Basis W) (Basis W),
      U*P*Uᴴ=cliffordCircuitMatrix (words i)*P*(cliffordCircuitMatrix (words i))ᴴ) ∧
      ∀ ρ : Density (R × Basis W),((isometryFamily U hU.1).withReference R).apply ρ=
        ((isometryFamily (cliffordCircuitMatrix (words i))
          (cliffordCircuit_isClifford (words i)).1).withReference R).apply ρ := by
  obtain ⟨i,hg⟩ := complete_frame_word_realizer words frames hword hcover U hU
  exact ⟨i,generator_eq_all_complex U _ hU.1 (cliffordCircuit_isClifford (words i)).1 hg,
    fun ρ=>generator_eq_reference_density U _ hU.1 (cliffordCircuit_isClifford (words i)).1 hg ρ⟩

#print axioms complete_frame_word_realizer
#print axioms normalizer_census_all_complex
#print axioms normalizer_census_complete_channel
end SixBirdsBH.Evaporation.NormalizerFrames
