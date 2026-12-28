import SixBirdsBH.Decoding.RuntimeRecord.Realized

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Decoding.LiteralNative
variable {W R B : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Nonempty R] [Fintype B] [DecidableEq B]

/-- Actual terminal program history is a complete basis outcome, not an oracle. -/
theorem terminal_reference_entry (q : W) (layers : List (GateLayer W))
    (decode : Basis W→B) (ρ : Density (R×Basis W)) (r s : R) (b c : B) :
    (((readoutFamily (multiProgram (terminalZProgram q layers))
      (decode ∘ terminalZOutcome q layers)).withReference R).apply ρ).matrix (r,b) (s,c)=
      if b=c then ∑x : Basis W,if decode x=b then
        (layerWordMatrix layers*referenceBlock ρ r s*(layerWordMatrix layers)ᴴ) x x else 0 else 0 := by
  rw [readout_reference_entry]
  simp only [Function.comp_apply,terminal_branch_trace]
  by_cases hbc:b=c
  · simp only [if_pos hbc]
    exact (terminalZOutcome q layers).sum_comp
      (fun x=>if decode x=b then
        (layerWordMatrix layers*referenceBlock ρ r s*(layerWordMatrix layers)ᴴ) x x else 0)
  · simp only [if_neg hbc]

/-- Encode every reference block by the actual same local unitary. -/
theorem reference_encoded_block (U : CMatrix (Basis W) _) (hU : IsEncoding U)
    (ρ : Density (R×Basis W)) (r s : R) :
    referenceBlock (ρ.encode ((1 : CMatrix R R) ⊗ₖ U)
      (local_product_isometry 1 U (by simp [IsEncoding]) hU)) r s=
      U*referenceBlock ρ r s*Uᴴ := by
  have h := (isometryFamily U hU).referenceBlock_apply ρ r s
  rw [isometryFamily_reference] at h
  simpa only [krausMap,isometryFamily,Fintype.sum_unique] using h.symm

/-- The actual gate-prefix+fullZ/freehandler equals fullZ after that same prefix,
including retained arbitrary reference coherences and discarded quantum outputs. -/
theorem terminal_reference_after_prefix (q : W) (layers : List (GateLayer W))
    (decode : Basis W→B) (ρ : Density (R×Basis W)) :
    ((readoutFamily (multiProgram (terminalZProgram q layers))
      (decode ∘ terminalZOutcome q layers)).withReference R).apply ρ=
    ((fullZReadoutFamily q decode).withReference R).apply
      (ρ.encode ((1 : CMatrix R R) ⊗ₖ layerWordMatrix layers)
        (local_product_isometry 1 _ (by simp [IsEncoding]) (layer_word_isometry layers))) := by
  apply density_ext
  ext ⟨r,b⟩ ⟨s,c⟩
  rw [terminal_reference_entry,fullZ_reference_entry]
  have h := reference_encoded_block (layerWordMatrix layers) (layer_word_isometry layers) ρ r s
  simp only [referenceBlock] at h
  simp_rw [←h]
  rfl

#print axioms terminal_reference_entry
#print axioms reference_encoded_block
#print axioms terminal_reference_after_prefix
end SixBirdsBH.Decoding.RuntimeRecord
