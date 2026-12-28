import SixBirdsBH.Prediction.QuantumPrefixSplit.Cut

/-! UNCOMPILED actual channel representative return on the WHOLE original
reference-correlated source. No basis-state-only replacement for identity.
-/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.UniformNormalizerChannels

def identityHoleChannel : PhysicalNormalizerChannel (Fin 2) :=
  normalizerChannel 1 identity_isWireClifford

def futureChannelWord (C : PhysicalNormalizerChannel (Fin 2)) : List (CliffordGate (Fin 2)) :=
  frameWord (frameChannelEquiv.symm C)

/-- Actual identity physical channel, chosen actual native word, every full
reference-correlated density. No assertion that the chosen word is empty. -/
theorem identity_word_reference (R : Type*) [Fintype R] [DecidableEq R]
    (ρ : Density (R × Basis (Fin 2))) :
    ρ.encode ((1 : CMatrix R _) ⊗ₖ cliffordCircuitMatrix (futureChannelWord identityHoleChannel))
      (local_product_isometry _ _ (by simp [IsEncoding]) (cliffordCircuit_isClifford _).1) = ρ := by
  have hf : frameChannelEquiv.symm identityHoleChannel =
      normalizerFrame (1 : CMatrix (Basis (Fin 2)) _) identity_isWireClifford :=
    frameChannel_inverse_of_normalizer _ _
  have h := frameWord_reference_of_normalizer (1 : CMatrix (Basis (Fin 2)) _)
    identity_isWireClifford R ρ
  rw [← hf,isometryFamily_reference,isometryFamily_reference] at h
  apply density_ext
  have hm := congrArg Density.matrix h.symm
  simpa only [Density.encode,Matrix.one_kronecker_one,Matrix.conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one,futureChannelWord] using hm

theorem identity_pair_reference (ρ : Density FourSource) :
    ρ.encode ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ
      relocate pairBasis (cliffordCircuitMatrix (futureChannelWord identityHoleChannel)))
      (local_product_isometry _ _ (by simp [IsEncoding])
        (relocate_isometry _ _ (cliffordCircuit_isClifford _).1)) = ρ := by
  let e : FourSource ≃ ((Qubit × Qubit) × Basis (Fin 2)) :=
    Equiv.prodCongr (Equiv.refl _) pairBasis.symm
  have h := congrArg (fun σ => σ.reindex e.symm)
    (identity_word_reference (Qubit × Qubit) (ρ.reindex e))
  dsimp only at h
  rw [density_reindex_encode] at h
  simp only [density_reindex_symm] at h
  have hu : relocate e.symm ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ
      cliffordCircuitMatrix (futureChannelWord identityHoleChannel)) =
      (1 : CMatrix (Qubit × Qubit) _) ⊗ₖ
        relocate pairBasis (cliffordCircuitMatrix (futureChannelWord identityHoleChannel)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [relocate,e,Matrix.kronecker_apply,Matrix.one_apply]
  apply density_ext
  have hm := congrArg Density.matrix h
  simpa only [Density.encode,hu] using hm

def currentFull (preWord : List (CliffordGate (Fin 3))) : Density FourSource :=
  ((prefixSchedule preWord []).state prefixInput 1).reindex
    (numericStateChart.trans holeActionChart)

/-- Actual original source after an arbitrary legal first word, not a
caller-supplied current state criterion. All original Ref correlations remain. -/
theorem next_full_general (preWord : List (CliffordGate (Fin 3)))
    (future : List (CliffordGate (Fin 2))) :
    ((prefixSchedule preWord future).state prefixInput 2).reindex
      (numericStateChart.trans holeActionChart) =
      (currentFull preWord).encode
        ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future))
        (local_product_isometry _ _ (by simp [IsEncoding])
          (relocate_isometry _ _ (cliffordCircuit_isClifford _).1)) := by
  let preU := cliffordCircuitMatrix (preWord.map (CliffordGate.map (physicalEmbedding 3 4 (by decide))))
  let postU := cliffordCircuitMatrix (future.map (CliffordGate.map futureNumeric))
  let σ := originalQuantum 3 1 0 (by decide) 0
  have hc : (σ.encode preU (cliffordCircuit_isClifford _).1).reindex holeActionChart = currentFull preWord := by
    unfold currentFull
    rw [← density_reindex_trans,original_numeric_state]
    simp only [legalPrefix,compiled_first]
    rfl
  have hpre : relocate holeActionChart (preU*σ.matrix*preUᴴ) = (currentFull preWord).matrix :=
    congrArg Density.matrix hc
  rw [← density_reindex_trans,original_numeric_state]
  apply density_ext
  change relocate holeActionChart
      (cliffordCircuitMatrix (legalPrefix (prefixSchedule preWord future) 2 (by decide)) *
        σ.matrix * (cliffordCircuitMatrix (legalPrefix (prefixSchedule preWord future) 2 (by decide)))ᴴ) = _
  rw [legal_second_word,cliffordCircuit_append]
  change relocate holeActionChart ((postU*preU)*σ.matrix*(postU*preU)ᴴ) =
      ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future)) *
        (currentFull preWord).matrix *
          ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future))ᴴ
  calc
    _ = relocate holeActionChart (postU*(preU*σ.matrix*preUᴴ)*postUᴴ) := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = relocate holeActionChart postU *
        relocate holeActionChart (preU*σ.matrix*preUᴴ) *
        (relocate holeActionChart postU)ᴴ := by
      rw [relocate_mul,relocate_mul,relocate_adjoint]
    _ = relocate holeActionChart postU * (currentFull preWord).matrix *
        (relocate holeActionChart postU)ᴴ := by rw [hpre]
    _ = _ := by rw [show relocate holeActionChart postU =
        (1 : CMatrix (Qubit × Qubit) _) ⊗ₖ relocate pairBasis (cliffordCircuitMatrix future) from
          future_operator_chart future]

/-- Same WHOLE actual state for a native realizer of the identity channel and
for the empty future word, after ANY first legal prefix on the original source. -/
theorem identity_channel_state (preWord : List (CliffordGate (Fin 3))) :
    (prefixSchedule preWord (futureChannelWord identityHoleChannel)).state prefixInput 2 =
      (prefixSchedule preWord []).state prefixInput 2 := by
  apply density_reindex_injective (numericStateChart.trans holeActionChart)
  rw [next_full_general,next_full_general,identity_pair_reference]
  apply density_ext
  simp [Density.encode,cliffordCircuitMatrix,relocate_one,Matrix.one_kronecker_one]

theorem identity_channel_entropy (preWord : List (CliffordGate (Fin 3))) :
    (prefixSchedule preWord (futureChannelWord identityHoleChannel)).entropy prefixInput 2 =
      (prefixSchedule preWord []).entropy prefixInput 2 := by
  change renyiTwoBits (((prefixSchedule preWord (futureChannelWord identityHoleChannel)).state prefixInput 2).reindex
      (LegalSchedule.chart (E:=Fin 1) prefixOrder 2)).marginalRight =
    renyiTwoBits (((prefixSchedule preWord []).state prefixInput 2).reindex
      (LegalSchedule.chart (E:=Fin 1) prefixOrder 2)).marginalRight
  rw [identity_channel_state]

#print axioms identity_word_reference
#print axioms identity_pair_reference
#print axioms next_full_general
#print axioms identity_channel_state
#print axioms identity_channel_entropy
end SixBirdsBH.Prediction.QuantumPrefixSplit
