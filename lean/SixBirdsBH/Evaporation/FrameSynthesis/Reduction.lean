import SixBirdsBH.Evaporation.FrameSynthesis.Signed

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem hadamard_axes (c : W) :
    pauliAfter [.single .h c] (inputZ c)=inputX c ∧
    pauliAfter [.single .h c] (inputX c)=inputZ c := by
  constructor <;> apply Pauli.ext_labels
  all_goals try {intro w; by_cases hw:w=c <;> simp [pauliAfter,
    CliffordGate.updatePauli_eq_updateBits,CliffordGate.updateBits,
    SingleClifford.update,inputZ,inputX,hw]}
  all_goals apply Fin.ext
  all_goals simp [pauliAfter,CliffordGate.updatePauli_eq_updateBits,
    CliffordGate.updateBits,SingleClifford.update,inputZ,inputX,phaseAdd]

theorem signed_pair_to_xz (c : W) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hpq:labelPairing p.binary q.binary=1) :
    ∃ word : List (CliffordGate W),pauliAfter word p=inputX c ∧
      pauliAfter word q=inputZ c := by
  obtain ⟨a,ha,hb⟩ := signed_pair_to_zx c p q hp hq hpq
  exact ⟨a++[.single .h c],by rw [pauliAfter_append,ha];exact (hadamard_axes c).1,
    by rw [pauliAfter_append,hb];exact (hadamard_axes c).2⟩

/-- Both exact matrix identities use the SAME actual native word. -/
theorem signed_pair_actual_matrix (c : W) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hpq:labelPairing p.binary q.binary=1) :
    ∃ word : List (CliffordGate W),
      conjugate (cliffordCircuitMatrix word) p.matrix=(inputX c).matrix ∧
      conjugate (cliffordCircuitMatrix word) q.matrix=(inputZ c).matrix := by
  obtain ⟨word,ha,hb⟩ := signed_pair_to_xz c p q hp hq hpq
  exact ⟨word,by rw [conjugate,pauliAfter_matrix,ha],
    by rw [conjugate,pauliAfter_matrix,hb]⟩

theorem transformed_frame_valid (rows : FrameIndex W→Pauli W) (hv:ValidSignedFrame rows)
    (word : List (CliffordGate W)) : ValidSignedFrame (fun i=>pauliAfter word (rows i)) := by
  constructor
  · intro i
    apply hermitian_phase_parity
    exact pauliAfter_hermitian word (rows i) (phase_parity_hermitian (rows i) (hv.1 i))
  · intro i j
    rw [←wordBinary_actual,←wordBinary_actual,wordBinary_pairing]
    exact hv.2 i j

/-- Exact canonical-Gram commutation forces both bits to vanish on the
established head wire; no support recognition assumption is supplied. -/
theorem commuting_head_bits (c : W) (p : Pauli W)
    (hx:labelPairing p.binary (inputX c).binary=0)
    (hz:labelPairing p.binary (inputZ c).binary=0) : p.x c=false ∧ p.z c=false := by
  have hix : (inputX c).binary=xLabel c := inputAxis_binary (false,c)
  have hiz : (inputZ c).binary=zLabel c := inputAxis_binary (true,c)
  rw [hix,pairing_x_right] at hx
  rw [hiz,pairing_z_right] at hz
  constructor
  · apply bitValue_injective; exact hz
  · apply bitValue_injective; exact hx

/-- Head-pair reduction for an arbitrary complete signed frame. Other rows
really lose their head support, providing the smaller-carrier induction input. -/
theorem frame_head_reduction (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) (c : W) :
    ∃ word : List (CliffordGate W),
      pauliAfter word (rows (false,c))=inputX c ∧
      pauliAfter word (rows (true,c))=inputZ c ∧
      ValidSignedFrame (fun i=>pauliAfter word (rows i)) ∧
      ∀ i,i.2≠c → (pauliAfter word (rows i)).x c=false ∧
        (pauliAfter word (rows i)).z c=false := by
  have hp := phase_parity_hermitian (rows (false,c)) (hv.1 (false,c))
  have hq := phase_parity_hermitian (rows (true,c)) (hv.1 (true,c))
  have hg : labelPairing (rows (false,c)).binary (rows (true,c)).binary=1 := by
    simpa [axisGram] using hv.2 (false,c) (true,c)
  obtain ⟨word,hx,hz⟩ := signed_pair_to_xz c _ _ hp hq hg
  have ht := transformed_frame_valid rows hv word
  refine ⟨word,hx,hz,ht,?_⟩
  intro i hi
  apply commuting_head_bits c
  · have h := ht.2 i (false,c)
    dsimp only at h
    rw [hx] at h
    simpa [axisGram,hi] using h
  · have h := ht.2 i (true,c)
    dsimp only at h
    rw [hz] at h
    simpa [axisGram,hi] using h

#print axioms signed_pair_to_xz
#print axioms signed_pair_actual_matrix
#print axioms transformed_frame_valid
#print axioms commuting_head_bits
#print axioms frame_head_reduction
end SixBirdsBH.Evaporation.FrameSynthesis
