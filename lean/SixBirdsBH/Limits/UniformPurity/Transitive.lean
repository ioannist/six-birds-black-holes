import SixBirdsBH.Evaporation.FrameSynthesis.Inverse

/-! DRAFT ONLY: no compiler receipt yet. The single-Pauli orbit hinge reuses
actual signed elimination; no frame/orbit/count/transitivity premise. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FrameSynthesis
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Single-row SAME-W normalization, including its Hermitian sign. No
anticommuting partner and no completion of a symplectic frame are required. -/
theorem signed_noncentral_to_z (c : W) (p : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hn:p.binary≠0) :
    ∃ word : List (CliffordGate W),pauliAfter word p=inputZ c := by
  obtain ⟨a,ha⟩ := exists_binary_to_z c p.binary hn
  let u := pauliAfter a p
  have hu : u.binary=(inputZ c).binary := by
    rw [← wordBinary_actual,ha]
    exact (inputAxis_binary (true,c)).symm
  have hur : u.phaseIndex=0 ∨ u.phaseIndex=2 :=
    signed_axis_phase c u true (pauliAfter_hermitian a p hp) hu
  have hue : u=rephase u.phaseIndex (inputZ c) := pauli_eq_of_binary_phase u _ hu rfl
  refine ⟨a++signWord c u.phaseIndex 0,?_⟩
  rw [pauliAfter_append]
  change pauliAfter _ u=_
  rw [hue]
  exact (signWord_axes c u.phaseIndex 0 hur (Or.inl rfl)).1

/-- Transitivity is earned by literal native words and inverse chronology,
retaining the exact sign (not merely an unsigned label orbit). -/
theorem signed_noncentral_transitive (c : W) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) :
    ∃ word : List (CliffordGate W),pauliAfter word p=q := by
  obtain ⟨a,ha⟩ := signed_noncentral_to_z c p hp hnp
  obtain ⟨b,hb⟩ := signed_noncentral_to_z c q hq hnq
  refine ⟨a++inverseWord b,?_⟩
  rw [pauliAfter_append,ha,← hb]
  exact inverseWord_return b q

theorem actual_noncentral_transitive (c : W) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hnp:p.binary≠0) (hnq:q.binary≠0) :
    ∃ word : List (CliffordGate W),
      conjugate (cliffordCircuitMatrix word) p.matrix=q.matrix := by
  obtain ⟨word,hw⟩ := signed_noncentral_transitive c p q hp hq hnp hnq
  exact ⟨word,by rw [conjugate,pauliAfter_matrix,hw]⟩

#print axioms signed_noncentral_to_z
#print axioms signed_noncentral_transitive
#print axioms actual_noncentral_transitive
end SixBirdsBH.Limits.UniformPurity
