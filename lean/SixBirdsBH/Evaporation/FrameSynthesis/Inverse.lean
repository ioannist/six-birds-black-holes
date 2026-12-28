import SixBirdsBH.Evaporation.FrameSynthesis.Complete

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

def inverseSingle : SingleClifford→SingleClifford
  | .h=>.h | .s=>.sdg | .sdg=>.s | .x=>.x | .z=>.z

def inverseGate : CliffordGate W→CliffordGate W
  | .single g c=>.single (inverseSingle g) c
  | .cx c t h=>.cx c t h

theorem inverseGate_return (g : CliffordGate W) (p : Pauli W) :
    (inverseGate g).updatePauli (g.updatePauli p)=p := by
  rw [CliffordGate.updatePauli_eq_updateBits,CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g c =>
    cases g <;> cases hx:p.x c <;> cases hz:p.z c <;> apply Pauli.ext_labels
    all_goals try {intro w; by_cases hw:w=c <;> simp [inverseGate,inverseSingle,
      CliffordGate.updateBits,SingleClifford.update,hx,hz,hw]}
    all_goals apply Fin.ext
    all_goals simp [inverseGate,inverseSingle,CliffordGate.updateBits,
      SingleClifford.update,hx,hz,phaseAdd]
    all_goals have hr := p.phaseIndex.isLt; omega
  | cx c t hct =>
    have htc : t≠c := Ne.symm hct
    apply Pauli.ext_labels
    · rfl
    all_goals intro w; by_cases hc:w=c <;> by_cases ht:w=t <;>
      simp_all [inverseGate,CliffordGate.updateBits,Bool.xor_assoc]

def inverseWord : List (CliffordGate W)→List (CliffordGate W)
  | []=>[]
  | g::gs=>inverseWord gs++[inverseGate g]

theorem inverseWord_return (word : List (CliffordGate W)) (p : Pauli W) :
    pauliAfter (inverseWord word) (pauliAfter word p)=p := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [inverseWord,pauliAfter,pauliAfter_append,ih]
    exact inverseGate_return g p

/-- Every complete signed frame is REALIZED by an actual word, with no extra
wire and with a single common word for all 2n signed generator equations. -/
theorem complete_frame_realization (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ∃ word : List (CliffordGate W),∀i,pauliAfter word (inputAxis i)=rows i := by
  obtain ⟨a,ha⟩ := complete_frame_normalization rows hv
  refine ⟨inverseWord a,?_⟩
  intro i
  rw [←ha i]
  exact inverseWord_return a (rows i)

theorem complete_frame_actual_realization (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ∃ word : List (CliffordGate W),∀i,
      conjugate (cliffordCircuitMatrix word) (inputAxis i).matrix=(rows i).matrix := by
  obtain ⟨word,hw⟩ := complete_frame_realization rows hv
  exact ⟨word,fun i=>by rw [conjugate,pauliAfter_matrix,hw]⟩

#print axioms inverseGate_return
#print axioms inverseWord_return
#print axioms complete_frame_realization
#print axioms complete_frame_actual_realization
end SixBirdsBH.Evaporation.FrameSynthesis
