import SixBirdsBH.Evaporation.FrameSynthesis.Restriction

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem equiv_coordinate (e : W ≃ V) (v : V) (w : W) : v=e w ↔ e.symm v=w := by
  constructor
  · intro h; rw [h,e.symm_apply_apply]
  · intro h; rw [←e.apply_symm_apply v,h]

theorem update_relabel (e : W ≃ V) (g : CliffordGate W) (p : Pauli W) :
    (g.map e.toEmbedding).updatePauli (p.relabel e)=(g.updatePauli p).relabel e := by
  rw [CliffordGate.updatePauli_eq_updateBits,CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g q =>
    apply Pauli.ext_labels
    · simp [CliffordGate.map,CliffordGate.updateBits,Pauli.relabel]
    all_goals intro w
    all_goals have hq : (w=e q) ↔ e.symm w=q := equiv_coordinate e w q
    all_goals simp [CliffordGate.map,CliffordGate.updateBits,Pauli.relabel,hq]
  | cx c t hct =>
    apply Pauli.ext_labels
    · rfl
    all_goals intro w
    all_goals have hc : (w=e c) ↔ e.symm w=c := equiv_coordinate e w c
    all_goals have ht : (w=e t) ↔ e.symm w=t := equiv_coordinate e w t
    all_goals simp [CliffordGate.map,CliffordGate.updateBits,Pauli.relabel,hc,ht]

theorem word_relabel (e : W ≃ V) (word : List (CliffordGate W)) (p : Pauli W) :
    pauliAfter (word.map (CliffordGate.map e.toEmbedding)) (p.relabel e)=
      (pauliAfter word p).relabel e := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,pauliAfter,update_relabel]
    exact ih (g.updatePauli p)

theorem pairing_relabel (e : W ≃ V) (p q : Pauli W) :
    labelPairing (p.relabel e).binary (q.relabel e).binary=labelPairing p.binary q.binary := by
  have h1 := e.symm.sum_comp (fun w=>bitValue (p.x w)*bitValue (q.z w))
  have h2 := e.symm.sum_comp (fun w=>bitValue (p.z w)*bitValue (q.x w))
  simpa [labelPairing_apply,dotProduct,Pauli.binary,Pauli.relabel] using congrArg₂ (·+·) h1 h2

theorem relabel_frame_valid (e : W ≃ V) (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ValidSignedFrame (fun i : FrameIndex V=>(rows (i.1,e.symm i.2)).relabel e) := by
  constructor
  · intro i
    apply hermitian_phase_parity
    rw [Pauli.relabel_matrix,←relocate_adjoint]
    rw [phase_parity_hermitian _ (hv.1 (i.1,e.symm i.2))]
  · intro i j
    rw [pairing_relabel,hv.2]
    simp [axisGram]

theorem relabel_inputAxis (e : W ≃ V) (i : FrameIndex W) :
    (inputAxis i).relabel e=inputAxis (i.1,e i.2) := by
  rcases i with ⟨b,q⟩
  cases b <;> apply Pauli.ext_labels
  all_goals try rfl
  all_goals intro v; simp [inputAxis,inputX,inputZ,Pauli.relabel,Equiv.symm_apply_eq]

#print axioms word_relabel
#print axioms pairing_relabel
#print axioms relabel_frame_valid
#print axioms relabel_inputAxis
end SixBirdsBH.Evaporation.FrameSynthesis
