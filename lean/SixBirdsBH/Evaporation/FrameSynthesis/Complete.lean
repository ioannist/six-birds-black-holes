import SixBirdsBH.Evaporation.FrameSynthesis.Relabel

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Ancilla-free finite signed symplectic elimination. The witness is a literal
chronological native word on exactly W, and equality retains every Pauli phase. -/
theorem complete_frame_normalization (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ∃ word : List (CliffordGate W),∀i,pauliAfter word (rows i)=inputAxis i := by
  classical
  let P := fun A : Type _=>∀[Fintype A][DecidableEq A],
    ∀ rows : FrameIndex A→Pauli A,ValidSignedFrame rows→
      ∃ word : List (CliffordGate A),∀i,pauliAfter word (rows i)=inputAxis i
  have hP : P W := by
    apply Finite.induction_empty_option (P:=P)
    · intro A B e hA _ _ rr hh
      letI : Fintype A := Fintype.ofEquiv B e.symm
      let aa : FrameIndex A→Pauli A := fun i=>(rr (i.1,e i.2)).relabel e.symm
      have hvA : ValidSignedFrame aa := relabel_frame_valid e.symm rr hh
      obtain ⟨word,hw⟩ := hA aa hvA
      refine ⟨word.map (CliffordGate.map e.toEmbedding),?_⟩
      intro i
      let j : FrameIndex A := (i.1,e.symm i.2)
      have hin : (aa j).relabel e=rr i := by
        apply Pauli.ext_labels
        · simp [aa,j,Pauli.relabel]
        all_goals intro v; simp [aa,j,Pauli.relabel]
      calc
        _=pauliAfter (word.map (CliffordGate.map e.toEmbedding)) ((aa j).relabel e) := by rw [hin]
        _=(pauliAfter word (aa j)).relabel e := word_relabel e word (aa j)
        _=(inputAxis j).relabel e := by rw [hw]
        _=inputAxis i := by simpa [j] using relabel_inputAxis e j
    · intro _ _ rr hh
      refine ⟨[],?_⟩
      intro i
      exact i.2.elim
    · intro A _ hA
      let canonicalF : Fintype (Option A) := inferInstance
      let canonicalD : DecidableEq (Option A) := inferInstance
      intro actualF actualD
      have hf : actualF=canonicalF := Subsingleton.elim _ _
      cases hf
      have hd : actualD=canonicalD := Subsingleton.elim _ _
      cases hd
      intro rr hh
      obtain ⟨a,ha,hb,ht,hzero⟩ := frame_head_reduction rr hh none
      let post : FrameIndex (Option A)→Pauli (Option A) := fun i=>pauliAfter a (rr i)
      let tail : FrameIndex A→Pauli A := fun i=>trim (post (i.1,some i.2))
      have hz : ∀i : FrameIndex A,(post (i.1,some i.2)).x none=false ∧
          (post (i.1,some i.2)).z none=false := by
        intro i
        exact hzero (i.1,some i.2) (by simp)
      have hvT : ValidSignedFrame tail := trim_frame_valid post ht hz
      obtain ⟨b,hw⟩ := hA tail hvT
      refine ⟨a++liftRest b,?_⟩
      rintro ⟨s,o⟩
      rw [pauliAfter_append]
      cases o with
      | none =>
        cases s
        · rw [ha]; simpa [inputAxis] using liftRest_fixes_head b false
        · rw [hb]; simpa [inputAxis] using liftRest_fixes_head b true
      | some v =>
        have he : extend (tail (s,v))=post (s,some v) :=
          extend_trim _ (hz (s,v)).1 (hz (s,v)).2
        change pauliAfter (liftRest b) (post (s,some v))=inputAxis (s,some v)
        rw [←he,liftRest_extend,hw]
        exact extend_inputAxis (s,v)
  exact hP rows hv

/-- Full all-input matrix normalization, on the unchanged physical carrier. -/
theorem complete_frame_actual_normalization (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ∃ word : List (CliffordGate W),∀i,
      conjugate (cliffordCircuitMatrix word) (rows i).matrix=(inputAxis i).matrix := by
  obtain ⟨word,hw⟩ := complete_frame_normalization rows hv
  exact ⟨word,fun i=>by rw [conjugate,pauliAfter_matrix,hw]⟩

#print axioms complete_frame_normalization
#print axioms complete_frame_actual_normalization
end SixBirdsBH.Evaporation.FrameSynthesis
