import SixBirdsBH.Evaporation.FrameSynthesis.Reduction
import SixBirdsBH.Evaporation.GateTransport

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

def extend (p : Pauli W) : Pauli (Option W) :=
  ⟨p.phaseIndex,fun o=>o.elim false p.x,fun o=>o.elim false p.z⟩
def trim (p : Pauli (Option W)) : Pauli W :=
  ⟨p.phaseIndex,fun w=>p.x (some w),fun w=>p.z (some w)⟩
def someEmbedding : W ↪ Option W := ⟨some,Option.some_injective W⟩
def liftRest (word : List (CliffordGate W)) : List (CliffordGate (Option W)) :=
  word.map (CliffordGate.map someEmbedding)

theorem extend_trim (p : Pauli (Option W)) (hx:p.x none=false) (hz:p.z none=false) :
    extend (trim p)=p := by
  apply Pauli.ext_labels
  · rfl
  all_goals intro w; cases w <;> simp [extend,trim,hx,hz]

theorem overlap_trim (p : Pauli (Option W)) (hx:p.x none=false) :
    overlapCount p=overlapCount (trim p) := by
  simp only [overlapCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fintype.sum_option]
  simp [trim,hx]

theorem pairing_trim (p q : Pauli (Option W)) (hx:p.x none=false) (hz:p.z none=false) :
    labelPairing (trim p).binary (trim q).binary=labelPairing p.binary q.binary := by
  simp only [labelPairing_apply,dotProduct,Pauli.binary,trim]
  rw [Fintype.sum_option,Fintype.sum_option]
  simp [hx,hz,bitValue]

theorem trim_frame_valid (rows : FrameIndex (Option W)→Pauli (Option W))
    (hv:ValidSignedFrame rows)
    (h0:∀i : FrameIndex W,(rows (i.1,some i.2)).x none=false ∧ (rows (i.1,some i.2)).z none=false) :
    ValidSignedFrame (fun i : FrameIndex W=>trim (rows (i.1,some i.2))) := by
  constructor
  · intro i
    have h := hv.1 (i.1,some i.2)
    rw [overlap_trim _ (h0 i).1] at h
    exact h
  · intro i j
    rw [pairing_trim _ _ (h0 i).1 (h0 i).2,hv.2]
    simp [axisGram]

theorem update_extend (g : CliffordGate W) (p : Pauli W) :
    (g.map someEmbedding).updatePauli (extend p)=extend (g.updatePauli p) := by
  rw [CliffordGate.updatePauli_eq_updateBits,CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g q =>
    apply Pauli.ext_labels
    · rfl
    all_goals intro w; cases w <;> simp [CliffordGate.map,someEmbedding,
      CliffordGate.updateBits,extend]
  | cx c t hct =>
    apply Pauli.ext_labels
    · rfl
    all_goals intro w; cases w <;> simp [CliffordGate.map,someEmbedding,
      CliffordGate.updateBits,extend]

theorem liftRest_extend (word : List (CliffordGate W)) (p : Pauli W) :
    pauliAfter (liftRest word) (extend p)=extend (pauliAfter word p) := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [liftRest,List.map_cons,pauliAfter,update_extend]
    exact ih (g.updatePauli p)

theorem lift_gate_fixes_head (g : CliffordGate W) (b : Bool) :
    (g.map someEmbedding).updatePauli (inputAxis (b,none))=inputAxis (b,none) := by
  rw [CliffordGate.updatePauli_eq_updateBits]
  cases g with
  | single g q =>
    cases g <;> cases b <;> apply Pauli.ext_labels
    all_goals try {intro w; cases w <;> simp [CliffordGate.map,someEmbedding,
      CliffordGate.updateBits,inputAxis,inputX,inputZ,SingleClifford.update]}
    all_goals apply Fin.ext
    all_goals simp [CliffordGate.map,someEmbedding,CliffordGate.updateBits,
      inputAxis,inputX,inputZ,SingleClifford.update,phaseAdd]
  | cx c t hct =>
    cases b <;> apply Pauli.ext_labels
    all_goals try rfl
    all_goals intro w; cases w <;> simp [CliffordGate.map,someEmbedding,
      CliffordGate.updateBits,inputAxis,inputX,inputZ]

theorem liftRest_fixes_head (word : List (CliffordGate W)) (b : Bool) :
    pauliAfter (liftRest word) (inputAxis (b,none))=inputAxis (b,none) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    simp only [liftRest,List.map_cons,pauliAfter,lift_gate_fixes_head]
    exact ih

theorem extend_inputAxis (i : FrameIndex W) :
    extend (inputAxis i)=inputAxis (i.1,some i.2) := by
  rcases i with ⟨b,q⟩
  cases b <;> apply Pauli.ext_labels
  all_goals try rfl
  all_goals intro w; cases w <;> simp [extend,inputAxis,inputX,inputZ]

#print axioms trim_frame_valid
#print axioms liftRest_extend
#print axioms liftRest_fixes_head
#print axioms extend_inputAxis
end SixBirdsBH.Evaporation.FrameSynthesis
