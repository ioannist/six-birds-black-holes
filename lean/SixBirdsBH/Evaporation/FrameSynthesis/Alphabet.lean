import SixBirdsBH.Evaporation.FrameSynthesis.Inverse

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

def HSCX : CliffordGate W→Prop
  | .single .h _ | .single .s _ | .cx _ _ _=>True
  | _=>False

def expandGate : CliffordGate W→List (CliffordGate W)
  | .single .h c=>[.single .h c]
  | .single .s c=>[.single .s c]
  | .single .sdg c=>[.single .s c,.single .s c,.single .s c]
  | .single .x c=>[.single .h c,.single .s c,.single .s c,.single .h c]
  | .single .z c=>[.single .s c,.single .s c]
  | .cx c t h=>[.cx c t h]

def expandWord (word : List (CliffordGate W)) : List (CliffordGate W) :=
  word.flatMap expandGate

theorem expandGate_return (g : CliffordGate W) (p : Pauli W) :
    pauliAfter (expandGate g) p=g.updatePauli p := by
  cases g with
  | single g c =>
    cases g <;> cases hx:p.x c <;> cases hz:p.z c <;> apply Pauli.ext_labels
    all_goals try {intro w; by_cases hw:w=c <;> simp [expandGate,pauliAfter,
      CliffordGate.updatePauli_eq_updateBits,CliffordGate.updateBits,
      SingleClifford.update,hx,hz,hw]}
    all_goals apply Fin.ext
    all_goals simp [expandGate,pauliAfter,CliffordGate.updatePauli_eq_updateBits,
      CliffordGate.updateBits,SingleClifford.update,hx,hz,phaseAdd]
    all_goals have hr := p.phaseIndex.isLt; omega
  | cx c t hct => rfl

theorem expandWord_return (word : List (CliffordGate W)) (p : Pauli W) :
    pauliAfter (expandWord word) p=pauliAfter word p := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [expandWord,List.flatMap_cons,pauliAfter_append,expandGate_return,pauliAfter]
    exact ih (g.updatePauli p)

theorem expandGate_syntax (g : CliffordGate W) : ∀ h∈expandGate g,HSCX h := by
  cases g with
  | single g c => cases g <;> simp [expandGate,HSCX]
  | cx c t hct => simp [expandGate,HSCX]

theorem expandWord_syntax (word : List (CliffordGate W)) :
    ∀g∈expandWord word,HSCX g := by
  intro g hg
  obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
  exact expandGate_syntax a g hg

/-- Literal H/S/CX realization of every complete signed frame, with no extra
wire. This is coverage only: no size bound or canonical runtime is claimed. -/
theorem complete_frame_hscx_realization (rows : FrameIndex W→Pauli W)
    (hv:ValidSignedFrame rows) :
    ∃ word : List (CliffordGate W),(∀g∈word,HSCX g) ∧
      ∀i,pauliAfter word (inputAxis i)=rows i := by
  obtain ⟨a,ha⟩ := complete_frame_realization rows hv
  exact ⟨expandWord a,expandWord_syntax a,fun i=>by rw [expandWord_return,ha]⟩

#print axioms expandGate_return
#print axioms expandWord_return
#print axioms expandWord_syntax
#print axioms complete_frame_hscx_realization
end SixBirdsBH.Evaporation.FrameSynthesis
