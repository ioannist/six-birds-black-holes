import SixBirdsBH.Architecture.SelectiveTomography.Operator

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2600000
variable {P : Type*} [Fintype P] [DecidableEq P]

def emptySelectedProgram (A : Finset P) (hA : ¬A.Nonempty) :
    (word : List (MultiInstruction P)) × (MultiHistory word ≃ Basis (Selected A)) := by
  letI : IsEmpty (Selected A) := ⟨fun q => hA ⟨q.val,q.property⟩⟩
  exact ⟨[],{
    toFun := fun _ => zeroWord _
    invFun := fun _ => PUnit.unit
    left_inv := by intro h; cases h; rfl
    right_inv := by intro b; exact Subsingleton.elim _ _ }⟩

def selectiveProgram (A : Finset P) (s : Selected A → Fin 4) :
    (word : List (MultiInstruction P)) × (MultiHistory word ≃ Basis (Selected A)) :=
  if hA : A.Nonempty then
    ⟨layerInstructions (layers (extendSetting A s))++[selectiveZInstruction A hA],
      (layerFinalOutcome (layers (extendSetting A s)) (selectiveZInstruction A hA)).trans
        (selectiveZOutcome A hA)⟩
  else emptySelectedProgram A hA

theorem selectiveProgram_of_nonempty (A : Finset P) (s : Selected A → Fin 4) (hA : A.Nonempty) :
    selectiveProgram A s=⟨layerInstructions (layers (extendSetting A s))++[selectiveZInstruction A hA],
      (layerFinalOutcome (layers (extendSetting A s)) (selectiveZInstruction A hA)).trans
        (selectiveZOutcome A hA)⟩ := by
  unfold selectiveProgram
  exact dif_pos hA

theorem selectiveProgram_of_empty (A : Finset P) (s : Selected A → Fin 4) (hA : ¬A.Nonempty) :
    selectiveProgram A s=emptySelectedProgram A hA := by
  unfold selectiveProgram
  exact dif_neg hA

def selectiveWord (A : Finset P) (s : Selected A → Fin 4) := (selectiveProgram A s).1
def selectiveOutcome (A : Finset P) (s : Selected A → Fin 4) :
    MultiHistory (selectiveWord A s) ≃ Basis (Selected A) := (selectiveProgram A s).2

theorem local_native_kraus {W : Type*} [Fintype W] [DecidableEq W]
    (s : W → Fin 4) (hw : Nonempty W) (b : Basis W) :
    (multiProgram (nativeWord s)).op ((nativeOutcome s).symm b) ()=
      (basisState b).matrix*layerWordMatrix (layers s) := by
  change (multiProgram (nativeProgram s).1).op ((nativeProgram s).2.symm b) ()=_
  rw [nativeProgram_of_nonempty s hw]
  change programWord MultiInstruction.instrument
    (terminalZProgram (Classical.choice hw) (layers s))
    ((terminalZOutcome (Classical.choice hw) (layers s)).symm b)=_
  unfold terminalZProgram terminalZOutcome
  rw [layer_final_word,Equiv.apply_symm_apply,allZ_operator]

theorem local_empty_kraus {W : Type*} [Fintype W] [DecidableEq W] [IsEmpty W]
    (s : W → Fin 4) (b : Basis W) :
    (multiProgram (nativeWord s)).op ((nativeOutcome s).symm b) ()=1 := by
  change (multiProgram (nativeProgram s).1).op ((nativeProgram s).2.symm b) ()=_
  rw [nativeProgram_of_empty s (not_nonempty_iff.mpr inferInstance)]
  rfl

/-- Every actual history, not merely its effect or summed outcome probability. -/
theorem selective_program_operator (A : Finset P) (s : Selected A → Fin 4)
    (h : MultiHistory (selectiveWord A s)) :
    relocate (outputChart A) ((multiProgram (selectiveWord A s)).op h ())=
      (multiProgram (nativeWord s)).op ((nativeOutcome s).symm (selectiveOutcome A s h)) () ⊗ₖ
        (1 : CMatrix (Basis (Unselected A)) _) := by
  revert h
  change ∀ h : MultiHistory (selectiveProgram A s).1,
    relocate (outputChart A) ((multiProgram (selectiveProgram A s).1).op h ())=
      (multiProgram (nativeWord s)).op ((nativeOutcome s).symm ((selectiveProgram A s).2 h)) () ⊗ₖ _
  by_cases hA : A.Nonempty
  · rw [selectiveProgram_of_nonempty A s hA]
    intro h
    have hw : Nonempty (Selected A) := by obtain ⟨q,hq⟩:=hA;exact ⟨⟨q,hq⟩⟩
    let b : Basis (Selected A) := selectiveZOutcome A hA
      (layerFinalOutcome (layers (extendSetting A s)) (selectiveZInstruction A hA) h)
    change relocate (outputChart A) (programWord MultiInstruction.instrument
      (layerInstructions (layers (extendSetting A s))++[selectiveZInstruction A hA]) h)=
        (multiProgram (nativeWord s)).op ((nativeOutcome s).symm b) () ⊗ₖ _
    rw [layer_final_word,relocate_mul,selective_rotation_tensor,local_native_kraus s hw]
    have hm : relocate (outputChart A) ((selectiveZInstruction A hA).instrument.op
        (layerFinalOutcome (layers (extendSetting A s)) (selectiveZInstruction A hA) h) ())=
        (basisState b).matrix ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _) := by
      simpa only [b,Equiv.symm_apply_apply] using selective_z_operator A hA b
    rw [hm,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  · rw [selectiveProgram_of_empty A s hA]
    letI : IsEmpty (Selected A) := ⟨fun q => hA ⟨q.val,q.property⟩⟩
    intro h
    change relocate (outputChart A) (1 : CMatrix (Basis P) _)=_
    rw [local_empty_kraus,relocate_one,Matrix.one_kronecker_one]

/-- Same actual native local history, with all idle physical wires kept. -/
def localHistory (A : Finset P) (s : Selected A → Fin 4) :
    MultiHistory (selectiveWord A s) ≃ MultiHistory (nativeWord s) :=
  (selectiveOutcome A s).trans (nativeOutcome s).symm

#print axioms local_native_kraus
#print axioms local_empty_kraus
#print axioms selective_program_operator
end SixBirdsBH.Architecture.SelectiveTomography
