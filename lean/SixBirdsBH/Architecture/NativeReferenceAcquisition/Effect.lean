import SixBirdsBH.Architecture.NativeReferenceAcquisition.Coarsen
import SixBirdsBH.Architecture.LocalAcquisition.Source

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeReferenceAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.LocalAcquisition
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

/-- Actual all-column Gram, including the empty native word. -/
theorem native_history_effect (s : W → Fin 4) (h : MultiHistory (nativeWord s)) :
    ((multiProgram (nativeWord s)).op h ())ᴴ*(multiProgram (nativeWord s)).op h ()=
      (tomographyPOVM s).effect (nativeOutcome s h) := by
  revert h
  change ∀ h : MultiHistory (nativeProgram s).1,
    ((multiProgram (nativeProgram s).1).op h ())ᴴ*(multiProgram (nativeProgram s).1).op h ()=
      (tomographyPOVM s).effect ((nativeProgram s).2 h)
  by_cases hw : Nonempty W
  · rw [nativeProgram_of_nonempty s hw]
    exact fun h => terminal_word_effect _ s h
  · rw [nativeProgram_of_empty s hw]
    letI : IsEmpty W := not_nonempty_iff.mp hw
    change ∀ h : MultiHistory [],((multiProgram []).op h ())ᴴ*(multiProgram []).op h ()=
      (tomographyPOVM s).effect (zeroWord W)
    intro h
    have he : (tomographyPOVM s).effect (zeroWord W)=1 := by
      ext a c
      have hac : a=c := Subsingleton.elim _ _
      simp [tomographyPOVM,FiniteTensor.matrix_apply,Matrix.one_apply,hac]
    simp [multiProgram,program,programWord,he]

def nativeEffect (p : LocalProbe W k) (b : Bool) :=
  ∑ h : NativeHistory p,((nativeEventInstrument p).op b h)ᴴ*(nativeEventInstrument p).op b h

theorem native_effect_filter (p : LocalProbe W k) (b : Bool) :
    nativeEffect p b=∑ h : NativeHistory p,if eventDecode p h=b then
      (nativeKraus p h)ᴴ*nativeKraus p h else 0 := by
  apply Finset.sum_congr rfl
  intro h _
  by_cases hd : eventDecode p h=b <;> simp [nativeEventInstrument,hd]

theorem native_effect_true (p : LocalProbe W k) :
    nativeEffect p true=(localBinaryPOVM p).effect true := by
  rw [native_effect_filter]
  simp only [nativeKraus,contextWord,native_history_effect]
  have hd (h : NativeHistory p) : eventDecode p h=true ↔
      restrictOutcome p.1.val (nativeOutcome (extendSetting p.1.val p.2.1) h)=p.2.2 := by
    simp [eventDecode]
  simp_rw [hd]
  trans ∑ b : Basis W,if restrictOutcome p.1.val b=p.2.2 then
    (tomographyPOVM (extendSetting p.1.val p.2.1)).effect b else 0
  · refine Fintype.sum_equiv (show NativeHistory p ≃ Basis W from
      nativeOutcome (extendSetting p.1.val p.2.1)) _ _ ?_
    intro h
    rfl
  · rw [← (outputChart p.1.val).symm.sum_comp
      (fun b => if restrictOutcome p.1.val b=p.2.2 then
        (tomographyPOVM (extendSetting p.1.val p.2.1)).effect b else 0)]
    rw [Fintype.sum_prod_type]
    have hr (b : Basis (Selected p.1.val)) (d : Basis (Unselected p.1.val)) :
        restrictOutcome p.1.val ((outputChart p.1.val).symm (b,d))=b := by
      funext w; simp [restrictOutcome,outputChart,w.property]
    simp_rw [hr,Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact selected_sum_effect p.1.val p.2.1 p.2.2

theorem native_effect_false (p : LocalProbe W k) :
    nativeEffect p false=(localBinaryPOVM p).effect false := by
  have hn : nativeEffect p true+nativeEffect p false=1 := by
    simpa only [Fintype.sum_bool,nativeEffect] using (nativeEventInstrument p).complete
  rw [native_effect_true] at hn
  have hm : (localBinaryPOVM p).effect true+(localBinaryPOVM p).effect false=1 := by
    simpa only [Fintype.sum_bool] using (localBinaryPOVM p).complete
  exact add_left_cancel (hn.trans hm.symm)

theorem native_effect (p : LocalProbe W k) (b : Bool) :
    nativeEffect p b=(localBinaryPOVM p).effect b := by
  cases b
  · exact native_effect_false p
  · exact native_effect_true p

/-- No positivity assumption on P: this pays every off-diagonal reference
block, without treating such blocks as density matrices. -/
theorem native_branch_trace (p : LocalProbe W k) (b : Bool) (P : CMatrix (Basis W) (Basis W)) :
    Matrix.trace ((nativeEventInstrument p).branch b P)=Matrix.trace ((localBinaryPOVM p).effect b*P) := by
  calc
    _=∑ h : NativeHistory p,Matrix.trace
        (((nativeEventInstrument p).op b h)ᴴ*(nativeEventInstrument p).op b h*P) := by
      simp only [Instrument.branch,krausMap,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro h _
      exact Matrix.trace_mul_cycle _ _ _
    _=Matrix.trace (nativeEffect p b*P) := by
      rw [nativeEffect,Matrix.sum_mul,Matrix.trace_sum]
    _=_ := by rw [native_effect]

theorem native_square_root_branch_trace (p : LocalProbe W k) (b : Bool)
    (P : CMatrix (Basis W) (Basis W)) :
    Matrix.trace ((nativeEventInstrument p).branch b P)=
      Matrix.trace ((squareRootInstrument (localBinaryPOVM p)).branch b P) := by
  rw [native_branch_trace,square_root_branch_trace]

end SixBirdsBH.Architecture.NativeReferenceAcquisition
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_history_effect
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_effect_filter
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_effect_true
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_effect_false
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_effect
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_branch_trace
#print axioms SixBirdsBH.Architecture.NativeReferenceAcquisition.native_square_root_branch_trace
