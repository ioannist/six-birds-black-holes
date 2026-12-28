import SixBirdsBH.Decoding.CoherentCircuit
import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Limits.NativeBudgetReturn

/-!
A literal full-physical-access coherent inverse decoder in the SAME native
H/S/T/CX language as NativeSchedule.  The inverse uses the already proved
native H/S/T/CX expansions, then singleton native parallel layers.  It has
zero fresh ancillas, no measurements, the actual diary output selection,
and no classical processing.  Its exact charged depth is the literal native
inverse-word length, bounded by seven times the retained source-word length.

The source is explicitly the actual Ref/access marginal of the original
E_F-retaining purification.  The uniform formation mean is derived, not a
success hypothesis.  The schedule endpoint below is complete emission,
where full physical access is exactly full radiation; no inverse decoder
on a proper radiation subset is asserted.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.Depth.NativeDecoderExistence
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Prediction
open SixBirdsBH.Decoding SixBirdsBH.Decoding.CoherentCircuit
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCoherentClassical

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- The actual accessible source from the original Ref/E_F purification.
Only the full selected-wire naming is removed. -/
def fullSource (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    Density (Basis D × Physical D F Z) :=
  (referenceAccess (coherentState U hU Finset.univ)).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv fullSelectedEquiv))

/-- The original Bell preparation for one unknown formation input, after the
same physical evolution, with the untouched reference named first. -/
def conditionedFullSource (U : CMatrix (Physical D F Z) (Physical D F Z))
    (hU : IsEncoding U) (f : F → Bool) : Density (Basis D × Physical D F Z) :=
  (physicalEvolution U hU (quantumScheduleInitial (D:=D) (Z:=Z) f)).reindex
    (Equiv.prodComm _ _)

private theorem full_reference_marginal
    (ρ : Density (Physical D F Z × Basis D)) :
    ((ρ.reindex (referenceAccessChart (Finset.univ : Finset (ClassicalWires D F Z)))).marginalRight).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv fullSelectedEquiv))=
        ρ.reindex (Equiv.prodComm _ _) := by
  classical
  letI : Unique (Basis (Unselected (Finset.univ : Finset (ClassicalWires D F Z)))) :=
    { default := zeroWord _
      uniq := fun b => funext (fun w => False.elim (w.property (Finset.mem_univ w.val))) }
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  change (∑ z : Basis (Unselected (Finset.univ : Finset (ClassicalWires D F Z))),
    ρ.matrix ((referenceAccessChart Finset.univ).symm
      ((r,(wireBasisEquiv fullSelectedEquiv).symm a),z))
      ((referenceAccessChart Finset.univ).symm
        ((s,(wireBasisEquiv fullSelectedEquiv).symm b),z)))=ρ.matrix (a,r) (b,s)
  simp only [Fintype.sum_unique]
  apply congrArg₂ (fun x y => ρ.matrix x y)
  · apply Prod.ext
    · funext w
      simp [referenceAccessChart,wireBasisEquiv,fullSelectedEquiv]
    · rfl
  · apply Prod.ext
    · funext w
      simp [referenceAccessChart,wireBasisEquiv,fullSelectedEquiv]
    · rfl

theorem conditioned_full_reference_return
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (f : F → Bool) :
    (conditionedBellAccess U hU Finset.univ f).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv fullSelectedEquiv))=
        conditionedFullSource U hU f :=
  full_reference_marginal _

/-- The original E_F is traced only by the proved purification diagram.
This identifies the declared fullSource with the evolved actual formation
average, rather than replacing the original source with a chosen Bell state. -/
theorem fullSource_evolved_average
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    fullSource U hU=
      (physicalEvolution U hU (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z))).reindex
        (Equiv.prodComm _ _) := by
  unfold fullSource coherentState
  rw [coherent_trace_referenceAccess,physical_trace_formation_environment]
  exact full_reference_marginal _

/-- The exact formation mean is earned from the original purified source. -/
theorem fullSource_average
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U) :
    (fullSource U hU).matrix=(Fintype.card (F → Bool) : ℂ)⁻¹ •
      ∑ f,(conditionedFullSource U hU f).matrix := by
  unfold fullSource
  ext a b
  change (referenceAccess (coherentState U hU Finset.univ)).matrix _ _=_
  rw [coherent_reference_average]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hh := congrArg (fun ρ => ρ.matrix a b) (conditioned_full_reference_return U hU f)
  exact congrArg ((Fintype.card (F → Bool) : ℂ)⁻¹ * ·) hh

/-- Only a physical U is applied. The external reference remains untouched. -/
theorem physical_reference_return {E : Type*} [Fintype E] [DecidableEq E]
    (U : CMatrix (Physical D F Z) (Physical D F Z)) (hU : IsEncoding U)
    (ρ : Density (Physical D F Z × Basis E)) :
    (physicalEvolution U hU ρ).reindex (Equiv.prodComm _ _)=
      ((isometryFamily U hU).withReference (Basis E)).apply
        (ρ.reindex (Equiv.prodComm _ _)) := by
  unfold physicalEvolution
  rw [density_reindex_encode,isometryFamily_reference]
  apply density_ext
  change _*_ * _=_
  have he : relocate (Equiv.prodComm (Physical D F Z) (Basis E))
      (U ⊗ₖ (1 : CMatrix (Basis E) _))=
      (1 : CMatrix (Basis E) _) ⊗ₖ U := by
    ext ⟨r,p⟩ ⟨s,q⟩
    simp [relocate,Matrix.kronecker_apply,mul_comm]
  rw [he]
  rfl

/-- Literal inverse layers, still only H/S/T/CX. -/
def inverseLayers (w : List (NativeLetter (ClassicalWires D F Z))) :
    List (GateLayer (ClassicalWires D F Z)) :=
  ((nativeInverseWord w).map NativeLetter.toPlaced).map singletonLayer

private theorem singleton_layers_matrix {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (PlacedGate W)) :
    layerWordMatrix (w.map singletonLayer)=placedWordMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [layerWordMatrix,placedWordMatrix,ih,gateLayerMatrix,singletonLayer_word]

theorem inverseLayers_matrix (w : List (NativeLetter (ClassicalWires D F Z))) :
    layerWordMatrix (inverseLayers w)=(nativeListMatrix w)ᴴ := by
  rw [inverseLayers,singleton_layers_matrix]
  exact native_inverse_matrix w

theorem inverseLayers_length (w : List (NativeLetter (ClassicalWires D F Z))) :
    (inverseLayers w).length=(nativeInverseWord w).length := by
  simp [inverseLayers]

/-- A genuine gate-only Code, with native Unit history, zero fresh ancillas,
actual diary wires retained, and only their wire chart applied afterward. -/
def fullDecoder (w : List (NativeLetter (ClassicalWires D F Z))) :
    Code (ClassicalWires D F Z) D 0 (7*w.length) :=
  ofLayers ⟨0,by omega⟩ (inverseLayers w)
    (by rw [inverseLayers_length]; exact native_inverse_length w)
    (diarySet (D:=D) (F:=F) (Z:=Z)) diarySelection

/-- The literal native inverse restores the whole joint input, for any
untouched reference E, before the native selected-output channel acts. -/
theorem native_inverse_reference_cancel {E : Type*} [Fintype E] [DecidableEq E]
    (w : List (NativeLetter (ClassicalWires D F Z)))
    (ρ : Density (Basis E × Physical D F Z)) :
    ((isometryFamily (layerWordMatrix (inverseLayers w)) (layer_word_isometry _)).withReference
      (Basis E)).apply
        (((isometryFamily (nativeListMatrix w) (native_list_isometry w)).withReference
          (Basis E)).apply ρ)=ρ := by
  rw [isometryFamily_reference,isometryFamily_reference]
  apply density_ext
  simp only [Density.encode,inverseLayers_matrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]
  have hh : ((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ (nativeListMatrix w)ᴴ)*
      ((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ nativeListMatrix w)=1 := by
    rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,native_list_isometry w,
      Matrix.one_kronecker_one]
  calc
    _=(((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ (nativeListMatrix w)ᴴ)*
        ((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ nativeListMatrix w))*ρ.matrix*
      (((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ (nativeListMatrix w)ᴴ)*
        ((1 : CMatrix (Basis E) (Basis E)) ⊗ₖ nativeListMatrix w)) := by noncomm_ring
    _=_ := by rw [hh,Matrix.one_mul,Matrix.mul_one]

theorem native_inverse_reference_return {E : Type*} [Fintype E] [DecidableEq E]
    (w : List (NativeLetter (ClassicalWires D F Z)))
    (ρ : Density (Physical D F Z × Basis E)) :
    ((isometryFamily (layerWordMatrix (inverseLayers w)) (layer_word_isometry _)).withReference
      (Basis E)).apply
        ((physicalEvolution (nativeListMatrix w) (native_list_isometry w) ρ).reindex
          (Equiv.prodComm _ _))=ρ.reindex (Equiv.prodComm _ _) := by
  rw [physical_reference_return]
  exact native_inverse_reference_cancel w _

/-- Explicit preservation of the ENTIRE original formation purification:
Ref and E_F are inaccessible external registers throughout the native code. -/
theorem native_inverse_whole_environment
    (w : List (NativeLetter (ClassicalWires D F Z))) :
    ((isometryFamily (layerWordMatrix (inverseLayers w)) (layer_word_isometry _)).withReference
      (Basis (D ⊕ F))).apply
        ((physicalEvolution (nativeListMatrix w) (native_list_isometry w)
          (coherentInitial (D:=D) (F:=F) (Z:=Z))).reindex (Equiv.prodComm _ _))=
      (coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex (Equiv.prodComm _ _) :=
  native_inverse_reference_return w _

/-- One concrete native code returns every unknown formation-conditioned Bell
source. Only after restoring the state are the actual non-diary wires traced. -/
theorem fullDecoder_conditioned_exact
    (w : List (NativeLetter (ClassicalWires D F Z))) (f : F → Bool) :
    ExactSuccess (fullDecoder w)
      (conditionedFullSource (nativeListMatrix w) (native_list_isometry w) f) := by
  classical
  apply (exact_success_iff _ _).mpr
  rw [fullDecoder,ofLayers_reference_return,zero_ancilla_reference]
  unfold conditionedFullSource
  rw [native_inverse_reference_return,output_reference]
  have he : (Equiv.prodComm (Physical D F Z) (Basis D)).trans
      (referenceTraceChart (Basis D) (outputChart (diarySet (D:=D) (F:=F) (Z:=Z))))=
      referenceAccessChart (diarySet (D:=D) (F:=F) (Z:=Z)) := by
    apply Equiv.ext
    intro p
    rfl
  rw [density_reindex_trans,he]
  exact initial_diary_access_return f

/-- Exact success on the actual source from the original purification.
There is no supplied recovery law or Clifford-only source restriction. -/
theorem fullDecoder_exact (w : List (NativeLetter (ClassicalWires D F Z))) :
    ExactSuccess (fullDecoder w) (fullSource (nativeListMatrix w) (native_list_isometry w)) := by
  exact quantum_code_uniform_return (fullDecoder w).val
    (fullSource (nativeListMatrix w) (native_list_isometry w))
    (conditionedFullSource (nativeListMatrix w) (native_list_isometry w))
    (fullSource_average _ _) (fullDecoder_conditioned_exact w)

/-- Exact literal bill: zero ancillas, native inverse-word gate depth,
zero measurement rounds, and the same total depth. -/
theorem fullDecoder_bill (w : List (NativeLetter (ClassicalWires D F Z))) :
    (fullDecoder w).val.1.1.val=0 ∧
    multiGateDepth (fullDecoder w).val.1.2.1.val=(nativeInverseWord w).length ∧
    multiMeasurementRounds (fullDecoder w).val.1.2.1.val=0 ∧
    multiDepth (fullDecoder w).val.1.2.1.val=(nativeInverseWord w).length ∧
    (nativeInverseWord w).length≤7*w.length := by
  have hb := layer_bill (inverseLayers w)
  rw [inverseLayers_length] at hb
  exact ⟨rfl,hb.1,hb.2.1,hb.2.2,native_inverse_length w⟩

section TerminalSchedule
variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- Complete emission is full physical radiation, with no interior assistance. -/
theorem terminal_radiation_eq_univ :
    radiationSet (order:=order) (terminalClock (n+1))=Finset.univ := by
  ext p
  simp only [radiationSet,Finset.mem_filter,Finset.mem_univ,true_and,terminalClock]
  exact iff_true_intro (order p).isLt

def terminalSource (S : NativeSchedule order) : Density (Basis D × Physical D F Z) :=
  fullSource (S.prefixMatrix (n+1)) (S.prefix_isometry (n+1))

def terminalDecoder (S : NativeSchedule order) :
    Code (ClassicalWires D F Z) D 0 (7*(S.prefixWord (n+1)).length) :=
  fullDecoder (S.prefixWord (n+1))

/-- SAME-LANGUAGE exact coherent inverse witness at complete radiation. -/
theorem terminalDecoder_exact (S : NativeSchedule order) :
    ExactSuccess (terminalDecoder S) (terminalSource S) :=
  fullDecoder_exact (S.prefixWord (n+1))

theorem terminalDecoder_bill (S : NativeSchedule order) :
    (terminalDecoder S).val.1.1.val=0 ∧
    multiGateDepth (terminalDecoder S).val.1.2.1.val=
      (nativeInverseWord (S.prefixWord (n+1))).length ∧
    multiMeasurementRounds (terminalDecoder S).val.1.2.1.val=0 ∧
    multiDepth (terminalDecoder S).val.1.2.1.val=
      (nativeInverseWord (S.prefixWord (n+1))).length ∧
    (nativeInverseWord (S.prefixWord (n+1))).length≤7*(S.prefixWord (n+1)).length :=
  fullDecoder_bill (S.prefixWord (n+1))

theorem terminal_coherent_code_exists (S : NativeSchedule order) :
    ∃ c : Code (ClassicalWires D F Z) D 0 (7*(S.prefixWord (n+1)).length),
      ExactSuccess c (terminalSource S) ∧ c.val.1.1.val=0 ∧
      multiGateDepth c.val.1.2.1.val≤7*(S.prefixWord (n+1)).length ∧
      multiMeasurementRounds c.val.1.2.1.val=0 := by
  refine ⟨terminalDecoder S,terminalDecoder_exact S,(terminalDecoder_bill S).1,?_,
    (terminalDecoder_bill S).2.2.1⟩
  rw [(terminalDecoder_bill S).2.1]
  exact (terminalDecoder_bill S).2.2.2.2

end TerminalSchedule

#print axioms fullSource
#print axioms conditionedFullSource
#print axioms conditioned_full_reference_return
#print axioms fullSource_evolved_average
#print axioms fullSource_average
#print axioms physical_reference_return
#print axioms inverseLayers
#print axioms inverseLayers_matrix
#print axioms inverseLayers_length
#print axioms fullDecoder
#print axioms native_inverse_reference_cancel
#print axioms native_inverse_reference_return
#print axioms native_inverse_whole_environment
#print axioms fullDecoder_conditioned_exact
#print axioms fullDecoder_exact
#print axioms fullDecoder_bill
#print axioms terminal_radiation_eq_univ
#print axioms terminalSource
#print axioms terminalDecoder
#print axioms terminalDecoder_exact
#print axioms terminalDecoder_bill
#print axioms terminal_coherent_code_exists

end SixBirdsBH.Limits.Depth.NativeDecoderExistence
