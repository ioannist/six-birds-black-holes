import SixBirdsBH.Decoding.Counting.NativeCount

/-! Actual preparation/source square. The encoder is placed BEFORE the fixed
native schedule, not silently offered as a free receiver operation. The idle
schedule makes this equal to the earlier terminal-coordinate expression.
All diagrams are full-density equalities with an untouched reference. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Counting.Reference
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Decoding.Counting.Core SixBirdsBH.Decoding.Counting.NativeZero
open SixBirdsBH.Decoding.Counting.Source SixBirdsBH.Decoding.Counting.NativeCount

abbrev R := Basis Unit
abbrev A := Basis Bool
abbrev P := Basis Physical

def physicalBasisChart : P ≃ A := wireBasisEquiv physicalWireChart

def beforeEmissionEncoder (p : Label) : P ≃ P :=
  (physicalBasisChart.trans (encoder p)).trans physicalBasisChart.symm

def sourceChannel (p : Label) (f : Unit → Bool) : KrausFamily R A ((Unit × Unit) × Unit) :=
  ((diaryPreparationChannel (D:=Unit) (Z:=Fin 0) f).comp
    (reindexFamily physicalBasisChart)).comp (reindexFamily (encoder p))

/-- The actual initial physical state with Ref, after diary preparation and
BEFORE either physical wire emits. -/
def preparedReference (p : Label) (f : Unit → Bool) : Density (R × P) :=
  ((reindexFamily (beforeEmissionEncoder p)).withReference R).apply
    (((diaryPreparationChannel (D:=Unit) (Z:=Fin 0) f).withReference R).apply (bellDensity R))

def sourceReference (p : Label) (f : Unit → Bool) : Density (R × A) :=
  (terminalJoint idle ((preparedReference p f).reindex (Equiv.prodComm _ _))).reindex
    (Equiv.prodCongr (Equiv.refl _) physicalBasisChart)

theorem idle_all_joint {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Density (P × Basis E)) : idle.state ρ 2=ρ := by
  apply density_ext
  simp [LegalSchedule.state,idle_matrix,Density.encode]

theorem before_after_source_diagram (p : Label) (f : Unit → Bool) :
    sourceReference p f=((sourceChannel p f).withReference R).apply (bellDensity R) := by
  rw [sourceReference,terminal_joint_return,idle_all_joint,
    density_reindex_trans,density_reindex_trans]
  have hs : (Equiv.prodComm R P).trans ((Equiv.prodComm P R).trans
      (Equiv.prodCongr (Equiv.refl R) physicalBasisChart))=
      Equiv.prodCongr (Equiv.refl R) physicalBasisChart := by
    apply Equiv.ext
    intro x
    rfl
  rw [hs,sourceChannel,KrausFamily.comp_reference_apply,KrausFamily.comp_reference_apply]
  unfold preparedReference
  simp_rw [reindexFamily_reference,density_reindex_trans]
  congr 1
  apply Equiv.ext
  rintro ⟨r,b⟩
  simp [beforeEmissionEncoder]

theorem actual_append_basis {I O T : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T]
    (e : I ≃ O × T) (t : T) (o : O) :
    (appendBasisFamily e t).apply (basisState o)=basisState (e.symm (o,t)) := by
  apply density_ext
  ext a b
  have h : ((appendBasisFamily e t).op ()*(basisState o).matrix*
      ((appendBasisFamily e t).op ())ᴴ) a b=
      (appendBasisFamily e t).op () a o*star ((appendBasisFamily e t).op () b o) := by
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,
      Matrix.conjTranspose_apply,mul_ite,ite_mul]
  change (∑ k : Unit,(appendBasisFamily e t).op k*(basisState o).matrix*
    ((appendBasisFamily e t).op k)ᴴ) a b=_
  simp only [Fintype.sum_unique]
  rw [h]
  simp [appendBasisFamily,basisState,Density.pure,Matrix.vecMulVec,
    Equiv.apply_eq_iff_eq_symm_apply,ite_mul,mul_ite]

/-- This is the original diary/unknown-formation basis family used by counting. -/
theorem actual_source_basis_chart (p : Label) (x : Fin 4) :
    (sourceChannel p (fun _ => bit1 x)).apply
      (basisState (flagWord (fun _ : Unit => bit0 x)))=encodedRadiation p x := by
  rw [sourceChannel,KrausFamily.comp_apply,KrausFamily.comp_apply,diaryPreparationChannel,
    actual_append_basis,SixBirdsBH.Access.IslandGrowth.reindex_basis_return,
    actual_encoded_source_return,SixBirdsBH.Access.IslandGrowth.reindex_basis_return]
  apply congrArg basisState
  have hw : physicalBasisChart ((sumBasisEquiv Unit (Unit ⊕ Fin 0)).symm
    (flagWord (fun _ : Unit => bit0 x),flagWord (formationFlags (Z:=Fin 0) (fun _ : Unit => bit1 x))))=
      catalogWord x := by
    funext w
    cases w <;> rfl
  rw [hw]
  simp [encoder,catalogChart]

/-- The reference source without extra encoding, in explicit radiation wires. -/
def bareReference (f : Unit → Bool) : Density (R × A) :=
  (quantumScheduleInitial (D:=Unit) (Z:=Fin 0) f).reindex
    ((Equiv.prodComm P R).trans (Equiv.prodCongr (Equiv.refl _) physicalBasisChart))

theorem source_reference_encoder_return (p : Label) (f : Unit → Bool) :
    sourceReference p f=((reindexFamily (encoder p)).withReference R).apply (bareReference f) := by
  rw [before_after_source_diagram,sourceChannel,KrausFamily.comp_reference_apply,
    KrausFamily.comp_reference_apply,diaryPreparationChannel_choi,bareReference]
  simp_rw [reindexFamily_reference,density_reindex_trans]

/-- No hidden environment readout is inserted: f remains an unknown physical
formation input and Ref is never an input wire of the decoder. -/
def formationComplement : Unselected ({false} : Finset Bool) ≃ (Unit ⊕ Fin 0) where
  toFun _ := .inl ()
  invFun _ := ⟨true,by simp⟩
  left_inv q := by
    apply Subtype.ext
    cases hq : q.val
    · exact (q.property (by simp [hq])).elim
    · rfl
  right_inv f := by rcases f with u | z; cases u; rfl; exact Fin.elim0 z

theorem original_diary_chart_diagram :
    (((Equiv.prodComm P R).trans (Equiv.prodCongr (Equiv.refl _) physicalBasisChart)).trans
      (referenceTraceChart R (outputChart ({false} : Finset Bool)))).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv false)))
        (wireBasisEquiv formationComplement))=
      (initialDiaryChart (D:=Unit) (F:=Unit) (Z:=Fin 0)) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext u; cases u; rfl
  · funext f
    rcases f with u | z
    · cases u; rfl
    · exact Fin.elim0 z

theorem bare_native_zero_wire_exact (f : Unit → Bool) :
    QuantumExactSuccess (bareReference f) (wireCode false) := by
  change (realizedQuantum 0 [] {false} (bareReference f)).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv false)))=bellDensity R
  rw [realized_quantum_empty,zero_ancilla_reference,output_reference,bareReference]
  rw [←density_marginal_reindex_prod _ _ (wireBasisEquiv formationComplement),
    density_reindex_trans,density_reindex_trans,←Equiv.trans_assoc,original_diary_chart_diagram,
    initial_diary_factor,density_tensor_marginal]

#print axioms idle_all_joint
#print axioms before_after_source_diagram
#print axioms actual_append_basis
#print axioms actual_source_basis_chart
#print axioms source_reference_encoder_return
#print axioms original_diary_chart_diagram
#print axioms bare_native_zero_wire_exact
end SixBirdsBH.Decoding.Counting.Reference
