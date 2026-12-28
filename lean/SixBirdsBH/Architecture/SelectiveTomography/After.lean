import SixBirdsBH.Architecture.SelectiveTomography.Hole

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2400000
variable {P R Ω L : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype Ω] [DecidableEq Ω] [Fintype L]

/-- Explicit output chart: both records and R/U first, measured A last. -/
def jointRecordChart (A : Finset P) (s : Selected A → Fin 4) :
    ((MultiHistory (selectiveWord A s) × Ω) × (R × Basis P)) ≃
      (((Basis (Selected A) × Ω) × (R × Basis (Unselected A))) × Basis (Selected A)) where
  toFun x := (((selectiveOutcome A s x.1.1,x.1.2),(referenceSelectionChart A x.2).1),
    (referenceSelectionChart A x.2).2)
  invFun x := (((selectiveOutcome A s).symm x.1.1.1,x.1.1.2),
    (referenceSelectionChart A).symm (x.1.2,x.2))
  left_inv x := by simp
  right_inv x := by simp

/-- The ACTUAL composite recorded channel, discarding A ONLY. Quantum U and
all original external coherences survive; no conditional product is asserted. -/
def jointRetainedRecord (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (ρ : Density (R × Basis P)) :
    Density ((Basis (Selected A) × Ω) × (R × Basis (Unselected A))) :=
  ((((selectiveJoint A s N).withReference R).recorded.apply ρ).reindex
    (jointRecordChart A s)).marginalRight

/-- Every cq entry, including arbitrary off-diagonal R/U entries and the
actual infaller hidden-Kraus sum. Equality of effects alone is not a premise. -/
theorem joint_retained_record_entry (A : Finset P) (s : Selected A → Fin 4)
    (N : Instrument (Basis (Unselected A)) (Basis (Unselected A)) Ω L)
    (ρ : Density (R × Basis P)) (b c : Basis (Selected A)) (ω ψ : Ω)
    (r t : R × Basis (Unselected A)) :
    (jointRetainedRecord A s N ρ).matrix ((b,ω),r) ((c,ψ),t)=
      if b=c ∧ ω=ψ then ∑ a : Basis (Selected A),
        krausMap (fun l : L => ((1 : CMatrix R R) ⊗ₖ N.op ω l) ⊗ₖ
          (multiProgram (nativeWord s)).op ((nativeOutcome s).symm b) ())
          (relocate (referenceSelectionChart A) ρ.matrix) (r,a) (t,a) else 0 := by
  change (∑ a : Basis (Selected A),
    (((selectiveJoint A s N).withReference R).recorded.apply ρ).matrix
      (((selectiveOutcome A s).symm b,ω),(referenceSelectionChart A).symm (r,a))
      (((selectiveOutcome A s).symm c,ψ),(referenceSelectionChart A).symm (t,a)))=_
  simp_rw [Instrument.recorded_entry]
  simp only [Prod.mk.injEq,(selectiveOutcome A s).symm.injective.eq_iff]
  by_cases hb : b=c
  · subst c
    by_cases hw : ω=ψ
    · subst ψ
      simp only [true_and,ite_true]
      apply Finset.sum_congr rfl
      intro a _
      have he:=congrArg (fun X : CMatrix ((R × Basis (Unselected A)) × Basis (Selected A)) _ =>
        X (r,a) (t,a)) (selective_joint_reference_branch A s N
          ((selectiveOutcome A s).symm b) ω ρ.matrix)
      simpa only [relocate,Matrix.submatrix_apply,localHistory,Equiv.trans_apply,
        Equiv.apply_symm_apply] using he
    · simp [hw]
  · simp [hb]

variable {V E : Type*} {n : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {order : V ≃ Fin n}

/-- Original all-clock radiation/Hole return, retaining both legal histories,
physical U and original E/Ref/E_F after ONLY measured A is traced out. -/
theorem original_infalling_cq_entry (S : LegalSchedule order)
    (ρ₀ : Density (Basis V × Basis E)) (clock : ℕ) (A : Finset V)
    (hA : ∀ q∈A,(order q).val<clock) (s : Selected A → Fin 4)
    (B : Finset (Hole order clock)) (sB : Selected (infallingSubset clock A hA B) → Fin 4)
    (b c : Basis (Selected A))
    (g k : MultiHistory (selectiveWord (infallingSubset clock A hA B) sB))
    (r t : Basis E × Basis (Unselected A)) :
    (jointRetainedRecord A s (infallingProgram clock A hA B sB)
      ((S.state ρ₀ clock).reindex (Equiv.prodComm _ _))).matrix ((b,g),r) ((c,k),t)=
      if b=c ∧ g=k then ∑ a : Basis (Selected A),
        krausMap (fun _ : Unit => ((1 : CMatrix (Basis E) _) ⊗ₖ
          (infallingProgram clock A hA B sB).op g ()) ⊗ₖ
          (multiProgram (nativeWord s)).op ((nativeOutcome s).symm b) ())
          (relocate (referenceSelectionChart A)
            ((S.state ρ₀ clock).reindex (Equiv.prodComm _ _)).matrix) (r,a) (t,a) else 0 :=
  joint_retained_record_entry A s _ _ b c g k r t

#print axioms joint_retained_record_entry
#print axioms original_infalling_cq_entry
end SixBirdsBH.Architecture.SelectiveTomography
