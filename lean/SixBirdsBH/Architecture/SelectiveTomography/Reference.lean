import SixBirdsBH.Architecture.SelectiveTomography.Program
import SixBirdsBH.Architecture.LocalAcquisition.Source

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.LocalAcquisition
set_option maxHeartbeats 2800000
variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- The whole unmeasured P complement and arbitrary R become the local reference. -/
def referenceSelectionChart (A : Finset P) :
    (R × Basis P) ≃ ((R × Basis (Unselected A)) × Basis (Selected A)) where
  toFun x := ((x.1,(outputChart A x.2).2),(outputChart A x.2).1)
  invFun x := (x.1.1,(outputChart A).symm (x.2,x.1.2))
  left_inv x := by simp
  right_inv x := by simp

theorem selective_reference_operator (A : Finset P) (s : Selected A → Fin 4)
    (h : MultiHistory (selectiveWord A s)) :
    relocate (referenceSelectionChart (R:=R) A)
      (((multiProgram (selectiveWord A s)).withReference R).op h ())=
      ((multiProgram (nativeWord s)).withReference (R × Basis (Unselected A))).op
        (localHistory A s h) () := by
  ext ⟨⟨r,u⟩,a⟩ ⟨⟨t,v⟩,b⟩
  change (1 : CMatrix R R) r t * (multiProgram (selectiveWord A s)).op h ()
      ((outputChart A).symm (a,u)) ((outputChart A).symm (b,v))=
    (1 : CMatrix (R × Basis (Unselected A)) _) (r,u) (t,v)*
      (multiProgram (nativeWord s)).op (localHistory A s h) () a b
  have hop := congrArg (fun M : CMatrix (Basis (Selected A) × Basis (Unselected A)) _ =>
    M (a,u) (b,v)) (selective_program_operator A s h)
  change (multiProgram (selectiveWord A s)).op h ()
      ((outputChart A).symm (a,u)) ((outputChart A).symm (b,v))=
    (multiProgram (nativeWord s)).op (localHistory A s h) () a b*
      (1 : CMatrix (Basis (Unselected A)) _) u v at hop
  rw [hop]
  by_cases hr : r=t <;> by_cases hu : u=v <;>
    simp [Matrix.one_apply,Prod.mk.injEq,hr,hu]

/-- Linear branch equality on arbitrary complex matrices, not just densities. -/
theorem selective_reference_branch (A : Finset P) (s : Selected A → Fin 4)
    (h : MultiHistory (selectiveWord A s)) (X : CMatrix (R × Basis P) _) :
    relocate (referenceSelectionChart A)
      (((multiProgram (selectiveWord A s)).withReference R).branch h X)=
      ((multiProgram (nativeWord s)).withReference (R × Basis (Unselected A))).branch
        (localHistory A s h) (relocate (referenceSelectionChart A) X) := by
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,relocate_mul,relocate_adjoint]
  rw [selective_reference_operator]

/-- Full recorded quantum channel equality, before discarding measured A. -/
theorem selective_recorded_transport (A : Finset P) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis P)) :
    ((((multiProgram (selectiveWord A s)).withReference R).recorded.apply ρ).reindex
      (Equiv.prodCongr (localHistory A s) (referenceSelectionChart A)))=
      ((multiProgram (nativeWord s)).withReference (R × Basis (Unselected A))).recorded.apply
        (ρ.reindex (referenceSelectionChart A)) := by
  apply density_ext
  ext ⟨h,x⟩ ⟨g,y⟩
  simp only [Density.reindex,Matrix.submatrix_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Prod.map_apply]
  rw [Instrument.recorded_entry,Instrument.recorded_entry]
  simp only [(localHistory A s).symm.injective.eq_iff]
  by_cases he : h=g
  · subst g
    simp only [ite_true]
    have hb := congrArg (fun X : CMatrix ((R × Basis (Unselected A)) × Basis (Selected A)) _ =>
      X x y) (selective_reference_branch A s ((localHistory A s).symm h) ρ.matrix)
    simpa only [Equiv.apply_symm_apply] using hb
  · simp [he]

/-- Discard measured A ONLY; the outcome label and every R/U quantum block stay. -/
def retainedRecord (A : Finset P) (s : Selected A → Fin 4) (ρ : Density (R × Basis P)) :
    Density (Basis (Selected A) × (R × Basis (Unselected A))) :=
  (((((multiProgram (selectiveWord A s)).withReference R).recorded.apply ρ).reindex
    (Equiv.prodCongr (localHistory A s) (referenceSelectionChart A))).reindex
      ((Equiv.prodCongr (nativeOutcome s) (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _).symm)).marginalRight

def localRetainedRecord (A : Finset P) (s : Selected A → Fin 4)
    (ρ : Density ((R × Basis (Unselected A)) × Basis (Selected A))) :
    Density (Basis (Selected A) × (R × Basis (Unselected A))) :=
  ((((multiProgram (nativeWord s)).withReference (R × Basis (Unselected A))).recorded.apply ρ).reindex
    ((Equiv.prodCongr (nativeOutcome s) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _).symm)).marginalRight

theorem retained_record_return (A : Finset P) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis P)) :
    retainedRecord A s ρ=localRetainedRecord A s (ρ.reindex (referenceSelectionChart A)) := by
  rw [retainedRecord,selective_recorded_transport]
  rfl

theorem retained_record_entry (A : Finset P) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis P)) (b c : Basis (Selected A))
    (r t : R × Basis (Unselected A)) :
    (retainedRecord A s ρ).matrix (b,r) (c,t)=
      if b=c then Matrix.trace ((multiProgram (nativeWord s)).branch ((nativeOutcome s).symm b)
        (referenceBlock (ρ.reindex (referenceSelectionChart A)) r t)) else 0 := by
  rw [retained_record_return]
  change (∑ a : Basis (Selected A),
    (((multiProgram (nativeWord s)).withReference (R × Basis (Unselected A))).recorded.apply
      (ρ.reindex (referenceSelectionChart A))).matrix
        ((nativeOutcome s).symm b,(r,a)) ((nativeOutcome s).symm c,(t,a)))=_
  simp_rw [Instrument.withReference_recorded_entry,Instrument.recorded_reference_entry]
  by_cases he : b=c
  · subst c
    simp only [ite_true,Matrix.trace,Matrix.diag,Instrument.branch_entry,referenceBlock]
  · simp [he]

/-- Only the unconditional marginal is unchanged; outcomes can steer R/U. -/
theorem retained_reference_marginal (A : Finset P) (s : Selected A → Fin 4)
    (ρ : Density (R × Basis P)) :
    ((retainedRecord A s ρ).reindex (Equiv.prodComm _ _)).marginalRight=
      (ρ.reindex (referenceSelectionChart A)).marginalRight := by
  apply density_ext
  ext r t
  change (∑ b : Basis (Selected A),(retainedRecord A s ρ).matrix (b,r) (b,t))=_
  simp only [retained_record_entry,ite_true]
  rw [(nativeOutcome s).symm.sum_comp (fun h : MultiHistory (nativeWord s) =>
    Matrix.trace ((multiProgram (nativeWord s)).branch h
      (referenceBlock (ρ.reindex (referenceSelectionChart A)) r t)))]
  rw [← Matrix.trace_sum,Instrument.branch_sum,trace_krausMap _ (multiProgram (nativeWord s)).forget.complete]
  rfl

variable {V E : Type*} {n : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {order : V ≃ Fin n}

theorem original_retained_record (S : LegalSchedule order)
    (ρ₀ : Density (Basis V × Basis E)) (t : ℕ)
    (A : Finset (Radiation order t)) (s : Selected A → Fin 4) :
    retainedRecord A s (originalTaggedInput S ρ₀ t)=
      localRetainedRecord A s ((originalTaggedInput S ρ₀ t).reindex (referenceSelectionChart A)) :=
  retained_record_return A s _

#print axioms selective_reference_operator
#print axioms selective_reference_branch
#print axioms selective_recorded_transport
#print axioms retained_record_return
#print axioms retained_record_entry
#print axioms retained_reference_marginal
#print axioms original_retained_record
end SixBirdsBH.Architecture.SelectiveTomography
