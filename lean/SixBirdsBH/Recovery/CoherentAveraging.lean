import SixBirdsBH.Recovery.CoherentSource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def unpackCoherentEnvironment :
    (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) ≃
      ((Basis (ClassicalWires D F Z) × Basis D) × Basis F) where
  toFun p := ((p.1,fun d => p.2 (.inl d)),fun f => p.2 (.inr f))
  invFun p := (p.1.1,Sum.elim p.1.2 p.2)
  left_inv p := by apply Prod.ext; rfl; funext w; cases w <;> rfl
  right_inv _ := rfl

def referenceAccessChart (J : Finset (ClassicalWires D F Z)) :
    (Basis (ClassicalWires D F Z) × Basis D) ≃
      ((Basis D × Basis (Selected J)) × Basis (Unselected J)) where
  toFun p := ((p.2,fun a => p.1 a.val),fun b => p.1 b.val)
  invFun p := ((fun w => if hw : w∈J then p.1.2 ⟨w,hw⟩ else p.2 ⟨w,hw⟩),p.1.1)
  left_inv p := by
    apply Prod.ext
    · funext w
      by_cases hw : w∈J <;> simp [hw]
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext w
        simp [w.property]
    · funext w
      simp [w.property]

/-- The original purification's final F tag is exactly the new E_F tag. -/
theorem coherent_initial_environment_diagram :
    (sumBasisEquiv (QuantumWires D F Z) F).symm.trans
      ((wireBasisEquiv coherentPhysicalWires).trans
        ((sumBasisEquiv _ _).trans unpackCoherentEnvironment))=
      Equiv.prodCongr
        (quantumPhysicalReferenceEquiv.trans (Equiv.prodComm _ _)) (Equiv.refl (Basis F)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · apply Prod.ext
    · funext w
      rcases w with d | f | z <;> rfl
    · rfl
  · rfl

def coherentAveragedInitial : Density (Basis (ClassicalWires D F Z) × Basis D) :=
  ((quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).reindex
    quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)

theorem coherentInitial_trace_environment :
    ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex unpackCoherentEnvironment).marginalRight=
      coherentAveragedInitial := by
  classical
  unfold coherentInitial coherentAveragedInitial
  rw [density_reindex_trans,density_reindex_trans,density_reindex_trans,
    coherent_initial_environment_diagram,density_marginal_reindex_prod,
    quantumFormationPurified_marginal,← density_reindex_trans]

theorem coherent_trace_referenceAccess (J : Finset (ClassicalWires D F Z))
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis (D ⊕ F))) :
    referenceAccess (ρ.reindex (coherentChart J))=
      (((ρ.reindex unpackCoherentEnvironment).marginalRight).reindex
        (referenceAccessChart J)).marginalRight := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  simp only [referenceAccess,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Fintype.sum_prod_type]
  rfl

theorem unpack_coherent_unitary (U : CMatrix (Basis (ClassicalWires D F Z)) _) :
    relocate (unpackCoherentEnvironment (D:=D) (F:=F) (Z:=Z))
      (U ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) _))=
      (U ⊗ₖ (1 : CMatrix (Basis D) _)) ⊗ₖ (1 : CMatrix (Basis F) _) := by
  ext ⟨⟨p,r⟩,f⟩ ⟨⟨q,s⟩,g⟩
  have henv : (Sum.elim r f : Basis (D ⊕ F))=Sum.elim s g ↔ r=s ∧ f=g := by
    constructor
    · intro h
      exact ⟨funext (fun d => congrFun h (.inl d)),funext (fun f => congrFun h (.inr f))⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [relocate,Matrix.submatrix_apply,unpackCoherentEnvironment,
    Equiv.coe_fn_symm_mk,Matrix.kronecker_apply,Matrix.one_apply,henv]
  by_cases hr : r=s <;> by_cases hf : f=g <;> simp [hr,hf]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_state_trace_environment (S : LegalSchedule order) (t : ℕ) :
    ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) t).reindex unpackCoherentEnvironment).marginalRight=
      S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) t := by
  classical
  unfold LegalSchedule.state
  rw [density_reindex_encode]
  apply density_ext
  change partialTraceRight (_*((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex
    unpackCoherentEnvironment).matrix*_)= _
  rw [unpack_coherent_unitary,partialTraceRight_local_isometry _
    (1 : CMatrix (Basis F) _) (by simp [IsEncoding])]
  have hm := congrArg Density.matrix (coherentInitial_trace_environment (D:=D) (F:=F) (Z:=Z))
  change (S.cumulative t ⊗ₖ 1)*
    (((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex unpackCoherentEnvironment).marginalRight).matrix*
      (S.cumulative t ⊗ₖ 1)ᴴ= _
  rw [hm]
  rfl

theorem coherentAveragedInitial_matrix :
    (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)).matrix=
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(quantumScheduleInitial (D:=D) (Z:=Z) f).matrix := by
  unfold coherentAveragedInitial
  ext a b
  simp only [Density.reindex,Matrix.submatrix_apply,quantumFormationAverage_catalog_matrix,
    Matrix.smul_apply,Matrix.sum_apply,quantumScheduleInitial,smul_eq_mul]

def conditionedReferenceAccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (f : F → Bool) :=
  ((S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val).reindex
    (referenceAccessChart (accessSet (order:=order) c J))).marginalRight

/-- Actual formation mean on the original Ref/access source, after the same
physical schedule and with E_F traced only as an inaccessible register. -/
theorem coherent_referenceAccess_average (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (referenceAccess (coherentScheduleState S c J)).matrix=
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(conditionedReferenceAccess S c J f).matrix := by
  rw [coherentScheduleState,coherent_trace_referenceAccess,coherent_state_trace_environment]
  have hs : (S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) c.val).matrix=
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val).matrix := by
    change (S.cumulative c.val ⊗ₖ 1)*(coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)).matrix*
      (S.cumulative c.val ⊗ₖ 1)ᴴ= _
    rw [coherentAveragedInitial_matrix,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    rfl
  ext a b
  simp only [Density.marginalRight,Density.reindex,partialTraceRight,Matrix.submatrix_apply,
    hs,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [conditionedReferenceAccess,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Finset.mul_sum]

end SixBirdsBH.Recovery
