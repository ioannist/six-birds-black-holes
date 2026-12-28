import SixBirdsBH.Recovery.BellMixtures
import SixBirdsBH.Recovery.SubsetBudgets

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def referenceEnvironmentChart :
    (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) ≃
      ((Basis D × Basis F) × Basis (ClassicalWires D F Z)) where
  toFun p := ((fun d => p.2 (.inl d),fun f => p.2 (.inr f)),p.1)
  invFun p := (p.2,Sum.elim p.1.1 p.1.2)
  left_inv p := by apply Prod.ext; rfl; funext w; cases w <;> rfl
  right_inv _ := rfl

theorem coherent_reference_environment_diagram :
    (sumBasisEquiv (QuantumWires D F Z) F).symm.trans
      ((wireBasisEquiv coherentPhysicalWires).trans
        ((sumBasisEquiv _ _).trans referenceEnvironmentChart))=
      quantumFormationReferenceEquiv (D:=D) (F:=F) (Z:=Z) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  · funext w
    rcases w with d | f | z <;> rfl

theorem referenceEnvironment_unitary (U : CMatrix (Basis (ClassicalWires D F Z)) _) :
    relocate (referenceEnvironmentChart (D:=D) (F:=F) (Z:=Z))
      (U ⊗ₖ (1 : CMatrix (Basis (D ⊕ F)) _))=
      (1 : CMatrix (Basis D × Basis F) _) ⊗ₖ U := by
  ext ⟨⟨r,f⟩,p⟩ ⟨⟨s,g⟩,q⟩
  have he : (Sum.elim r f : Basis (D ⊕ F))=Sum.elim s g ↔ r=s ∧ f=g := by
    constructor
    · intro h
      exact ⟨funext (fun d => congrFun h (.inl d)),funext (fun f => congrFun h (.inr f))⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [relocate,Matrix.submatrix_apply,referenceEnvironmentChart,Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq,he]
  by_cases hr : r=s <;> by_cases hf : f=g <;> simp [hr,hf]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_reference_environment_preserved (S : LegalSchedule order) (t : ℕ) :
    ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) t).reindex referenceEnvironmentChart).marginalRight=
      maximallyMixed (Basis D × Basis F) := by
  classical
  have he : ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) t).reindex referenceEnvironmentChart)=
      interiorEvolution ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex referenceEnvironmentChart)
        (S.cumulative t) (S.cumulative_isClifford t).1 := by
    unfold LegalSchedule.state
    rw [density_reindex_encode]
    apply density_ext
    change _*_ * _= _
    rw [referenceEnvironment_unitary]
    rfl
  rw [he,interiorEvolution_marginal]
  unfold coherentInitial
  rw [density_reindex_trans,density_reindex_trans,density_reindex_trans,
    coherent_reference_environment_diagram]
  exact quantumFormationPurified_reference

theorem coherent_full_complement_diagram :
    (coherentChart (D:=D) (F:=F) (Z:=Z) Finset.univ).trans
      (referenceComplement.trans (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (fullComplementBasis (P:=ClassicalWires D F Z) (E:=F)))
        (wireBasisEquiv fullSelectedEquiv)))=referenceEnvironmentChart := by
  apply Equiv.ext
  intro p
  rfl

theorem coherent_full_complement_return
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis (D ⊕ F))) :
    (complementJoint (ρ.reindex (coherentChart Finset.univ))).reindex
      (Equiv.prodCongr (Equiv.refl _) (fullComplementBasis (P:=ClassicalWires D F Z) (E:=F)))=
      (ρ.reindex referenceEnvironmentChart).marginalRight := by
  classical
  unfold complementJoint
  rw [← density_marginal_reindex_prod _ _ (wireBasisEquiv fullSelectedEquiv),
    density_reindex_trans,density_reindex_trans,coherent_full_complement_diagram]

theorem coherent_full_decoupled (S : LegalSchedule order) (c : EvaporationClock n) :
    Decoupled ((S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
      (coherentChart Finset.univ)) := by
  classical
  let e := fullComplementBasis (P:=ClassicalWires D F Z) (E:=F)
  let σ := (maximallyMixed (Basis F)).reindex e.symm
  refine ⟨σ,?_⟩
  apply density_reindex_injective (Equiv.prodCongr (Equiv.refl _) e)
  rw [coherent_full_complement_return,coherent_reference_environment_preserved,← maximallyMixed_tensor]
  apply density_ext
  ext ⟨r,f⟩ ⟨s,g⟩
  simp [Density.reindex,Density.tensor,Matrix.kronecker_apply,σ]

theorem coherent_full_access_decoupled (S : LegalSchedule order) (c : EvaporationClock n) :
    Decoupled (coherentScheduleState S c (interiorSet (order:=order) c)) := by
  classical
  unfold coherentScheduleState
  rw [full_accessSet]
  exact coherent_full_decoupled S c

theorem coherent_full_access_recovers (S : LegalSchedule order) (c : EvaporationClock n) :
    CoherentRecovery (referenceAccess (coherentScheduleState S c (interiorSet (order:=order) c))) := by
  classical
  exact (coherent_schedule_decoupled_iff_recovery S c _).mp (coherent_full_access_decoupled S c)

theorem coherent_terminal_recovers (S : LegalSchedule order) :
    CoherentRecovery (referenceAccess (coherentScheduleState S (terminalClock n) ∅)) := by
  classical
  have he : interiorSet (order:=order) (terminalClock n)=∅ := by
    apply Finset.card_eq_zero.mp
    rw [interiorSet_card]
    simp [terminalClock]
  have hr := coherent_full_access_recovers S (terminalClock n)
  rw [he] at hr
  exact hr

end SixBirdsBH.Recovery
