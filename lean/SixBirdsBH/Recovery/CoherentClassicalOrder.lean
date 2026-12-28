import SixBirdsBH.Recovery.ChoiClassicalReturn

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z E : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]

theorem selected_diagonal_block (A : Finset (ClassicalWires D F Z))
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis D))
    (σ : Density (Basis (ClassicalWires D F Z) × Basis E)) (r : Basis D) (α : ℂ)
    (h : ∀ p q,ρ.matrix (p,r) (q,r)=α*σ.marginalRight.matrix p q) :
    referenceBlock ((ρ.reindex (referenceAccessChart A)).marginalRight) r r=
      α • (selectedDensity A σ).matrix := by
  classical
  ext a b
  change (∑ e : Basis (Unselected A),ρ.matrix
    ((referenceAccessChart A).symm ((r,a),e))
    ((referenceAccessChart A).symm ((r,b),e)))= _
  simp only [referenceAccessChart,Equiv.coe_fn_symm_mk,h,Density.marginalRight,
    partialTraceRight,selectedDensity,Density.reindex,Matrix.submatrix_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Fintype.sum_prod_type]
  rfl

theorem encodedOperator_basis {R A : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype A] [DecidableEq A] (ρ : Density (R × A)) (r : R) :
    encodedOperator ρ (basisState r).matrix=(Fintype.card R : ℂ) • referenceBlock ρ r r := by
  classical
  ext a b
  simp [encodedOperator,basisState,Density.pure,Matrix.vecMulVec,Matrix.smul_apply,
    Matrix.sum_apply,ite_mul,mul_ite,apply_ite]

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The diagonal of the original physical Choi response returns the original
classical diary density after the same gates and physical selection. -/
theorem encoded_classical_access (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :
    encodedOperator (conditionedReferenceAccess S c J f) (basisState (flagWord d)).matrix=
      (classicalAccessDensity S c J d f).matrix := by
  classical
  rw [encodedOperator_basis]
  unfold conditionedReferenceAccess
  rw [selected_diagonal_block _ _ _ _ _ (quantum_state_diagonal S c.val d f)]
  rw [smul_smul,mul_inv_cancel₀]
  · exact one_smul _ _
  · exact_mod_cast Fintype.card_ne_zero (α:=Basis D)

/-- The very same channel that recovers every formation-conditioned Bell
source also decodes every original classical diary preparation. -/
theorem coherent_decoder_classical_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) K)
    (hM : ∀ f : F → Bool,(M.withReference (Basis D)).apply (conditionedReferenceAccess S c J f)=bellDensity (Basis D))
    (d : D → Bool) (f : F → Bool) :
    krausMap M.op (classicalAccessDensity S c J d f).matrix=(basisState (flagWord d)).matrix := by
  rw [← encoded_classical_access]
  exact M.recovery_left_inverse _ (hM f) _

theorem coherent_implies_classical_descriptive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) : ClassicalDescriptive S c J := by
  classical
  obtain ⟨k,M,hM⟩ := (coherent_schedule_uniform_iff S c J).mp h
  intro a b he
  have hd := coherent_decoder_classical_return S c J M hM a.1 a.2
  have hd' := coherent_decoder_classical_return S c J M hM b.1 b.2
  have hmat := congrArg Density.matrix he
  rw [hmat,hd'] at hd
  exact (flagWord_injective (basisState_injective (density_ext hd))).symm

theorem coherent_implies_classical_operational (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) : ClassicalOperational S c J :=
  (classical_descriptive_iff_operational S c J).mp (coherent_implies_classical_descriptive S c J h)

theorem classical_budget_le_coherent (S : LegalSchedule order) (c : EvaporationClock n) :
    descriptiveBudget S c≤coherentBudget S c ∧ operationalBudget S c≤coherentBudget S c := by
  obtain ⟨J,hJ,hcard,hs⟩ := coherentBudget_spec S c
  have hd := descriptiveBudget_le S c ⟨J,hJ,hcard,coherent_implies_classical_descriptive S c J hs⟩
  exact ⟨hd,by rwa [← classical_budgets_equal]⟩

theorem coherentBudget_initial_lower (S : LegalSchedule order) :
    Fintype.card D≤coherentBudget S (0 : EvaporationClock n) := by
  have h := (classical_budget_le_coherent S (0 : EvaporationClock n)).1
  rwa [descriptiveBudget_initial] at h

end SixBirdsBH.Recovery
