import SixBirdsBH.Recovery.CoherentBudgets
import SixBirdsBH.Recovery.RadiationPersistence

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

/-- Put the untouched reference beside old radiation, leaving only the hole
in the factor on which the next legal physical step can act. -/
def jointRadiationChart (R H E : Type*) : (R × (H × E)) ≃ ((E × R) × H) where
  toFun p := ((p.2.2,p.1),p.2.1)
  invFun p := (p.1.2,(p.2,p.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem jointRadiation_unitary {R H E : Type*} [Fintype R] [DecidableEq R]
    [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] (U : CMatrix H H) :
    relocate (jointRadiationChart R H E)
      ((1 : CMatrix R R) ⊗ₖ (U ⊗ₖ (1 : CMatrix E E)))=
      (1 : CMatrix (E × R) _) ⊗ₖ U := by
  ext ⟨⟨e,r⟩,h⟩ ⟨⟨f,s⟩,j⟩
  simp only [relocate,Matrix.submatrix_apply,jointRadiationChart,Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases hr : r=s <;> by_cases he : e=f <;> simp [hr,he]

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin n}

theorem joint_radiation_preserved (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (t : ℕ) (ht : t<n) :
    (((S.state ρ (t+1)).reindex (LegalSchedule.chart order t)).reindex
      (jointRadiationChart _ _ _)).marginalRight=
      ((S.atCut ρ t).reindex (jointRadiationChart _ _ _)).marginalRight := by
  rw [S.state_succ_at_old_cut ρ t ht]
  have he : (interiorEvolution (S.atCut ρ t)
      (cliffordCircuitMatrix (S.word ⟨t,ht⟩) ⊗ₖ (1 : CMatrix (Basis E) _))
      (local_product_isometry _ 1 (cliffordCircuit_isClifford _).1 (by simp [IsEncoding]))).reindex
      (jointRadiationChart _ _ _)=
    interiorEvolution ((S.atCut ρ t).reindex (jointRadiationChart _ _ _))
      (cliffordCircuitMatrix (S.word ⟨t,ht⟩)) (cliffordCircuit_isClifford _).1 := by
    unfold interiorEvolution
    rw [density_reindex_encode]
    apply density_ext
    change _*_ * _= _
    rw [jointRadiation_unitary]
    rfl
  rw [he,interiorEvolution_marginal]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

theorem reference_radiation_diagram (c : EvaporationClock n) :
    (referenceAccessChart (radiationSet (order:=physicalOrder) c)).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (radiationSelection c)))
        (wireBasisEquiv (radiationComplement c)))=
      (LegalSchedule.chart physicalOrder c.val).trans (jointRadiationChart _ _ (Basis D)) := by
  apply Equiv.ext
  intro p
  rfl

theorem reference_radiation_return (c : EvaporationClock n)
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis D)) :
    ((ρ.reindex (referenceAccessChart (radiationSet (order:=physicalOrder) c))).marginalRight).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (radiationSelection c)))=
    ((ρ.reindex (LegalSchedule.chart physicalOrder c.val)).reindex
      (jointRadiationChart _ _ (Basis D))).marginalRight := by
  classical
  rw [← density_marginal_reindex_prod _ _ (wireBasisEquiv (radiationComplement c)),
    density_reindex_trans,reference_radiation_diagram,density_reindex_trans]

theorem reference_radiation_preserved (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (hc : c.val<n) (ρ : Density (Basis (ClassicalWires D F Z) × Basis D)) :
    ((S.state ρ (c.val+1)).reindex (referenceAccessChart (radiationSet (order:=physicalOrder) c))).marginalRight=
      ((S.state ρ c.val).reindex (referenceAccessChart (radiationSet (order:=physicalOrder) c))).marginalRight := by
  classical
  apply density_reindex_injective
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (radiationSelection c)))
  rw [reference_radiation_return,reference_radiation_return]
  exact joint_radiation_preserved S ρ c.val hc

end SixBirdsBH.Recovery
