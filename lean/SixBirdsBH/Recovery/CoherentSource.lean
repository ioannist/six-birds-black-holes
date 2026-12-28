import SixBirdsBH.Recovery.CoherentCarrier
import SixBirdsBH.Recovery.Restriction
import SixBirdsBH.Recovery.FlatCatalog
import SixBirdsBH.Evaporation.PreparedMarginals

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z]

def coherentPhysicalWires : (QuantumWires D F Z ⊕ F) ≃ (ClassicalWires D F Z ⊕ (D ⊕ F)) :=
  (Equiv.sumCongr quantumPhysicalSplit (Equiv.refl F)).trans (Equiv.sumAssoc _ _ _)

/-- Original full formation purification, with physical wires first and
separately tagged Ref and E_F in the untouched environment. -/
def coherentInitial : Density (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) :=
  ((((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
    (sumBasisEquiv (QuantumWires D F Z) F).symm).reindex
      (wireBasisEquiv coherentPhysicalWires)).reindex (sumBasisEquiv _ _))

theorem coherentInitial_prepared : HasCliffordPreparation
    ((coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex (sumBasisEquiv _ _).symm) := by
  unfold coherentInitial
  rw [density_reindex_symm]
  exact quantumFormationPurified_prepared.relabel coherentPhysicalWires

theorem coherentInitial_pure : HasPureKet (coherentInitial (D:=D) (F:=F) (Z:=Z)) :=
  ((quantumFormationPurified_hasPureKet.reindex _).reindex _).reindex _

def coherentChart (J : Finset (ClassicalWires D F Z)) :
    (Basis (ClassicalWires D F Z) × Basis (D ⊕ F)) ≃
      (Basis D × (Basis (Selected J) × (Basis (Unselected J) × Basis F))) where
  toFun p := ((fun d => p.2 (.inl d)),((fun a => p.1 a.val),
    ((fun b => p.1 b.val),(fun f => p.2 (.inr f)))))
  invFun p := ((fun w => if hw : w∈J then p.2.1 ⟨w,hw⟩ else p.2.2.1 ⟨w,hw⟩),
    Sum.elim p.1 p.2.2.2)
  left_inv p := by
    apply Prod.ext
    · funext w
      by_cases hw : w∈J <;> simp [hw]
    · funext w
      cases w <;> rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext w
        simp [w.property]
      · apply Prod.ext
        · funext w
          simp [w.property]
        · rfl

def coherentComplementChart (J : Finset (ClassicalWires D F Z)) :
    (Basis (Unselected J) × Basis (D ⊕ F)) ≃ (Basis D × (Basis (Unselected J) × Basis F)) where
  toFun p := ((fun d => p.2 (.inl d)),(p.1,(fun f => p.2 (.inr f))))
  invFun p := (p.2.1,Sum.elim p.1 p.2.2)
  left_inv p := by apply Prod.ext; rfl; funext w; cases w <;> rfl
  right_inv _ := rfl

theorem coherent_access_diagram (J : Finset (ClassicalWires D F Z)) :
    (coherentChart J).trans accessFirst=(accessChart (E:=D ⊕ F) J).trans
      (Equiv.prodCongr (Equiv.refl _) (coherentComplementChart J)) := by
  apply Equiv.ext
  intro p
  rfl

theorem coherent_access_return (J : Finset (ClassicalWires D F Z))
    (ρ : Density (Basis (ClassicalWires D F Z) × Basis (D ⊕ F))) :
    accessMarginal (ρ.reindex (coherentChart J))=selectedDensity J ρ := by
  classical
  unfold accessMarginal selectedDensity
  rw [density_reindex_trans,coherent_access_diagram,← density_reindex_trans,density_marginal_reindex_prod]
  rfl

variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def coherentScheduleState (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val).reindex
    (coherentChart (accessSet (order:=order) c J))

theorem coherentScheduleState_pure (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : HasPureKet (coherentScheduleState S c J) := by
  classical
  exact (S.state_hasPureKet coherentInitial_pure c.val).reindex _

theorem coherentScheduleState_flat (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ∃ α : ℝ,0<α ∧ (accessMarginal (coherentScheduleState S c J)).matrix*
      (accessMarginal (coherentScheduleState S c J)).matrix=
        α • (accessMarginal (coherentScheduleState S c J)).matrix := by
  let ρ := coherentInitial (D:=D) (F:=F) (Z:=Z)
  obtain ⟨prep,hprep⟩ := coherentInitial_prepared (D:=D) (F:=F) (Z:=Z)
  let cut := selectedCut (E:=D ⊕ F) (accessSet (order:=order) c J)
  let word := S.extendedWord (D ⊕ F) c.val
  obtain ⟨α,hα,hflat⟩ := evolved_basis_common_flat cut (prep++word)
  refine ⟨α,hα,?_⟩
  have hf := hflat (fun _ => false)
  change (evolvedAtCut cut (prep++word) (basisState (zeroWord _))).marginalRight.matrix*
    (evolvedAtCut cut (prep++word) (basisState (zeroWord _))).marginalRight.matrix=
      α • (evolvedAtCut cut (prep++word) (basisState (zeroWord _))).marginalRight.matrix at hf
  simp_rw [← evolvedAtCut_prepend,hprep] at hf
  dsimp only [cut,word] at hf
  rw [schedule_selected_cut] at hf
  simpa only [coherentScheduleState,coherent_access_return] using hf

end SixBirdsBH.Recovery
