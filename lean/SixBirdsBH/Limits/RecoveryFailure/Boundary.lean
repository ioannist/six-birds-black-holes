import SixBirdsBH.Limits.RecoveryFailure.Kernel
import SixBirdsBH.Recovery.CoherentInitial

/-! UNCHECKED. Source boundaries with no normalized empty noncentral carrier,
no fictitious first draw, and no probability premise. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryFailure
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.InputKernel
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {N : ℕ} {order : ClassicalWires D F Z≃Fin N}

theorem no_diary_original_success [IsEmpty D] (S : LegalSchedule order)
    (c : EvaporationClock N) (J : Finset (ClassicalWires D F Z)) :
    CoherentSuccess S c J ∧ ClassicalSuccess S c J := by
  have hq := noBadQ_empty_diary (D:=D) (F:=F) (Z:=Z) (S.compiled c.val)
    (accessSet (order:=order) c J)
  exact ⟨noBadQ_coherent_success S c J hq,
    noBadC_classical_success S c J (noBadQ_implies_noBadC _ _ hq)⟩

theorem full_access_original_success (S : LegalSchedule order)
    (c : EvaporationClock N) (J : Finset (ClassicalWires D F Z))
    (hA:accessSet (order:=order) c J=Finset.univ) :
    CoherentSuccess S c J ∧ ClassicalSuccess S c J := by
  have hq : NoBadQ (S.compiled c.val) (accessSet (order:=order) c J) := by
    rw [hA]
    exact noBadQ_full _
  exact ⟨noBadQ_coherent_success S c J hq,
    noBadC_classical_success S c J (noBadQ_implies_noBadC _ _ hq)⟩

/-- Physical size0 has no diary and no source draw. This is an actual source
return, not cancellation in a zero-denominator support fraction. -/
theorem zero_physical_original_success (order0 : ClassicalWires D F Z≃Fin 0)
    (S : LegalSchedule order0) (c : EvaporationClock 0)
    (J : Finset (ClassicalWires D F Z)) :
    CoherentSuccess S c J ∧ ClassicalSuccess S c J := by
  letI : IsEmpty D := ⟨fun d=>Fin.elim0 (order0 (.inl d))⟩
  exact no_diary_original_success S c J

theorem zero_physical_original_budgets (order0 : ClassicalWires D F Z≃Fin 0)
    (S : LegalSchedule order0) :
    coherentBudget S 0=0 ∧ descriptiveBudget S 0=0 ∧ operationalBudget S 0=0 := by
  letI : IsEmpty D := ⟨fun d=>Fin.elim0 (order0 (.inl d))⟩
  simp only [coherentBudget_initial,descriptiveBudget_initial,operationalBudget_initial,Fintype.card_eq_zero]
  exact ⟨True.intro,True.intro,True.intro⟩

#print axioms no_diary_original_success
#print axioms full_access_original_success
#print axioms zero_physical_original_success
#print axioms zero_physical_original_budgets
end SixBirdsBH.Limits.RecoveryFailure
