import SixBirdsBH.Recovery.InputKernel.Quantum
import SixBirdsBH.Recovery.InputKernel.Classical

/-! UNCHECKED until focused receipt. Return to the ORIGINAL semantic success
and interior-budget predicates, AFTER constructing the actual native codes.
Necessity and sufficiency remain visibly separate; no success is an input to
any kernel-derived frame or native-code constructor. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem noBadQ_coherent_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) : CoherentSuccess S c J := by
  classical
  let code := quantumCode S c J hQ
  letI : Fintype (MultiHistory code.1.2.1.val) := SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  apply (coherent_schedule_decoupled_iff_recovery S c J).mpr
  exact coherent_of_family (referenceAccess (coherentScheduleState S c J)) (quantumCodeFamily code)
    ((quantumCodeFamily_run code _).trans (noBadQ_code_exact S c J hQ))

theorem noBadC_classical_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) : ClassicalSuccess S c J := by
  intro a a' he
  dsimp only at he
  funext d
  have h1 := noBadC_original_source_eigen S c J hC d a.1 a.2
  have h2 := noBadC_original_source_eigen S c J hC d a'.1 a'.2
  rw [he] at h1
  have hh := congrArg Matrix.trace (h1.symm.trans h2)
  simp only [Matrix.trace_smul,(classicalAccessDensity S c J a'.1 a'.2).trace_one,
    smul_eq_mul,mul_one] at hh
  cases ha:a.1 d <;> cases hb:a'.1 d
  all_goals first | rfl | norm_num [ha,hb] at hh

/-- The new constructive sufficiency is paired with the independently owned
original-source NECESSITY, not used to supply its own frame. -/
theorem noBadQ_iff_coherent_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    NoBadQ (S.compiled c.val) (accessSet (order:=order) c J) ↔ CoherentSuccess S c J := by
  constructor
  · exact noBadQ_coherent_success S c J
  · intro hs v hv d
    exact successful_input_complement_diary_zero S c J hs v hv.1 hv.2 d

theorem noBadC_iff_classical_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    NoBadC (S.compiled c.val) (accessSet (order:=order) c J) ↔ ClassicalSuccess S c J := by
  constructor
  · exact noBadC_classical_success S c J
  · intro hs v hv d
    exact classical_input_complement_diaryX_zero S c J hs v hv.1 hv.2 d

theorem noBadQ_coherent_budget_le (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hJ:LegalInterior (order:=order) c J)
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) : coherentBudget S c≤J.card :=
  coherentBudget_le S c ⟨J,hJ,rfl,noBadQ_coherent_success S c J hQ⟩

theorem noBadC_classical_budgets_le (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hJ:LegalInterior (order:=order) c J)
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :
    descriptiveBudget S c≤J.card ∧ operationalBudget S c≤J.card := by
  have hs := noBadC_classical_success S c J hC
  exact ⟨descriptiveBudget_le S c ⟨J,hJ,rfl,hs⟩,
    operationalBudget_le S c ⟨J,hJ,rfl,(classical_descriptive_iff_operational S c J).mp hs⟩⟩

#print axioms noBadQ_coherent_success
#print axioms noBadC_classical_success
#print axioms noBadQ_iff_coherent_success
#print axioms noBadC_iff_classical_success
#print axioms noBadQ_coherent_budget_le
#print axioms noBadC_classical_budgets_le
end SixBirdsBH.Recovery.InputKernel
