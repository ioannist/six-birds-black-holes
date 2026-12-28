import SixBirdsBH.Recovery.TwoCoordinate.Advice
import SixBirdsBH.Recovery.BudgetIntervals
import SixBirdsBH.Recovery.CoherentCollapse
import SixBirdsBH.Decoding.PartialCutClassicalCompiler

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery.TwoCoordinate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCutClassicalCompiler SixBirdsBH.Decoding.PartialCutCoherentCompiler
variable {D F Z A : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem law_classical_budget_interval (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (b : ℕ) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawClassicalRecovery S c J rounding K) ↔ operationalBudget S c≤b ∧ b≤n-c.val := by
  rw [← operationalAtBudget_iff_interval S c b]
  constructor
  · rintro ⟨J,hJ,hcard,hs⟩
    exact ⟨J,hJ,hcard,(law_classical_recovery_iff S c J rounding K).mp hs⟩
  · rintro ⟨J,hJ,hcard,hs⟩
    exact ⟨J,hJ,hcard,(law_classical_recovery_iff S c J rounding K).mpr hs⟩

theorem law_coherent_budget_interval (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (b : ℕ) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawCoherentRecovery S c J rounding K) ↔ coherentBudget S c≤b ∧ b≤n-c.val := by
  rw [← coherentAtBudget_iff_interval S c b]
  constructor
  · rintro ⟨J,hJ,hcard,hs⟩
    exact ⟨J,hJ,hcard,(law_coherent_recovery_iff S c J rounding K).mp hs⟩
  · rintro ⟨J,hJ,hcard,hs⟩
    exact ⟨J,hJ,hcard,(law_coherent_recovery_iff S c J rounding K).mpr hs⟩

/-- The least successful physical grade is the already-declared original
budget for EVERY law, including the entropy-optimal repaired law. -/
theorem law_classical_least_grade (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=operationalBudget S c ∧ LawClassicalRecovery S c J rounding K) ∧
    (∀ b,b<operationalBudget S c → ¬∃ J : Finset (ClassicalWires D F Z),
      LegalInterior (order:=order) c J ∧ J.card=b ∧ LawClassicalRecovery S c J rounding K) := by
  constructor
  · obtain ⟨J,hJ,hcard,hs⟩ := operationalBudget_spec S c
    exact ⟨J,hJ,hcard,(law_classical_recovery_iff S c J rounding K).mpr hs⟩
  · intro b hb hs
    exact Nat.not_le_of_gt hb ((law_classical_budget_interval S c rounding K b).mp hs).1

theorem law_coherent_least_grade (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=coherentBudget S c ∧ LawCoherentRecovery S c J rounding K) ∧
    (∀ b,b<coherentBudget S c → ¬∃ J : Finset (ClassicalWires D F Z),
      LegalInterior (order:=order) c J ∧ J.card=b ∧ LawCoherentRecovery S c J rounding K) := by
  constructor
  · obtain ⟨J,hJ,hcard,hs⟩ := coherentBudget_spec S c
    exact ⟨J,hJ,hcard,(law_coherent_recovery_iff S c J rounding K).mpr hs⟩
  · intro b hb hs
    exact Nat.not_le_of_gt hb ((law_coherent_budget_interval S c rounding K b).mp hs).1

theorem classical_positive_budget_blocks_law_only (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A))
    (hb : 0<operationalBudget S c) : ¬LawClassicalRecovery S c ∅ rounding K := by
  intro hs
  have hh := (law_classical_budget_interval S c rounding K 0).mp
    ⟨∅,(by simp [LegalInterior]),rfl,hs⟩
  omega

theorem coherent_positive_budget_blocks_law_only (S : LegalSchedule order) (c : EvaporationClock n)
    (rounding : ℝ → A) (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A))
    (hb : 0<coherentBudget S c) : ¬LawCoherentRecovery S c ∅ rounding K := by
  intro hs
  have hh := (law_coherent_budget_interval S c rounding K 0).mp
    ⟨∅,(by simp [LegalInterior]),rfl,hs⟩
  omega

section NativeReturn
universe u
/- The existing native compiler APIs use one shared register universe.
The law/advice/budget theorems above retain their independent universes. -/
variable {Dₙ Fₙ Zₙ : Type u} [Fintype Dₙ] [DecidableEq Dₙ] [Fintype Fₙ] [DecidableEq Fₙ]
  [Fintype Zₙ] [DecidableEq Zₙ] {nₙ : ℕ} {orderₙ : ClassicalWires Dₙ Fₙ Zₙ ≃ Fin nₙ}

/-- Actual decoder realization AT the original minimum interior acquisition
budget. The gate/depth bound is a recovery bill, separate from prediction loss. -/
theorem classical_minimum_access_has_native_decoder (S : LegalSchedule orderₙ) (c : EvaporationClock nₙ) :
    ∃ J : Finset (ClassicalWires Dₙ Fₙ Zₙ),LegalInterior (order:=orderₙ) c J ∧ J.card=operationalBudget S c ∧
    ∃ depth≤classicalGateBound (order:=orderₙ) c J+1,
    ∃ code : MultiCode (Selected (accessSet (order:=orderₙ) c J)) (Dₙ → Bool) (Fintype.card Dₙ) depth,
      (∀ diary formation,codeReadout code (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary) ∧
      code.1.val=Fintype.card Dₙ ∧ multiGateCount code.2.1.val≤classicalGateBound (order:=orderₙ) c J ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  obtain ⟨J,hJ,hcard,hs⟩ := operationalBudget_spec S c
  refine ⟨J,hJ,hcard,?_⟩
  exact original_classical_native_compiler S c J ((classical_descriptive_iff_operational S c J).mpr hs)

theorem coherent_minimum_access_has_native_decoder (S : LegalSchedule orderₙ) (c : EvaporationClock nₙ) :
    ∃ J : Finset (ClassicalWires Dₙ Fₙ Zₙ),LegalInterior (order:=orderₙ) c J ∧ J.card=coherentBudget S c ∧
    ∃ depth≤compilationBound (order:=orderₙ) c J,
    ∃ code : QuantumCode (Selected (accessSet (order:=orderₙ) c J)) Dₙ (Fintype.card Dₙ) depth,
      QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) code ∧
      (∀ f : Fₙ → Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f) code) ∧
      code.1.1.val=Fintype.card Dₙ ∧ multiGateCount code.1.2.1.val≤compilationBound (order:=orderₙ) c J ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  obtain ⟨J,hJ,hcard,hs⟩ := coherentBudget_spec S c
  exact ⟨J,hJ,hcard,original_coherent_native_compiler S c J hs⟩

/-- Once interior acquisition vanishes, a real radiation-only decoder exists
with the declared paid cap/bill. Law repair alone still does not decode the
constant spectral lens (diary_not_function_of_law_lens). -/
theorem classical_zero_budget_native_decoder (S : LegalSchedule orderₙ) (c : EvaporationClock nₙ)
    (hz : operationalBudget S c=0) :
    ∃ depth≤classicalGateBound (order:=orderₙ) c ∅+1,
    ∃ code : MultiCode (Selected (accessSet (order:=orderₙ) c ∅)) (Dₙ → Bool) (Fintype.card Dₙ) depth,
      (∀ diary formation,codeReadout code (classicalAccessDensity S c ∅ diary formation)=FiniteLaw.point diary) ∧
      code.1.val=Fintype.card Dₙ ∧ multiGateCount code.2.1.val≤classicalGateBound (order:=orderₙ) c ∅ ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  obtain ⟨J,_,hcard,hs⟩ := operationalBudget_spec S c
  rw [hz] at hcard
  have he : J=∅ := Finset.card_eq_zero.mp hcard
  subst J
  exact original_classical_native_compiler S c ∅ ((classical_descriptive_iff_operational S c ∅).mpr hs)

theorem coherent_zero_budget_native_decoder (S : LegalSchedule orderₙ) (c : EvaporationClock nₙ)
    (hz : coherentBudget S c=0) :
    ∃ depth≤compilationBound (order:=orderₙ) c ∅,
    ∃ code : QuantumCode (Selected (accessSet (order:=orderₙ) c ∅)) Dₙ (Fintype.card Dₙ) depth,
      QuantumExactSuccess (referenceAccess (coherentScheduleState S c ∅)) code ∧
      (∀ f : Fₙ → Bool,QuantumExactSuccess (conditionedReferenceAccess S c ∅ f) code) ∧
      code.1.1.val=Fintype.card Dₙ ∧ multiGateCount code.1.2.1.val≤compilationBound (order:=orderₙ) c ∅ ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  exact original_coherent_native_compiler S c ∅ ((coherentBudget_zero_iff S c).mp hz)

end NativeReturn

end SixBirdsBH.Recovery.TwoCoordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_classical_budget_interval
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_coherent_budget_interval
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_classical_least_grade
#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_coherent_least_grade
#print axioms SixBirdsBH.Recovery.TwoCoordinate.classical_positive_budget_blocks_law_only
#print axioms SixBirdsBH.Recovery.TwoCoordinate.coherent_positive_budget_blocks_law_only
#print axioms SixBirdsBH.Recovery.TwoCoordinate.classical_minimum_access_has_native_decoder
#print axioms SixBirdsBH.Recovery.TwoCoordinate.coherent_minimum_access_has_native_decoder
#print axioms SixBirdsBH.Recovery.TwoCoordinate.classical_zero_budget_native_decoder
#print axioms SixBirdsBH.Recovery.TwoCoordinate.coherent_zero_budget_native_decoder
