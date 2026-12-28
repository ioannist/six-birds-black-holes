import SixBirdsBH.Recovery.TwoCoordinate.Instance

noncomputable section
open scoped BigOperators ENNReal Matrix
namespace SixBirdsBH.Recovery.TwoCoordinate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Recovery
variable {D F Z A : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The finite entropy grid is a faithful encoding of the ORIGINAL real
clock/entropy lens on the actual primary sources, not a rounding assumption. -/
def classicalRealLens (S : LegalSchedule order)
    (h : EvaporationClock n × ClassicalLabel D F) : EvaporationClock n × ℝ :=
  (h.1,S.entropy (classicalScheduleInitial h.2.1 h.2.2) h.1.val)
def quantumRealLens (S : LegalSchedule order)
    (h : EvaporationClock n × (F → Bool)) : EvaporationClock n × ℝ :=
  (h.1,S.entropy (quantumScheduleInitial h.2) h.1.val)
def gridRead {n : ℕ} (y : GridState n) : EvaporationClock n × ℝ := (y.1,(y.2.val:ℝ))

theorem classical_grid_real_return (S : LegalSchedule order)
    (h : EvaporationClock n × ClassicalLabel D F) :
    gridRead (classicalGridObservation S h)=classicalRealLens S h := by
  apply Prod.ext
  · rfl
  · exact classical_grid_exact S h.2.1 h.2.2 h.1.val

theorem quantum_grid_real_return (S : LegalSchedule order)
    (h : EvaporationClock n × (F → Bool)) :
    gridRead (quantumGridObservation S h)=quantumRealLens S h := by
  apply Prod.ext
  · rfl
  · exact quantum_grid_exact S h.2 h.1.val

theorem classical_real_grid_fibers (S : LegalSchedule order)
    (x y : EvaporationClock n × ClassicalLabel D F) :
    classicalRealLens S x=classicalRealLens S y ↔ classicalGridObservation S x=classicalGridObservation S y := by
  constructor
  · intro he
    have h := congrArg (fun z : EvaporationClock n × ℝ => (z.1,entropyIndex n z.2)) he
    simpa [classicalRealLens,classicalGridObservation,classicalScheduleObservation] using h
  · intro he
    have h := congrArg gridRead he
    simpa only [classical_grid_real_return] using h

theorem quantum_real_grid_fibers (S : LegalSchedule order)
    (x y : EvaporationClock n × (F → Bool)) :
    quantumRealLens S x=quantumRealLens S y ↔ quantumGridObservation S x=quantumGridObservation S y := by
  constructor
  · intro he
    have h := congrArg (fun z : EvaporationClock n × ℝ => (z.1,entropyIndex n z.2)) he
    simpa [quantumRealLens,quantumGridObservation,quantumScheduleObservation] using h
  · intro he
    have h := congrArg gridRead he
    simpa only [quantum_grid_real_return] using h

/-- Direct original-source B.4, classical task. The prediction/prior and full
catalogue recovery quantifiers are deliberately separate. No cost inequality
between predictive memory, interior acquisition and decoder gates is asserted. -/
theorem original_classical_two_coordinate [Nonempty D]
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ClassicalLabel D F))
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    let q := classicalScheduleObservation S rounding
    let P := fun h => (scheduleMicroKernel h).push q
    predictiveLoss μ q P (classicalScheduleTrueKernel S rounding)=0 ∧
    (∀ K',predictiveLoss μ q P (classicalScheduleTrueKernel S rounding)≤predictiveLoss μ q P K') ∧
    predictiveLoss μ (unitMemory q) P (fun y => classicalScheduleTrueKernel S rounding y.1)=0 ∧
    (∀ x y,unitMemory q x=unitMemory q y ↔ q x=q y) ∧
    (∀ b,(∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawClassicalRecovery S c J rounding K) ↔ operationalBudget S c≤b ∧ b≤n-c.val) ∧
    ¬∃ decode : AdviceIndex n A → (D → Bool),
      ∀ l : ClassicalLabel D F,decode (classicalAdvice S rounding c K l)=l.1 := by
  obtain ⟨hz,hmin,hmemory,hfibers⟩ := classical_zero_memory_law_minimum S rounding μ
  exact ⟨hz,hmin,hmemory,hfibers,law_classical_budget_interval S c rounding K,
    diary_not_function_of_law_lens S c rounding K⟩

/-- Direct original-source B.4, coherent task. The operational advice family
returns the full Bell state with the original reference for EVERY formation
input; it is equivalent to the single original coherent criterion. -/
theorem original_coherent_two_coordinate
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool)))
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    let q := quantumScheduleObservation S rounding
    let P := fun h => (scheduleMicroKernel h).push q
    predictiveLoss μ q P (quantumScheduleTrueKernel S rounding)=0 ∧
    (∀ K',predictiveLoss μ q P (quantumScheduleTrueKernel S rounding)≤predictiveLoss μ q P K') ∧
    predictiveLoss μ (unitMemory q) P (fun y => quantumScheduleTrueKernel S rounding y.1)=0 ∧
    (∀ x y,unitMemory q x=unitMemory q y ↔ q x=q y) ∧
    (∀ J,LawCoherentRecovery S c J rounding K ↔ CoherentSuccess S c J) ∧
    (∀ b,(∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawCoherentRecovery S c J rounding K) ↔ coherentBudget S c≤b ∧ b≤n-c.val) := by
  obtain ⟨hz,hmin,hmemory,hfibers⟩ := quantum_zero_memory_law_minimum S rounding μ
  exact ⟨hz,hmin,hmemory,hfibers,fun J => law_coherent_recovery_iff S c J rounding K,
    law_coherent_budget_interval S c rounding K⟩

/-- Explicit law replacement invariance on each declared physical interior
resource grade. Classical and coherent criteria remain separate conjuncts. -/
theorem law_change_preserves_recovery_grades
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (K K' : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (b : ℕ) :
    ((∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawClassicalRecovery S c J rounding K) ↔
     (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawClassicalRecovery S c J rounding K')) ∧
    ((∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawCoherentRecovery S c J rounding K) ↔
     (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawCoherentRecovery S c J rounding K')) := by
  rw [law_classical_budget_interval,law_classical_budget_interval,
    law_coherent_budget_interval,law_coherent_budget_interval]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- On this original Clifford source the independently proved equality of
classical semantic and operational budgets carries the same law-invariant
physical grade interval to the semantic budget as well. -/
theorem law_classical_semantic_budget_interval
    (S : LegalSchedule order) (c : EvaporationClock n) (rounding : ℝ → A)
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) (b : ℕ) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      LawClassicalRecovery S c J rounding K) ↔ descriptiveBudget S c≤b ∧ b≤n-c.val := by
  rw [classical_budgets_equal]
  exact law_classical_budget_interval S c rounding K b

end SixBirdsBH.Recovery.TwoCoordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.original_classical_two_coordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.original_coherent_two_coordinate

#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_change_preserves_recovery_grades

#print axioms SixBirdsBH.Recovery.TwoCoordinate.law_classical_semantic_budget_interval

#print axioms SixBirdsBH.Recovery.TwoCoordinate.classical_real_grid_fibers
#print axioms SixBirdsBH.Recovery.TwoCoordinate.quantum_real_grid_fibers
