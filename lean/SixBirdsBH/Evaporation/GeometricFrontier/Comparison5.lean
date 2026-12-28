import SixBirdsBH.Evaporation.GeometricFrontier.Return5
import SixBirdsBH.Evaporation.GeometricFrontier.FamilySource5
import SixBirdsBH.Recovery.BudgetIntervals

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction SixBirdsBH.Decoding

/-- Three distinct fixed-incidence source models, sharing only proved adapters. -/
inductive ComparisonFamily where
  | geometric | gate | brick

def comparisonSchedule5 (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) :
    LegalSchedule originalOrder5 := match family with
  | .geometric => originalNetworkSchedule5 w0 wL wR wT
  | .gate => originalGateSchedule5 w0 wL wR wT
  | .brick => originalBrickSchedule5 w0 wL wR wT

def comparisonDensity5 {E : Type*} [Fintype E] [DecidableEq E]
    (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (σ : Density (PairSpace × Basis E)) : Density (Basis (Fin 5) × Basis E) := match family with
  | .geometric => frontierDensity5 w0 wL wR wT t σ
  | .gate => gateDensity5 w0 wL wR wT t σ
  | .brick => brickDensity5 w0 wL wR wT t σ

variable (family : ComparisonFamily)

theorem comparison_classical_source5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    comparisonDensity5 family w0 wL wR wT t (classicalDFInput5 d f) =
      ((comparisonSchedule5 family w0 wL wR wT).state (classicalScheduleInitial (Z:=OriginalZ5) d f) t).reindex
        (originalNumericChart5 (Fin 0)) := by
  cases family with
  | geometric => exact original_classical_frontier5 w0 wL wR wT t d f
  | gate => exact gate_original_classical5 w0 wL wR wT t d f
  | brick => exact brick_original_classical5 w0 wL wR wT t d f

theorem comparison_quantum_source5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    comparisonDensity5 family w0 wL wR wT t (quantumDFInput5 f) =
      ((comparisonSchedule5 family w0 wL wR wT).state (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t).reindex
        (originalNumericChart5 OriginalD5) := by
  cases family with
  | geometric => exact original_quantum_frontier5 w0 wL wR wT t f
  | gate => exact gate_original_quantum5 w0 wL wR wT t f
  | brick => exact brick_original_quantum5 w0 wL wR wT t f

theorem comparison_classical_purified_source5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) :
    comparisonDensity5 family w0 wL wR wT t (classicalPurifiedDFInput5 d) =
      ((comparisonSchedule5 family w0 wL wR wT).state (classicalFormationPurified (F:=OriginalF5) (Z:=OriginalZ5) d) t).reindex
        (originalNumericChart5 OriginalF5) := by
  cases family with
  | geometric => exact original_classical_purified_frontier5 w0 wL wR wT t d
  | gate => exact gate_original_classical_purified5 w0 wL wR wT t d
  | brick => exact brick_original_classical_purified5 w0 wL wR wT t d

theorem comparison_coherent_source5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
     :
    comparisonDensity5 family w0 wL wR wT t coherentDFInput5 =
      ((comparisonSchedule5 family w0 wL wR wT).state (coherentInitial (D:=OriginalD5) (F:=OriginalF5) (Z:=OriginalZ5)) t).reindex
        (originalNumericChart5 (OriginalD5 ⊕ OriginalF5)) := by
  cases family with
  | geometric => exact original_coherent_frontier5 w0 wL wR wT t
  | gate => exact gate_original_coherent5 w0 wL wR wT t
  | brick => exact brick_original_coherent5 w0 wL wR wT t
def comparisonTagged5 (family : ComparisonFamily) {E : Type*} [Fintype E] [DecidableEq E]
    (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :=
  (comparisonDensity5 family w0 wL wR wT t σ).reindex (originalNumericChart5 E).symm

def comparisonClassicalAccess5 (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :=
  selectedDensity (networkAccess5 c J) (comparisonTagged5 family w0 wL wR wT c.val (classicalDFInput5 d f))

def comparisonQuantumReferenceAccess5 (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (f : OriginalF5 → Bool) :=
  ((comparisonTagged5 family w0 wL wR wT c.val (quantumDFInput5 f)).reindex
    (referenceAccessChart (networkAccess5 c J))).marginalRight

def comparisonCoherentState5 (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :=
  (comparisonTagged5 family w0 wL wR wT c.val coherentDFInput5).reindex (coherentChart (networkAccess5 c J))

theorem comparison_classical_access5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    comparisonClassicalAccess5 family w0 wL wR wT c J d f =
      classicalAccessDensity (comparisonSchedule5 family w0 wL wR wT) c J d f := by
  unfold comparisonClassicalAccess5 comparisonTagged5
  rw [comparison_classical_source5,density_reindex_symm]
  rfl

theorem comparison_quantum_reference_access5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (f : OriginalF5 → Bool) :
    comparisonQuantumReferenceAccess5 family w0 wL wR wT c J f =
      conditionedReferenceAccess (comparisonSchedule5 family w0 wL wR wT) c J f := by
  unfold comparisonQuantumReferenceAccess5 comparisonTagged5
  rw [comparison_quantum_source5,density_reindex_symm]
  rfl

theorem comparison_coherent_state5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    comparisonCoherentState5 family w0 wL wR wT c J =
      coherentScheduleState (comparisonSchedule5 family w0 wL wR wT) c J := by
  unfold comparisonCoherentState5 comparisonTagged5
  rw [comparison_coherent_source5,density_reindex_symm]
  rfl

/-- Actual original cuts: the current beta/reserved-blank frontier is used. -/
theorem comparison_classical_cut5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    (comparisonTagged5 family w0 wL wR wT t (classicalDFInput5 d f)).reindex (LegalSchedule.chart originalOrder5 t) =
      (comparisonSchedule5 family w0 wL wR wT).atCut (classicalScheduleInitial (Z:=OriginalZ5) d f) t := by
  unfold comparisonTagged5
  rw [comparison_classical_source5,density_reindex_symm]
  rfl

theorem comparison_quantum_cut5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    (comparisonTagged5 family w0 wL wR wT t (quantumDFInput5 f)).reindex (LegalSchedule.chart originalOrder5 t) =
      (comparisonSchedule5 family w0 wL wR wT).atCut (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t := by
  unfold comparisonTagged5
  rw [comparison_quantum_source5,density_reindex_symm]
  rfl

theorem comparison_classical_entropy5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    renyiTwoBits (((comparisonTagged5 family w0 wL wR wT (min t 5) (classicalDFInput5 d f)).reindex
      (LegalSchedule.chart originalOrder5 (min t 5))).marginalRight) =
      (comparisonSchedule5 family w0 wL wR wT).entropy (classicalScheduleInitial (Z:=OriginalZ5) d f) t := by
  rw [comparison_classical_cut5]
  rfl

theorem comparison_quantum_entropy5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    renyiTwoBits (((comparisonTagged5 family w0 wL wR wT (min t 5) (quantumDFInput5 f)).reindex
      (LegalSchedule.chart originalOrder5 (min t 5))).marginalRight) =
      (comparisonSchedule5 family w0 wL wR wT).entropy (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t := by
  rw [comparison_quantum_cut5]
  rfl

abbrev ComparisonClassicalSuccess5 (family : ComparisonFamily) (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :=
  DescriptiveRecovery (fun l : (OriginalD5→Bool) × (OriginalF5→Bool) =>
    comparisonClassicalAccess5 family w0 wL wR wT c J l.1 l.2) Prod.fst

theorem comparison_classical_kernel_iff5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    ComparisonClassicalSuccess5 family w0 wL wR wT c J ↔
      InputKernel.NoBadC ((comparisonSchedule5 family w0 wL wR wT).compiled c.val) (networkAccess5 c J) := by
  change DescriptiveRecovery _ Prod.fst ↔ _
  simp_rw [comparison_classical_access5]
  exact (InputKernel.noBadC_iff_classical_success _ _ _).symm

theorem comparison_coherent_kernel_iff5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    Decoupled (comparisonCoherentState5 family w0 wL wR wT c J) ↔
      InputKernel.NoBadQ ((comparisonSchedule5 family w0 wL wR wT).compiled c.val) (networkAccess5 c J) := by
  rw [comparison_coherent_state5]
  exact (InputKernel.noBadQ_iff_coherent_success _ _ _).symm

theorem comparison_classical_native5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (hs : ComparisonClassicalSuccess5 family w0 wL wR wT c J) :
    ∃depth≤InputKernel.classicalRecoveryBound (order:=originalOrder5) c J+1,
    ∃code : MultiCode (Selected (networkAccess5 c J)) (OriginalD5→Bool) 1 depth,
      (∀d f,codeReadout code (comparisonClassicalAccess5 family w0 wL wR wT c J d f)=FiniteLaw.point d) ∧
      code.1.val=1 ∧ multiGateCount code.2.1.val≤InputKernel.classicalRecoveryBound (order:=originalOrder5) c J ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  have hC := (comparison_classical_kernel_iff5 family w0 wL wR wT c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hbill⟩ := InputKernel.noBadC_native_recovery
    (comparisonSchedule5 family w0 wL wR wT) c J hC
  refine ⟨depth,hdepth,code,?_,hbill⟩
  intro d f
  rw [comparison_classical_access5]
  exact hret d f

theorem comparison_coherent_native5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (hs : Decoupled (comparisonCoherentState5 family w0 wL wR wT c J)) :
    ∃depth≤InputKernel.quantumGateBound (order:=originalOrder5) c J,
    ∃code : QuantumCode (Selected (networkAccess5 c J)) OriginalD5 1 depth,
      QuantumExactSuccess (referenceAccess (comparisonCoherentState5 family w0 wL wR wT c J)) code ∧
      (∀f,QuantumExactSuccess (comparisonQuantumReferenceAccess5 family w0 wL wR wT c J f) code) ∧
      code.1.1.val=1 ∧ multiGateCount code.1.2.1.val≤InputKernel.quantumGateBound (order:=originalOrder5) c J ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  have hQ := (comparison_coherent_kernel_iff5 family w0 wL wR wT c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hform,hbill⟩ := InputKernel.noBadQ_native_recovery
    (comparisonSchedule5 family w0 wL wR wT) c J hQ
  refine ⟨depth,hdepth,code,?_,?_,hbill⟩
  · rw [comparison_coherent_state5]
    exact hret
  · intro f
    rw [comparison_quantum_reference_access5]
    exact hform f

/-- All three models return arbitrary DF/E correlation, with only original blanks fixed0. -/
theorem comparison_arbitrary_state5 {E : Type*} [Fintype E] [DecidableEq E]
    (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :
    comparisonDensity5 family w0 wL wR wT t σ =
      ((comparisonSchedule5 family w0 wL wR wT).state
        ((zeroBlankInput5 σ).reindex (originalNumericChart5 E).symm) t).reindex
          (originalNumericChart5 E) := by
  have hstate (S : LegalSchedule (Equiv.refl (Fin 5))) :
      S.state (zeroBlankInput5 σ) t =
        ((pullNumericSchedule originalOrder5 S).state
          ((zeroBlankInput5 σ).reindex (originalNumericChart5 E).symm) t).reindex
            (originalNumericChart5 E) := by
    have h := pull_state originalOrder5 S ((zeroBlankInput5 σ).reindex (originalNumericChart5 E).symm) t
    simpa only [originalNumericChart5,density_reindex_symm] using h.symm
  cases family with
  | geometric =>
    dsimp only [comparisonDensity5,comparisonSchedule5,originalNetworkSchedule5]
    rw [frontier_density_original_state5]
    exact hstate _
  | gate =>
    dsimp only [comparisonDensity5,comparisonSchedule5,originalGateSchedule5]
    rw [gate_density_original_state5]
    exact hstate _
  | brick =>
    dsimp only [comparisonDensity5,comparisonSchedule5,originalBrickSchedule5]
    rw [brick_density_original_state5]
    exact hstate _

/-- Exact semantic subset-budget adapter; this evaluates no minimum for any word. -/
theorem comparison_classical_budget5 (w0 wL wR wT : List (CliffordGate Bool))
    (c : EvaporationClock 5) (b : ℕ) :
    (∃J : Finset OriginalP5, LegalInterior (order:=originalOrder5) c J ∧ J.card=b ∧
      ComparisonClassicalSuccess5 family w0 wL wR wT c J) ↔
    descriptiveBudget (comparisonSchedule5 family w0 wL wR wT) c≤b ∧ b≤5-c.val := by
  change (∃J : Finset OriginalP5, LegalInterior (order:=originalOrder5) c J ∧ J.card=b ∧
    DescriptiveRecovery (fun l : (OriginalD5→Bool) × (OriginalF5→Bool) =>
      comparisonClassicalAccess5 family w0 wL wR wT c J l.1 l.2) Prod.fst) ↔ _
  simp_rw [comparison_classical_access5]
  exact descriptiveAtBudget_iff_interval _ _ _

theorem comparison_coherent_budget5 (w0 wL wR wT : List (CliffordGate Bool))
    (c : EvaporationClock 5) (b : ℕ) :
    (∃J : Finset OriginalP5, LegalInterior (order:=originalOrder5) c J ∧ J.card=b ∧
      Decoupled (comparisonCoherentState5 family w0 wL wR wT c J)) ↔
    coherentBudget (comparisonSchedule5 family w0 wL wR wT) c≤b ∧ b≤5-c.val := by
  simp_rw [comparison_coherent_state5]
  exact coherentAtBudget_iff_interval _ _ _

#print axioms comparison_arbitrary_state5
#print axioms comparison_classical_budget5
#print axioms comparison_coherent_budget5
#print axioms comparison_classical_access5
#print axioms comparison_quantum_reference_access5
#print axioms comparison_coherent_state5
#print axioms comparison_classical_cut5
#print axioms comparison_quantum_cut5
#print axioms comparison_classical_entropy5
#print axioms comparison_quantum_entropy5
#print axioms comparison_classical_kernel_iff5
#print axioms comparison_coherent_kernel_iff5
#print axioms comparison_classical_native5
#print axioms comparison_coherent_native5

#print axioms comparison_classical_source5
#print axioms comparison_quantum_source5
#print axioms comparison_classical_purified_source5
#print axioms comparison_coherent_source5
end SixBirdsBH.Evaporation.GeometricFrontier
