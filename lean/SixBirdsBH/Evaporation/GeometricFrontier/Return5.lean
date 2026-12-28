import SixBirdsBH.Evaporation.GeometricFrontier.Original5
import SixBirdsBH.Recovery.InputKernel.Return

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction SixBirdsBH.Decoding

abbrev networkAccess5 (c : EvaporationClock 5) (J : Finset OriginalP5) :=
  accessSet (order:=originalOrder5) c J

def taggedFrontier5 {E : Type*} [Fintype E] [DecidableEq E]
    (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :=
  (frontierDensity5 w0 wL wR wT t σ).reindex (originalNumericChart5 E).symm

def networkClassicalAccess5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :=
  selectedDensity (networkAccess5 c J) (taggedFrontier5 w0 wL wR wT c.val (classicalDFInput5 d f))

def networkQuantumReferenceAccess5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (f : OriginalF5 → Bool) :=
  ((taggedFrontier5 w0 wL wR wT c.val (quantumDFInput5 f)).reindex
    (referenceAccessChart (networkAccess5 c J))).marginalRight

def networkCoherentState5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :=
  (taggedFrontier5 w0 wL wR wT c.val coherentDFInput5).reindex (coherentChart (networkAccess5 c J))

theorem network_classical_access5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    networkClassicalAccess5 w0 wL wR wT c J d f =
      classicalAccessDensity (originalNetworkSchedule5 w0 wL wR wT) c J d f := by
  unfold networkClassicalAccess5 taggedFrontier5
  rw [original_classical_frontier5,density_reindex_symm]
  rfl

theorem network_quantum_reference_access5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (f : OriginalF5 → Bool) :
    networkQuantumReferenceAccess5 w0 wL wR wT c J f =
      conditionedReferenceAccess (originalNetworkSchedule5 w0 wL wR wT) c J f := by
  unfold networkQuantumReferenceAccess5 taggedFrontier5
  rw [original_quantum_frontier5,density_reindex_symm]
  rfl

theorem network_coherent_state5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    networkCoherentState5 w0 wL wR wT c J =
      coherentScheduleState (originalNetworkSchedule5 w0 wL wR wT) c J := by
  unfold networkCoherentState5 taggedFrontier5
  rw [original_coherent_frontier5,density_reindex_symm]
  rfl

/-- Actual original cuts: the current beta/reserved-blank frontier is used. -/
theorem original_classical_cut5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    (taggedFrontier5 w0 wL wR wT t (classicalDFInput5 d f)).reindex (LegalSchedule.chart originalOrder5 t) =
      (originalNetworkSchedule5 w0 wL wR wT).atCut (classicalScheduleInitial (Z:=OriginalZ5) d f) t := by
  unfold taggedFrontier5
  rw [original_classical_frontier5,density_reindex_symm]
  rfl

theorem original_quantum_cut5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    (taggedFrontier5 w0 wL wR wT t (quantumDFInput5 f)).reindex (LegalSchedule.chart originalOrder5 t) =
      (originalNetworkSchedule5 w0 wL wR wT).atCut (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t := by
  unfold taggedFrontier5
  rw [original_quantum_frontier5,density_reindex_symm]
  rfl

theorem original_classical_entropy5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD5 → Bool) (f : OriginalF5 → Bool) :
    renyiTwoBits (((taggedFrontier5 w0 wL wR wT (min t 5) (classicalDFInput5 d f)).reindex
      (LegalSchedule.chart originalOrder5 (min t 5))).marginalRight) =
      (originalNetworkSchedule5 w0 wL wR wT).entropy (classicalScheduleInitial (Z:=OriginalZ5) d f) t := by
  rw [original_classical_cut5]
  rfl

theorem original_quantum_entropy5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF5 → Bool) :
    renyiTwoBits (((taggedFrontier5 w0 wL wR wT (min t 5) (quantumDFInput5 f)).reindex
      (LegalSchedule.chart originalOrder5 (min t 5))).marginalRight) =
      (originalNetworkSchedule5 w0 wL wR wT).entropy (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5) f) t := by
  rw [original_quantum_cut5]
  rfl

/-- Ordinary low-bit numeric layout reverses the abstract tensor factors. -/
theorem environment_low_bit_operator5 {E : Type*} [Fintype E] [DecidableEq E]
    (K : CMatrix (Basis (Fin 5)) PairSpace) :
    (K ⊗ₖ (1 : CMatrix (Basis E) (Basis E))).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) =
      (1 : CMatrix (Basis E) (Basis E)) ⊗ₖ K := by
  ext ⟨e,p⟩ ⟨f,d⟩
  simp [Matrix.submatrix_apply,Matrix.kronecker_apply,mul_comm]

abbrev NetworkClassicalSuccess5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :=
  DescriptiveRecovery (fun l : (OriginalD5→Bool) × (OriginalF5→Bool) =>
    networkClassicalAccess5 w0 wL wR wT c J l.1 l.2) Prod.fst

theorem network_classical_kernel_iff5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    NetworkClassicalSuccess5 w0 wL wR wT c J ↔
      InputKernel.NoBadC ((originalNetworkSchedule5 w0 wL wR wT).compiled c.val) (networkAccess5 c J) := by
  change DescriptiveRecovery _ Prod.fst ↔ _
  simp_rw [network_classical_access5]
  exact (InputKernel.noBadC_iff_classical_success _ _ _).symm

theorem network_coherent_kernel_iff5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) :
    Decoupled (networkCoherentState5 w0 wL wR wT c J) ↔
      InputKernel.NoBadQ ((originalNetworkSchedule5 w0 wL wR wT).compiled c.val) (networkAccess5 c J) := by
  rw [network_coherent_state5]
  exact (InputKernel.noBadQ_iff_coherent_success _ _ _).symm

theorem network_classical_native5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (hs : NetworkClassicalSuccess5 w0 wL wR wT c J) :
    ∃depth≤InputKernel.classicalRecoveryBound (order:=originalOrder5) c J+1,
    ∃code : MultiCode (Selected (networkAccess5 c J)) (OriginalD5→Bool) 1 depth,
      (∀d f,codeReadout code (networkClassicalAccess5 w0 wL wR wT c J d f)=FiniteLaw.point d) ∧
      code.1.val=1 ∧ multiGateCount code.2.1.val≤InputKernel.classicalRecoveryBound (order:=originalOrder5) c J ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  have hC := (network_classical_kernel_iff5 w0 wL wR wT c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hbill⟩ := InputKernel.noBadC_native_recovery
    (originalNetworkSchedule5 w0 wL wR wT) c J hC
  refine ⟨depth,hdepth,code,?_,hbill⟩
  intro d f
  rw [network_classical_access5]
  exact hret d f

theorem network_coherent_native5 (w0 wL wR wT : List (CliffordGate Bool)) (c : EvaporationClock 5)
    (J : Finset OriginalP5) (hs : Decoupled (networkCoherentState5 w0 wL wR wT c J)) :
    ∃depth≤InputKernel.quantumGateBound (order:=originalOrder5) c J,
    ∃code : QuantumCode (Selected (networkAccess5 c J)) OriginalD5 1 depth,
      QuantumExactSuccess (referenceAccess (networkCoherentState5 w0 wL wR wT c J)) code ∧
      (∀f,QuantumExactSuccess (networkQuantumReferenceAccess5 w0 wL wR wT c J f) code) ∧
      code.1.1.val=1 ∧ multiGateCount code.1.2.1.val≤InputKernel.quantumGateBound (order:=originalOrder5) c J ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  have hQ := (network_coherent_kernel_iff5 w0 wL wR wT c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hform,hbill⟩ := InputKernel.noBadQ_native_recovery
    (originalNetworkSchedule5 w0 wL wR wT) c J hQ
  refine ⟨depth,hdepth,code,?_,?_,hbill⟩
  · rw [network_coherent_state5]
    exact hret
  · intro f
    rw [network_quantum_reference_access5]
    exact hform f

#print axioms network_classical_access5
#print axioms network_quantum_reference_access5
#print axioms network_coherent_state5
#print axioms original_classical_cut5
#print axioms original_quantum_cut5
#print axioms original_classical_entropy5
#print axioms original_quantum_entropy5
#print axioms environment_low_bit_operator5
#print axioms network_classical_kernel_iff5
#print axioms network_coherent_kernel_iff5
#print axioms network_classical_native5
#print axioms network_coherent_native5
end SixBirdsBH.Evaporation.GeometricFrontier
