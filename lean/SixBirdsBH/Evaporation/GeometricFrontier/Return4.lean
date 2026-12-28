import SixBirdsBH.Evaporation.GeometricFrontier.Original4
import SixBirdsBH.Recovery.InputKernel.Return

noncomputable section
open scoped BigOperators Matrix Kronecker
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction SixBirdsBH.Decoding

abbrev networkAccess4 (c : EvaporationClock 4) (J : Finset OriginalP4) :=
  accessSet (order:=originalOrder4) c J

def taggedFrontier4 {E : Type*} [Fintype E] [DecidableEq E]
    (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) (σ : Density (PairSpace × Basis E)) :=
  (frontierDensity4 w0 wL wR t σ).reindex (originalNumericChart4 E).symm

def networkClassicalAccess4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (d : OriginalD → Bool) (f : OriginalF → Bool) :=
  selectedDensity (networkAccess4 c J) (taggedFrontier4 w0 wL wR c.val (classicalDFInput4 d f))

def networkQuantumReferenceAccess4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (f : OriginalF → Bool) :=
  ((taggedFrontier4 w0 wL wR c.val (quantumDFInput4 f)).reindex
    (referenceAccessChart (networkAccess4 c J))).marginalRight

def networkCoherentState4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) :=
  (taggedFrontier4 w0 wL wR c.val coherentDFInput4).reindex (coherentChart (networkAccess4 c J))

theorem network_classical_access4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (d : OriginalD → Bool) (f : OriginalF → Bool) :
    networkClassicalAccess4 w0 wL wR c J d f =
      classicalAccessDensity (originalNetworkSchedule4 w0 wL wR) c J d f := by
  unfold networkClassicalAccess4 taggedFrontier4
  rw [original_classical_frontier4,density_reindex_symm]
  rfl

theorem network_quantum_reference_access4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (f : OriginalF → Bool) :
    networkQuantumReferenceAccess4 w0 wL wR c J f =
      conditionedReferenceAccess (originalNetworkSchedule4 w0 wL wR) c J f := by
  unfold networkQuantumReferenceAccess4 taggedFrontier4
  rw [original_quantum_frontier4,density_reindex_symm]
  rfl

theorem network_coherent_state4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) :
    networkCoherentState4 w0 wL wR c J =
      coherentScheduleState (originalNetworkSchedule4 w0 wL wR) c J := by
  unfold networkCoherentState4 taggedFrontier4
  rw [original_coherent_frontier4,density_reindex_symm]
  rfl

/-- Actual original cuts: the current beta/reserved-blank frontier is used. -/
theorem original_classical_cut4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD → Bool) (f : OriginalF → Bool) :
    (taggedFrontier4 w0 wL wR t (classicalDFInput4 d f)).reindex (LegalSchedule.chart originalOrder4 t) =
      (originalNetworkSchedule4 w0 wL wR).atCut (classicalScheduleInitial (Z:=OriginalZ4) d f) t := by
  unfold taggedFrontier4
  rw [original_classical_frontier4,density_reindex_symm]
  rfl

theorem original_quantum_cut4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF → Bool) :
    (taggedFrontier4 w0 wL wR t (quantumDFInput4 f)).reindex (LegalSchedule.chart originalOrder4 t) =
      (originalNetworkSchedule4 w0 wL wR).atCut (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f) t := by
  unfold taggedFrontier4
  rw [original_quantum_frontier4,density_reindex_symm]
  rfl

theorem original_classical_entropy4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (d : OriginalD → Bool) (f : OriginalF → Bool) :
    renyiTwoBits (((taggedFrontier4 w0 wL wR (min t 4) (classicalDFInput4 d f)).reindex
      (LegalSchedule.chart originalOrder4 (min t 4))).marginalRight) =
      (originalNetworkSchedule4 w0 wL wR).entropy (classicalScheduleInitial (Z:=OriginalZ4) d f) t := by
  rw [original_classical_cut4]
  rfl

theorem original_quantum_entropy4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ)
    (f : OriginalF → Bool) :
    renyiTwoBits (((taggedFrontier4 w0 wL wR (min t 4) (quantumDFInput4 f)).reindex
      (LegalSchedule.chart originalOrder4 (min t 4))).marginalRight) =
      (originalNetworkSchedule4 w0 wL wR).entropy (quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f) t := by
  rw [original_quantum_cut4]
  rfl

/-- Ordinary low-bit numeric layout reverses the abstract tensor factors. -/
theorem environment_low_bit_operator4 {E : Type*} [Fintype E] [DecidableEq E]
    (K : CMatrix (Basis (Fin 4)) PairSpace) :
    (K ⊗ₖ (1 : CMatrix (Basis E) (Basis E))).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) =
      (1 : CMatrix (Basis E) (Basis E)) ⊗ₖ K := by
  ext ⟨e,p⟩ ⟨f,d⟩
  simp [Matrix.submatrix_apply,Matrix.kronecker_apply,mul_comm]

abbrev NetworkClassicalSuccess4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) :=
  DescriptiveRecovery (fun l : (OriginalD→Bool) × (OriginalF→Bool) =>
    networkClassicalAccess4 w0 wL wR c J l.1 l.2) Prod.fst

theorem network_classical_kernel_iff4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) :
    NetworkClassicalSuccess4 w0 wL wR c J ↔
      InputKernel.NoBadC ((originalNetworkSchedule4 w0 wL wR).compiled c.val) (networkAccess4 c J) := by
  change DescriptiveRecovery _ Prod.fst ↔ _
  simp_rw [network_classical_access4]
  exact (InputKernel.noBadC_iff_classical_success _ _ _).symm

theorem network_coherent_kernel_iff4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) :
    Decoupled (networkCoherentState4 w0 wL wR c J) ↔
      InputKernel.NoBadQ ((originalNetworkSchedule4 w0 wL wR).compiled c.val) (networkAccess4 c J) := by
  rw [network_coherent_state4]
  exact (InputKernel.noBadQ_iff_coherent_success _ _ _).symm

theorem network_classical_native4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (hs : NetworkClassicalSuccess4 w0 wL wR c J) :
    ∃depth≤InputKernel.classicalRecoveryBound (order:=originalOrder4) c J+1,
    ∃code : MultiCode (Selected (networkAccess4 c J)) (OriginalD→Bool) 1 depth,
      (∀d f,codeReadout code (networkClassicalAccess4 w0 wL wR c J d f)=FiniteLaw.point d) ∧
      code.1.val=1 ∧ multiGateCount code.2.1.val≤InputKernel.classicalRecoveryBound (order:=originalOrder4) c J ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  have hC := (network_classical_kernel_iff4 w0 wL wR c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hbill⟩ := InputKernel.noBadC_native_recovery
    (originalNetworkSchedule4 w0 wL wR) c J hC
  refine ⟨depth,hdepth,code,?_,hbill⟩
  intro d f
  rw [network_classical_access4]
  exact hret d f

theorem network_coherent_native4 (w0 wL wR : List (CliffordGate Bool)) (c : EvaporationClock 4)
    (J : Finset OriginalP4) (hs : Decoupled (networkCoherentState4 w0 wL wR c J)) :
    ∃depth≤InputKernel.quantumGateBound (order:=originalOrder4) c J,
    ∃code : QuantumCode (Selected (networkAccess4 c J)) OriginalD 1 depth,
      QuantumExactSuccess (referenceAccess (networkCoherentState4 w0 wL wR c J)) code ∧
      (∀f,QuantumExactSuccess (networkQuantumReferenceAccess4 w0 wL wR c J f) code) ∧
      code.1.1.val=1 ∧ multiGateCount code.1.2.1.val≤InputKernel.quantumGateBound (order:=originalOrder4) c J ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  have hQ := (network_coherent_kernel_iff4 w0 wL wR c J).mp hs
  obtain ⟨depth,hdepth,code,hret,hform,hbill⟩ := InputKernel.noBadQ_native_recovery
    (originalNetworkSchedule4 w0 wL wR) c J hQ
  refine ⟨depth,hdepth,code,?_,?_,hbill⟩
  · rw [network_coherent_state4]
    exact hret
  · intro f
    rw [network_quantum_reference_access4]
    exact hform f

#print axioms network_classical_access4
#print axioms network_quantum_reference_access4
#print axioms network_coherent_state4
#print axioms original_classical_cut4
#print axioms original_quantum_cut4
#print axioms original_classical_entropy4
#print axioms original_quantum_entropy4
#print axioms environment_low_bit_operator4
#print axioms network_classical_kernel_iff4
#print axioms network_coherent_kernel_iff4
#print axioms network_classical_native4
#print axioms network_coherent_native4
end SixBirdsBH.Evaporation.GeometricFrontier
