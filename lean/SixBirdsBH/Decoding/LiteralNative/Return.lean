import SixBirdsBH.Decoding.LiteralNative.Ordered
import SixBirdsBH.Decoding.LiteralNative.Axes
import SixBirdsBH.Decoding.PartialCutCoherentCompiler
import SixBirdsBH.Decoding.PartialCutClassicalCompiler

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeLeftReturn
open SixBirdsBH.Decoding.BellReturn SixBirdsBH.Decoding.PartialCutCoherentCompiler
open SixBirdsBH.Decoding.PartialCutClassicalCompiler SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.ClassicalNativeWord
variable {W : Type} [Fintype W] [DecidableEq W]

def swapOnOne (p q : Pauli W) (qs : List W) : List (CliffordGate (W ⊕ Fin 1)) :=
  liftPairWord (0 : Fin 1) (orderedSwap p q qs)

def kickbackOnOne (q : Pauli W) (qs : List W) : List (CliffordGate (W ⊕ Fin 1)) :=
  liftPairWord (0 : Fin 1) (orderedKickback q qs)

theorem swapOnOne_X (p q : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (hp:p.matrixᴴ=p.matrix) (hpq:p.matrix*q.matrix=-(q.matrix*p.matrix)) :
    cliffordCircuitMatrix (swapOnOne p q qs)*globalRadiation (D:=Fin 1) p.matrix=
      globalAxis false (0 : Fin 1)*cliffordCircuitMatrix (swapOnOne p q qs) := by
  have h := pairUnitary_P (fun _ : Fin 1=>p) (fun _=>q) 0 hp hpq
  simpa only [swapOnOne,liftPairWord_matrix,orderedSwap_same_operator p q qs hn hall,
    pairUnitary] using h

theorem swapOnOne_Z (p q : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (hq:q.matrixᴴ=q.matrix) (hpq:p.matrix*q.matrix=-(q.matrix*p.matrix)) :
    cliffordCircuitMatrix (swapOnOne p q qs)*globalRadiation (D:=Fin 1) q.matrix=
      globalAxis true (0 : Fin 1)*cliffordCircuitMatrix (swapOnOne p q qs) := by
  have h := pairUnitary_Q (fun _ : Fin 1=>p) (fun _=>q) 0 hq hpq
  simpa only [swapOnOne,liftPairWord_matrix,orderedSwap_same_operator p q qs hn hall,
    pairUnitary] using h

theorem kickbackOnOne_Z (q : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) (hq:q.matrixᴴ=q.matrix) :
    cliffordCircuitMatrix (kickbackOnOne q qs)*
      (globalRadiation (D:=Fin 1) q.matrix*globalAxis true (0 : Fin 1))=
      globalAxis true (0 : Fin 1)*cliffordCircuitMatrix (kickbackOnOne q qs) := by
  have h := classicalPair_intertwines (fun _ : Fin 1=>q) 0 hq
  simpa only [kickbackOnOne,liftPairWord_matrix,orderedKickback_same_operator q qs hn hall,
    classicalPairUnitary] using h

variable {F Z : Type} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires (Fin 1) F Z≃Fin n}

def suppliedQuantumWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (qs : List (Selected (accessSet (order:=order) c J))) :=
  swapOnOne (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) false 0 sX)
    (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true 0 sZ) qs

def suppliedClassicalWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (qs : List (Selected (accessSet (order:=order) c J))) :=
  kickbackOnOne (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true 0 sZ) qs

theorem supplied_quantum_generator (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (b : Bool) :
    ((registerPauli b (0 : Fin 1)).matrix ⊗ₖ (registerPauli b (0 : Fin 1)).matrix)*
      (quantumCodeRun (nativeOutputCode (suppliedQuantumWord S c J sX sZ qs))
        (referenceAccess (coherentScheduleState S c J))).matrix=
      (quantumCodeRun (nativeOutputCode (suppliedQuantumWord S c J sX sZ qs))
        (referenceAccess (coherentScheduleState S c J))).matrix := by
  let A := accessSet (order:=order) c J
  let P := suppliedAccess (S.compiled c.val) A false 0 sX
  let Q := suppliedAccess (S.compiled c.val) A true 0 sZ
  have hP := suppliedAccess_hermitian (S.compiled c.val) A false 0 sX hsX hpX
  have hQ := suppliedAccess_hermitian (S.compiled c.val) A true 0 sZ hsZ hpZ
  have hPQ := suppliedAccess_anticommute (S.compiled c.val) A 0 sX sZ hsX hsZ hpX
  cases b with
  | false =>
    apply native_quantum_code_left_fixed (suppliedQuantumWord S c J sX sZ qs)
      (referenceAccess (coherentScheduleState S c J)) (registerPauli false (0 : Fin 1)).matrix P.matrix
      (registerPauli false (0 : Fin 1)).matrix
    · exact supplied_reference_access_left_fixed S c J false 0 sX hsX hpX
    · rw [←globalAxis_register]
      exact swapOnOne_X P Q qs hn hall hP hPQ
  | true =>
    apply native_quantum_code_left_fixed (suppliedQuantumWord S c J sX sZ qs)
      (referenceAccess (coherentScheduleState S c J)) (registerPauli true (0 : Fin 1)).matrix Q.matrix
      (registerPauli true (0 : Fin 1)).matrix
    · exact supplied_reference_access_left_fixed S c J true 0 sZ hsZ hpZ
    · rw [←globalAxis_register]
      exact swapOnOne_Z P Q qs hn hall hQ hPQ

theorem supplied_quantum_exact (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    QuantumExactSuccess (referenceAccess (coherentScheduleState S c J))
      (nativeOutputCode (suppliedQuantumWord S c J sX sZ qs)) := by
  apply bell_of_generator_left_fixed
  · intro d
    fin_cases d
    simpa only [registerPauli_bell_axis] using supplied_quantum_generator S c J sX sZ hsX hsZ hpX hpZ qs hn hall false
  · intro d
    fin_cases d
    simpa only [registerPauli_bell_axis] using supplied_quantum_generator S c J sX sZ hsX hsZ hpX hpZ qs hn hall true

theorem supplied_quantum_uniform_formation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    ∀f : F→Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f)
      (nativeOutputCode (suppliedQuantumWord S c J sX sZ qs)) := by
  classical
  let code := nativeOutputCode (suppliedQuantumWord S c J sX sZ qs)
  letI : Fintype (MultiHistory code.1.2.1.val) := SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  have hM := coherent_recovery_uniform_formation S c J (quantumCodeFamily code)
    ((quantumCodeFamily_run code _).trans (supplied_quantum_exact S c J sX sZ hsX hsZ hpX hpZ qs hn hall))
  intro f
  exact (quantumCodeFamily_run code _).symm.trans (hM f)

theorem supplied_classical_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ)
    (diary : Fin 1→Bool) (formation : F→Bool) :
    codeReadout (nativeClassicalCode (suppliedClassicalWord S c J sZ qs))
      (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary := by
  let A := accessSet (order:=order) c J
  let Q := suppliedAccess (S.compiled c.val) A true 0 sZ
  apply native_classical_from_prepared_eigen (suppliedClassicalWord S c J sZ qs)
    (classicalAccessDensity S c J diary formation) diary
    (fun d=>globalRadiation (D:=Fin 1) Q.matrix*globalAxis true d)
  · intro d
    fin_cases d
    exact prepared_kickback_eigen _ _ 0 _ (supplied_classical_source_eigen S c J 0 sZ hsZ hpZ diary formation)
  · intro d
    fin_cases d
    have h := kickbackOnOne_Z Q qs hn hall (suppliedAccess_hermitian (S.compiled c.val) A true 0 sZ hsZ hpZ)
    simpa only [globalAxis_register,registerPauli_single_matrix,axisGate,↓reduceIte] using h

#print axioms swapOnOne_X
#print axioms swapOnOne_Z
#print axioms kickbackOnOne_Z
#print axioms supplied_quantum_generator
#print axioms supplied_quantum_exact
#print axioms supplied_quantum_uniform_formation
#print axioms supplied_classical_return
end SixBirdsBH.Decoding.LiteralNative
