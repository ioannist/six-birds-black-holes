import SixBirdsBH.Decoding.QuantumInverse
import SixBirdsBH.Recovery.CoherentInitial

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Prediction
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin n}

/-- At complete emission the empty hole is removed through an actual
bijection; the entire untouched external system E remains in the density. -/
def terminalJointChart (order : P ≃ Fin n) :
    (Basis (Radiation order n) × (Basis (Hole order n) × Basis E)) ≃ (Basis E × Basis P) :=
  (Equiv.prodCongr (wireBasisEquiv (terminalRadiation order)) (terminalComplementBasis order)).trans
    (Equiv.prodComm _ _)

def terminalJoint (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    Density (Basis E × Basis P) := (S.atCut ρ n).reindex (terminalJointChart order)

theorem terminal_joint_return (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    terminalJoint S ρ=(S.state ρ n).reindex (Equiv.prodComm _ _) := by
  unfold terminalJoint LegalSchedule.atCut terminalJointChart
  rw [density_reindex_trans]
  have he := schedule_terminal_diagram (E:=E) order
  rw [← Equiv.trans_assoc,he]
  rfl

theorem schedule_reference_return (S : LegalSchedule order) (t : ℕ) (ρ : Density (Basis P × Basis E)) :
    (S.state ρ t).reindex (Equiv.prodComm _ _)=
      ((isometryFamily (S.cumulative t) (S.cumulative_isClifford t).1).withReference (Basis E)).apply
        (ρ.reindex (Equiv.prodComm _ _)) := by
  unfold LegalSchedule.state
  rw [density_reindex_encode,isometryFamily_reference]
  apply density_ext
  change _*_ * _= _
  have he : relocate (Equiv.prodComm (Basis P) (Basis E))
      (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _))=
      (1 : CMatrix (Basis E) _) ⊗ₖ S.cumulative t := by
    ext ⟨e,p⟩ ⟨f,q⟩
    simp [relocate,Matrix.kronecker_apply,mul_comm]
  rw [he]
  rfl

theorem terminal_compiled_inverse_joint (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    ((multiProgram (gateInstructions (placedInverseWord ((S.compiled n).map ofCliffordGate)))).forget.withReference
      (Basis E)).apply (terminalJoint S ρ)=ρ.reindex (Equiv.prodComm _ _) := by
  rw [terminal_joint_return,schedule_reference_return]
  simpa only [ofCliffordWord_matrix,S.compiled_matrix] using
    gate_inverse_full_reference ((S.compiled n).map ofCliffordGate) (ρ.reindex (Equiv.prodComm _ _))

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

def terminalQuantumProgram (S : LegalSchedule physicalOrder) := gateInstructions (terminalInverseWord S)

def terminalConditionedQuantum (S : LegalSchedule physicalOrder) (f : F → Bool) :=
  terminalJoint S (quantumScheduleInitial (D:=D) (Z:=Z) f)

/-- Selecting only the original diary quantum wires returns the Bell target,
with the same compiled program for every unknown formation input. -/
theorem terminal_quantum_diary_return (S : LegalSchedule physicalOrder) (f : F → Bool) :
    (realizedQuantum 0 (terminalQuantumProgram S) (diarySet (D:=D) (F:=F) (Z:=Z))
      (terminalConditionedQuantum S f)).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv diarySelection))=bellDensity (Basis D) := by
  classical
  rw [realized_quantum_zero_ancilla]
  have hi := terminal_compiled_inverse_joint S (quantumScheduleInitial (D:=D) (Z:=Z) f)
  change ((multiProgram (terminalQuantumProgram S)).forget.withReference (Basis D)).apply
    (terminalConditionedQuantum S f)=(quantumScheduleInitial (D:=D) (Z:=Z) f).reindex (Equiv.prodComm _ _) at hi
  rw [hi,output_reference]
  have he : (Equiv.prodComm (Basis (ClassicalWires D F Z)) (Basis D)).trans
      (referenceTraceChart (Basis D) (outputChart (diarySet (D:=D) (F:=F) (Z:=Z))))=
      referenceAccessChart (diarySet (D:=D) (F:=F) (Z:=Z)) := by
    apply Equiv.ext
    intro p
    rfl
  rw [density_reindex_trans,he]
  exact initial_diary_access_return f

/-- Before any physical output is traced, the entire original formation
purification with Ref/E_F is restored. E_F is never an input wire of the code. -/
theorem terminal_quantum_whole_environment (S : LegalSchedule physicalOrder) :
    ((multiProgram (terminalQuantumProgram S)).forget.withReference (Basis (D ⊕ F))).apply
      (terminalJoint S (coherentInitial (D:=D) (F:=F) (Z:=Z)))=
        (coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex (Equiv.prodComm _ _) :=
  terminal_compiled_inverse_joint S _

end SixBirdsBH.Decoding
