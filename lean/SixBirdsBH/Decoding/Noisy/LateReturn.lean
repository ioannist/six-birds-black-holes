import SixBirdsBH.Decoding.Noisy.Schedule
import SixBirdsBH.Decoding.CoherentCircuit

/-! Constructive full-emission inverse recovery for the causal PlacedGate source host. The actual radiation-only circuit returns the diary and full external Ref/EF before output discard, with literal resource accounting. Authored by Named; Root integration review.
Working source SHA256 c6b5c2911a4da6704f2374cc17bcf70a00c2b8f483747c0613bc6d5eb28efb87. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Research.WeakNoisyOriginal
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Prediction SixBirdsBH.Decoding

variable {P E : Type*} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {n : ℕ} {order : P ≃ Fin n}

/-- Before discarding any output, arbitrary external correlations are restored.
Only the physical, fully emitted register is acted on. -/
theorem late_inverse_whole_joint (S : GateSchedule order)
    (ρ : Density (Basis P × E)) :
    ((multiProgram (gateInstructions (placedInverseWord (S.compiled n)))).forget.withReference E).apply
      (S.terminalJoint ρ) = ρ.reindex (Equiv.prodComm _ _) :=
  S.terminal_inverse_whole_joint ρ

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {physicalOrder : ClassicalWires D F Z ≃ Fin n}

def lateQuantumProgram (S : GateSchedule physicalOrder) :=
  gateInstructions (placedInverseWord (S.compiled n))

def lateConditionedInput (S : GateSchedule physicalOrder) (f : F → Bool) :=
  S.terminalJoint (quantumScheduleInitial (D:=D) (Z:=Z) f)

/-- The same physical inverse word works for every unknown formation input. -/
theorem late_quantum_diary_return (S : GateSchedule physicalOrder) (f : F → Bool) :
    (realizedQuantum 0 (lateQuantumProgram S) (diarySet (D:=D) (F:=F) (Z:=Z))
      (lateConditionedInput S f)).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv diarySelection)) =
        bellDensity (Basis D) := by
  classical
  rw [realized_quantum_zero_ancilla]
  have hi := S.terminal_inverse_whole_joint (quantumScheduleInitial (D:=D) (Z:=Z) f)
  change ((multiProgram (lateQuantumProgram S)).forget.withReference (Basis D)).apply
    (lateConditionedInput S f) =
      (quantumScheduleInitial (D:=D) (Z:=Z) f).reindex (Equiv.prodComm _ _) at hi
  rw [hi,output_reference]
  have he : (Equiv.prodComm (Basis (ClassicalWires D F Z)) (Basis D)).trans
      (referenceTraceChart (Basis D) (outputChart (diarySet (D:=D) (F:=F) (Z:=Z)))) =
      referenceAccessChart (diarySet (D:=D) (F:=F) (Z:=Z)) := by
    apply Equiv.ext
    intro p
    rfl
  rw [density_reindex_trans,he]
  exact initial_diary_access_return f

/-- The full formation purification is returned before physical output trace;
Ref and E_F remain external to the decoding circuit. -/
theorem late_quantum_whole_environment (S : GateSchedule physicalOrder) :
    ((multiProgram (lateQuantumProgram S)).forget.withReference (Basis (D ⊕ F))).apply
      (S.terminalJoint (coherentInitial (D:=D) (F:=F) (Z:=Z))) =
      (coherentInitial (D:=D) (F:=F) (Z:=Z)).reindex (Equiv.prodComm _ _) :=
  S.terminal_inverse_whole_joint _

theorem late_quantum_depth (S : GateSchedule physicalOrder) :
    multiDepth (lateQuantumProgram S) = (S.compiled n).length := by
  simp [lateQuantumProgram,multiDepth,gateInstructions,placedInverseWord]

def lateQuantumCode (S : GateSchedule physicalOrder) :
    QuantumCode (ClassicalWires D F Z) D 0 (S.compiled n).length :=
  ⟨⟨⟨0,by omega⟩,⟨lateQuantumProgram S,
    (mem_multiBoundedWords _ _).mpr (le_of_eq (late_quantum_depth S))⟩,
    diarySet,fun _ => ()⟩,diarySelection⟩

theorem late_quantum_code_uniform (S : GateSchedule physicalOrder) (f : F → Bool) :
    QuantumExactSuccess (lateConditionedInput S f) (lateQuantumCode S) :=
  late_quantum_diary_return S f

/-- Actual Ref/radiation input at complete emission. E_F is traced only in
constructing the declared accessible input; the wire chart is not a decoder. -/
def latePurifiedInput (S : GateSchedule physicalOrder) :
    Density (Basis D × Basis (ClassicalWires D F Z)) :=
  (referenceAccess (jointAt S (terminalClock n) ∅)).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (terminalAccessEquiv physicalOrder)))

theorem late_conditioned_input_return (S : GateSchedule physicalOrder) (f : F → Bool) :
    (conditionedAccess S (terminalClock n) ∅ f).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (terminalAccessEquiv physicalOrder))) =
        lateConditionedInput S f := by
  classical
  have hAll (p : ClassicalWires D F Z) :
      p ∈ accessSet (order:=physicalOrder) (terminalClock n) ∅ := by
    simpa [accessSet,radiationSet,terminalClock] using (physicalOrder p).isLt
  letI : IsEmpty (Unselected (accessSet (order:=physicalOrder) (terminalClock n) ∅)) :=
    ⟨fun p => p.property (hAll p.val)⟩
  unfold lateConditionedInput GateSchedule.terminalJoint
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [conditionedAccess,Density.reindex,Density.marginalRight,partialTraceRight,
    Matrix.submatrix_apply,referenceAccessChart,wireBasisEquiv,terminalAccessEquiv,terminalClock,hAll,
    Fintype.sum_unique]
  calc
    _ = ∑ _ : Basis (Unselected (accessSet (order:=physicalOrder) (terminalClock n) ∅)),
      (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) n).matrix (a,r) (b,s) := by
        apply Finset.sum_congr rfl
        intro x _
        apply congrArg₂ (fun p q =>
          (S.state (quantumScheduleInitial (D:=D) (Z:=Z) f) n).matrix (p,r) (q,s))
        · funext w; exact dif_pos (hAll w)
        · funext w; exact dif_pos (hAll w)
    _ = _ := by simp [Fintype.card_fun]

theorem late_purified_input_average (S : GateSchedule physicalOrder) :
    (latePurifiedInput S).matrix = (Fintype.card (F → Bool) : ℂ)⁻¹ •
      ∑ f,(lateConditionedInput S f).matrix := by
  unfold latePurifiedInput
  ext a b
  change (referenceAccess (jointAt S (terminalClock n) ∅)).matrix _ _ = _
  rw [access_formation_average]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h := congrArg (fun ρ => ρ.matrix a b) (late_conditioned_input_return S f)
  exact congrArg ((Fintype.card (F → Bool) : ℂ)⁻¹ * ·) h

/-- Exact recovery on the actual purified-source radiation marginal is derived
from its formation average, rather than supplied as a success assumption. -/
theorem late_quantum_code_purified (S : GateSchedule physicalOrder) :
    QuantumExactSuccess (latePurifiedInput S) (lateQuantumCode S) := by
  exact quantum_code_uniform_return (lateQuantumCode S) (latePurifiedInput S)
    (lateConditionedInput S) (late_purified_input_average S) (late_quantum_code_uniform S)

/-- Every inverse primitive is charged as one singleton gate layer. The T bill
is retained literally; a non-Clifford schedule is not assigned a zero T bill. -/
theorem late_quantum_resources (S : GateSchedule physicalOrder) :
    (lateQuantumCode S).1.1.val = 0 ∧
    multiDepth (lateQuantumProgram S) = (S.compiled n).length ∧
    multiGateDepth (lateQuantumProgram S) = (S.compiled n).length ∧
    multiGateCount (lateQuantumProgram S) = (S.compiled n).length ∧
    multiMeasurementRounds (lateQuantumProgram S) = 0 ∧
    multiTCount (lateQuantumProgram S) =
      ((placedInverseWord (S.compiled n)).map PlacedGate.tCost).sum := by
  refine ⟨rfl,late_quantum_depth S,?_,?_,?_,?_⟩
  · rw [lateQuantumProgram,gateInstructions_gateDepth]
    simp [placedInverseWord]
  · rw [lateQuantumProgram,gateInstructions_gateCount]
    simp [placedInverseWord]
  · exact gateInstructions_measurementRounds _
  · exact gateInstructions_TCount _

/-- The identical native code lies in the original gate-only coherent language:
there is no measurement, classical handler, or free quantum output map. -/
def lateCoherentCode (S : GateSchedule physicalOrder) :
    CoherentCircuit.Code (ClassicalWires D F Z) D 0 (S.compiled n).length :=
  ⟨lateQuantumCode S,⟨(placedInverseWord (S.compiled n)).map singletonLayer,by
    change gateInstructions (placedInverseWord (S.compiled n)) =
      layerInstructions ((placedInverseWord (S.compiled n)).map singletonLayer)
    simp only [gateInstructions,layerInstructions,List.map_map,Function.comp_def]⟩⟩

theorem late_coherent_code_return (S : GateSchedule physicalOrder) :
    (∀ f : F → Bool,CoherentCircuit.ExactSuccess (lateCoherentCode S) (lateConditionedInput S f)) ∧
      CoherentCircuit.ExactSuccess (lateCoherentCode S) (latePurifiedInput S) :=
  ⟨late_quantum_code_uniform S,late_quantum_code_purified S⟩

end SixBirdsBH.Research.WeakNoisyOriginal
