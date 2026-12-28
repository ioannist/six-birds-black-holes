import SixBirdsBH.Decoding.ControlledPauli.Tensor

/-! Actual finite native controlled SIGNED Pauli, with all-control-input semantics.
The phase is a physical control gate, not an erased global phase. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ControlledPauli
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem single_control_matrix (g : SingleClifford) :
    relocate (controlChart (W:=W)) (CliffordGate.single g controlWire).matrix=
      g.matrix hadamardCoefficient ⊗ₖ (1 : CMatrix (Basis W) (Basis W)) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  have he : ((fun w : {w : ControlWires W // w≠controlWire}=>
      (controlChart.symm (a,u)) w.val)=(fun w=>(controlChart.symm (b,v)) w.val)) ↔ u=v := by
    constructor
    · intro h; funext w; exact congrFun h ⟨.inl w,by simp [controlWire]⟩
    · intro h; subst v; funext w
      rcases w with ⟨w|w,hw⟩
      · rfl
      · cases w; exact (hw rfl).elim
  change (CliffordGate.single g controlWire).matrix (controlChart.symm (a,u))
    (controlChart.symm (b,v)) = _
  rw [singleGate_matrix_apply]
  simp only [he]
  rfl

theorem phaseControlWord_matrix (r : Fin 4) :
    relocate (controlChart (W:=W)) (cliffordCircuitMatrix (phaseControlWord r))=
      controlledMatrix (phase r • (1 : CMatrix (Basis W) (Basis W))) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
  all_goals norm_num only [phaseControlWord,Fin.reduceEq,↓reduceIte,
    cliffordCircuitMatrix,Matrix.one_mul,relocate_one,single_control_matrix]
  all_goals ext ⟨a,u⟩ ⟨b,v⟩
  all_goals fin_cases a <;> fin_cases b
  all_goals simp [phaseControlWord,cliffordCircuitMatrix,relocate_one,single_control_matrix,
    controlledMatrix,SingleClifford.matrix,zMatrix,phase,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq]

def partialPauli (p : Pauli W) (s : Finset W) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w=>if w∈s then qubitPauli (p.x w) (p.z w) else 1)

theorem partialPauli_empty (p : Pauli W) : partialPauli p ∅=1 := by
  simpa [partialPauli] using (FiniteTensor.matrix_one (ι:=fun _ : W=>Qubit))

theorem rowsWord_matrix (p : Pauli W) (qs : List W) (hn : qs.Nodup) :
    relocate controlChart (cliffordCircuitMatrix (qs.flatMap (localControlWord p)))=
      controlledMatrix (partialPauli p qs.toFinset) := by
  induction qs with
  | nil => simp [cliffordCircuitMatrix,relocate_one,partialPauli_empty,controlledMatrix_one]
  | cons q qs ih =>
    rcases List.nodup_cons.mp hn with ⟨hq,hn⟩
    simp only [List.flatMap_cons,cliffordCircuit_append,relocate_mul,ih hn,
      localControlWord_matrix,←controlledMatrix_mul]
    apply congrArg controlledMatrix
    unfold partialPauli tensorSingle
    rw [←FiniteTensor.matrix_mul]
    congr 1
    funext w
    by_cases hw : w=q
    · subst w
      have hqq : q∉qs.toFinset := by simpa using hq
      simp [hqq]
    · simp [hw]

theorem controlledWord_matrix (p : Pauli W) :
    relocate controlChart (cliffordCircuitMatrix (controlledWord p))=
      controlledMatrix p.matrix := by
  unfold controlledWord controlledWordOn
  rw [cliffordCircuit_append,relocate_mul,rowsWord_matrix p _ (Finset.nodup_toList _),
    phaseControlWord_matrix,←controlledMatrix_mul]
  apply congrArg controlledMatrix
  simp [partialPauli,Pauli.matrix,Matrix.mul_smul]

theorem native_controlledWord_matrix (p : Pauli W) :
    relocate controlChart (placedWordMatrix (placedControlledWord p))=
      controlledMatrix p.matrix := by
  rw [placedControlledWord_matrix,controlledWord_matrix]

/-- One fresh control wire; neither an inferred free ancilla nor a phase quotient.
The actual gate-only instruction list has zero measurement rounds and T count. -/
theorem native_controlledWord_bill (p : Pauli W) :
    multiGateCount (controlledProgram p)≤4*Fintype.card W+1 ∧
    multiMeasurementRounds (controlledProgram p)=0 ∧
    multiTCount (controlledProgram p)=0 := by
  rcases controlledProgram_resources p with ⟨hc,_,hm,ht⟩
  exact ⟨hc.trans_le (controlledWord_bound p),hm,ht⟩

#print axioms phaseControlWord_matrix
#print axioms rowsWord_matrix
#print axioms controlledWord_matrix
#print axioms native_controlledWord_matrix
#print axioms native_controlledWord_bill
end SixBirdsBH.Decoding.ControlledPauli
