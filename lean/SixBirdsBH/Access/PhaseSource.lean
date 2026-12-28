import SixBirdsBH.Access.PhaseDiary

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem first_schedule_compiled_positive {n : ℕ} (order : W ≃ Fin n) (word : List (CliffordGate W))
    (hn : 0<n) (t : ℕ) (ht : 1≤t) : (firstSchedule order word).compiled t=word := by
  induction t,ht using Nat.le_induction with
  | base =>
    simp only [LegalSchedule.compiled,dif_pos hn,List.nil_append]
    exact first_schedule_step_zero order word hn
  | succ t ht ih =>
    rw [LegalSchedule.compiled]
    split_ifs with htn
    · have ht0 : t≠0 := by omega
      have hs := first_schedule_step_later order word ⟨t,htn⟩ ht0
      rw [ih,hs,List.append_nil]
    · exact ih

theorem wire_tensor_word_left (ρ : Density (Basis W)) (σ : Density (Basis V)) (word : List (CliffordGate W)) :
    (wireTensor ρ σ).encode (cliffordCircuitMatrix (word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V))))
      (cliffordCircuit_isClifford _).1=
        wireTensor (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1) σ := by
  apply density_reindex_injective (sumBasisEquiv W V)
  rw [density_reindex_encode]
  apply density_ext
  change relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _) *
    relocate (sumBasisEquiv W V) (relocate (sumBasisEquiv W V).symm (ρ.matrix ⊗ₖ σ.matrix)) *
      (relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _))ᴴ =
        relocate (sumBasisEquiv W V) (relocate (sumBasisEquiv W V).symm
          ((ρ.encode (cliffordCircuitMatrix word) _).matrix ⊗ₖ σ.matrix))
  rw [cliffordWord_map_inl]
  simp only [tensorOnSum,relocate_inverse]
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

abbrev PhaseWires := ClassicalWires Unit (Fin 0) Bool
def phaseA : PhaseWires := .inl ()
def phaseB : PhaseWires := .inr (.inr false)
def phaseC : PhaseWires := .inr (.inr true)

def phaseOrder : PhaseWires ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 2) (Sum.elim Fin.elim0 (fun b => if b then 1 else 0))
  invFun i := ![phaseB,phaseC,phaseA] i
  left_inv p := by
    rcases p with u | p
    · cases u; rfl
    · rcases p with p | b
      · exact Fin.elim0 p
      · cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def phaseToPair : PhaseWires ≃ (Bool ⊕ Unit) where
  toFun := Sum.elim (fun _ => .inl false) (Sum.elim Fin.elim0 (fun b => if b then .inr () else .inl true))
  invFun := Sum.elim (fun b => if b then phaseB else phaseA) (fun _ => phaseC)
  left_inv p := by
    rcases p with u | p
    · cases u; rfl
    · rcases p with p | b
      · exact Fin.elim0 p
      · cases b <;> rfl
  right_inv p := by rcases p with b | u; cases b <;> rfl; cases u; rfl

def phasePairWord : List (CliffordGate (Bool ⊕ Unit)) :=
  bellWord.map (CliffordGate.map (Function.Embedding.inl : Bool ↪ Bool ⊕ Unit))
def phaseOriginalWord : List (CliffordGate PhaseWires) :=
  phasePairWord.map (CliffordGate.map phaseToPair.symm.toEmbedding)
def phaseSchedule : LegalSchedule phaseOrder := firstSchedule phaseOrder phaseOriginalWord

def phaseInitial (d : Bool) := classicalScheduleInitial (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)

def phasePairInitial (d : Bool) : Density (Basis (Bool ⊕ Unit)) :=
  wireTensor (basisState (twoBasisEquiv.symm (diaryBit d,0))) (basisState (zeroWord Unit))

theorem phase_initial_return (d : Bool) :
    (classicalConditioned (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)).reindex
      (wireBasisEquiv phaseToPair)=phasePairInitial d := by
  unfold classicalConditioned phasePairInitial
  rw [basisState_reindex,wireTensor_basis]
  congr 1
  funext w
  rcases w with b | u
  · cases b <;> cases d <;> rfl
  · cases u; rfl

def phasePhysical (d : Bool) (t : ℕ) : Density (Basis (Bool ⊕ Unit)) :=
  ((phaseSchedule.state (phaseInitial d) t).marginalRight).reindex (wireBasisEquiv phaseToPair)

theorem phase_physical_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    phasePhysical d t=wireTensor
      ((basisState (twoBasisEquiv.symm (diaryBit d,0))).encode (cliffordCircuitMatrix bellWord)
        (cliffordCircuit_isClifford bellWord).1) (basisState (zeroWord Unit)) := by
  have hm : relocate (wireBasisEquiv phaseToPair) (phaseSchedule.cumulative t)=cliffordCircuitMatrix phasePairWord := by
    rw [← LegalSchedule.compiled_matrix]
    change relocate _ (cliffordCircuitMatrix ((firstSchedule phaseOrder phaseOriginalWord).compiled t))=_
    rw [first_schedule_compiled_positive phaseOrder phaseOriginalWord (by decide) t ht]
    unfold phaseOriginalWord
    rw [cliffordWord_map_equiv]
    exact relocate_inverse _ _
  unfold phasePhysical phaseInitial
  rw [LegalSchedule.state_physical_marginal,classicalScheduleInitial,density_tensor_marginal,density_reindex_encode,
    phase_initial_return]
  apply density_ext
  change relocate (wireBasisEquiv phaseToPair) (phaseSchedule.cumulative t) * (phasePairInitial d).matrix *
    (relocate (wireBasisEquiv phaseToPair) (phaseSchedule.cumulative t))ᴴ = _
  rw [hm]
  exact congrArg Density.matrix (wire_tensor_word_left
    (basisState (twoBasisEquiv.symm (diaryBit d,0))) (basisState (zeroWord Unit)) bellWord)

def phasePairChart : Basis (Bool ⊕ Unit) ≃ ThreeQubits :=
  ((sumBasisEquiv Bool Unit).trans (Equiv.prodCongr twoBasisEquiv unitBasisEquiv)).trans
    (Equiv.prodAssoc Qubit Qubit Qubit)
def phasePhysicalChart : Basis PhaseWires ≃ ThreeQubits :=
  (wireBasisEquiv phaseToPair).trans phasePairChart

def phaseAtThree (d : Bool) (t : ℕ) : Density ThreeQubits :=
  ((phaseSchedule.state (phaseInitial d) t).marginalRight).reindex phasePhysicalChart

theorem phase_original_source_return (d : Bool) (t : ℕ) (ht : 1≤t) : phaseAtThree d t=phaseTriple d := by
  unfold phaseAtThree phasePhysicalChart
  rw [← density_reindex_trans]
  change (phasePhysical d t).reindex phasePairChart=_
  rw [phase_physical_return d t ht]
  have hp : (((basisState (twoBasisEquiv.symm (diaryBit d,0))).encode
      (cliffordCircuitMatrix bellWord) (cliffordCircuit_isClifford bellWord).1).reindex twoBasisEquiv)=phaseBell d := by
    rw [density_reindex_encode,basisState_reindex]
    rfl
  apply density_ext
  ext ⟨a,b,c⟩ ⟨e,f,g⟩
  have he := congrArg (fun ρ : Density (Qubit × Qubit) => ρ.matrix (a,b) (e,f)) hp
  change (((basisState (twoBasisEquiv.symm (diaryBit d,0))).encode (cliffordCircuitMatrix bellWord) (cliffordCircuit_isClifford bellWord).1).matrix
    (twoBasisEquiv.symm (a,b)) (twoBasisEquiv.symm (e,f)))=(phaseBell d).matrix (a,b) (e,f) at he
  simpa [phasePairChart,phaseTriple,wireTensor,Density.reindex,Density.tensor,
    unitBasisEquiv,zeroWord,basisState,Density.pure,Matrix.vecMulVec,funext_iff] using
      congrArg (fun z : ℂ => z*(basisState (0 : Qubit)).matrix c g) he

end SixBirdsBH.Access
