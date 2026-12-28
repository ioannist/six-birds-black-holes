import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsBH.Examples.CoherentBudgetControls

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Examples
abbrev OnePhysical := ClassicalWires Unit (Fin 0) (Fin 0)

theorem onePhysical_wire (w : OnePhysical) : w=Sum.inl () := by
  rcases w with u | f | z
  · cases u; rfl
  · exact Fin.elim0 f
  · exact Fin.elim0 z

def onePhysicalQubit : Basis OnePhysical ≃ Qubit where
  toFun a := a (Sum.inl ())
  invFun a := fun _ => a
  left_inv a := by funext w; rw [onePhysical_wire w]
  right_inv _ := rfl

theorem one_physical_hadamard :
    relocate onePhysicalQubit (oneDiarySchedule.cumulative 1)=SingleClifford.h.matrix hadamardCoefficient := by
  rw [← oneDiarySchedule.compiled_matrix 1]
  have hc : oneDiarySchedule.compiled 1=[.single .h (Sum.inl ())] := rfl
  rw [hc]
  ext a b
  have he : (fun w : {w : OnePhysical // w≠Sum.inl ()} => onePhysicalQubit.symm a w.val)=
      (fun w => onePhysicalQubit.symm b w.val) := by
    funext w
    exact (w.property (onePhysical_wire w.val)).elim
  simp only [cliffordCircuitMatrix,Matrix.one_mul]
  change (CliffordGate.single .h (Sum.inl ())).matrix (onePhysicalQubit.symm a) (onePhysicalQubit.symm b)=_
  rw [singleGate_matrix_apply,if_pos he,mul_one]
  rfl

abbrev OneAccessSet := accessSet (order:=oneDiaryOrder) (terminalClock 1) ∅

theorem one_terminal_all (w : OnePhysical) : w∈OneAccessSet := by
  have hp := (oneDiaryOrder w).isLt
  simpa [OneAccessSet,accessSet,radiationSet,terminalClock] using hp

theorem one_terminal_access_card : OneAccessSet.card=1 := by
  have hs : OneAccessSet=Finset.univ := Finset.eq_univ_of_forall one_terminal_all
  rw [hs,Finset.card_univ]
  simp [ClassicalWires]

def oneAccessQubit : Basis (Selected OneAccessSet) ≃ Qubit where
  toFun a := a ⟨Sum.inl (),one_terminal_all _⟩
  invFun a := fun _ => a
  left_inv a := by
    funext w
    have hw : w=⟨Sum.inl (),one_terminal_all _⟩ := Subtype.ext (onePhysical_wire w.val)
    rw [hw]
  right_inv _ := rfl

def oneSourceChart : (Basis OnePhysical × Basis Unit) ≃ (Qubit × Qubit) :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr unitBasisEquiv onePhysicalQubit)

theorem one_initial_bell :
    (quantumScheduleInitial (D:=Unit) (F:=Fin 0) (Z:=Fin 0) (fun _ => false)).reindex oneSourceChart=
      bellDensity Qubit := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  change (quantumScheduleInitial (D:=Unit) (F:=Fin 0) (Z:=Fin 0) (fun _ => false)).matrix
      (onePhysicalQubit.symm a,unitBasisEquiv.symm r) (onePhysicalQubit.symm b,unitBasisEquiv.symm s)= _
  rw [quantum_initial_kernel]
  have hrest (a : Qubit) : restPart (onePhysicalQubit.symm a)=
      flagWord (formationFlags (Z:=Fin 0) (fun _ : Fin 0 => false)) := Subsingleton.elim _ _
  have hd (a : Qubit) : diaryPart (onePhysicalQubit.symm a)=unitBasisEquiv.symm a := rfl
  simp [hrest,hd,bell_density_entry,basisState,Density.pure,Matrix.vecMulVec,
    unitBasisEquiv.symm.injective.eq_iff,eq_comm]

theorem one_source_unitary :
    relocate oneSourceChart (oneDiarySchedule.cumulative 1 ⊗ₖ (1 : CMatrix (Basis Unit) _))=
      (1 : CMatrix Qubit Qubit) ⊗ₖ SingleClifford.h.matrix hadamardCoefficient := by
  have hh := one_physical_hadamard
  ext ⟨r,a⟩ ⟨s,b⟩
  have he := congrArg (fun M : CMatrix Qubit Qubit => M a b) hh
  simp only [relocate,Matrix.submatrix_apply] at he
  change (oneDiarySchedule.cumulative 1) (onePhysicalQubit.symm a) (onePhysicalQubit.symm b)*
    (1 : CMatrix (Basis Unit) _) (unitBasisEquiv.symm r) (unitBasisEquiv.symm s)=_
  simp only [Matrix.kronecker_apply,Matrix.one_apply,unitBasisEquiv.symm.injective.eq_iff,he]
  ring

def oneOriginalState : Density (Qubit × Qubit) :=
  (oneDiarySchedule.state (quantumScheduleInitial (D:=Unit) (F:=Fin 0) (Z:=Fin 0)
    (fun _ => false)) 1).reindex oneSourceChart

theorem one_original_state_return : oneOriginalState=
    ((isometryFamily (SingleClifford.h.matrix hadamardCoefficient)
      (SingleClifford.h.isometry _ hadamardCoefficient_norm)).withReference Qubit).apply (bellDensity Qubit) := by
  unfold oneOriginalState LegalSchedule.state
  rw [density_reindex_encode,one_initial_bell,isometryFamily_reference]
  apply density_ext
  simp only [Density.encode]
  rw [one_source_unitary]

/-- Canonical one-wire coordinates of the actual Ref/radiation source. -/
def oneTerminalSource : Density (Qubit × Qubit) :=
  (referenceAccess (coherentScheduleState oneDiarySchedule (terminalClock 1) ∅)).reindex
    (Equiv.prodCongr unitBasisEquiv oneAccessQubit)

theorem one_terminal_source_return : oneTerminalSource=oneOriginalState := by
  have hempty : IsEmpty (Unselected OneAccessSet) := ⟨fun p => p.property (one_terminal_all p.val)⟩
  letI := hempty
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  change (referenceAccess (coherentScheduleState oneDiarySchedule (terminalClock 1) ∅)).matrix
      (unitBasisEquiv.symm r,oneAccessQubit.symm a) (unitBasisEquiv.symm s,oneAccessQubit.symm b)= _
  rw [coherent_referenceAccess_average]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.pow_zero,Nat.cast_one,inv_one,one_smul,Fintype.sum_unique]
  change (conditionedReferenceAccess oneDiarySchedule (terminalClock 1) ∅ (fun _ => false)).matrix
    (unitBasisEquiv.symm r,oneAccessQubit.symm a) (unitBasisEquiv.symm s,oneAccessQubit.symm b)= _
  simp [conditionedReferenceAccess,Density.marginalRight,Density.reindex,partialTraceRight,
    referenceAccessChart,oneAccessQubit,oneOriginalState,oneSourceChart,onePhysicalQubit,
    one_terminal_all,terminalClock,Fintype.sum_unique]
  simp only [show ∀ w,w∈accessSet (order:=oneDiaryOrder) (1 : EvaporationClock 1) ∅ from
    one_terminal_all,dite_true]
  simp [show (accessSet (order:=oneDiaryOrder) (1 : EvaporationClock 1) ∅).card=1 from
    one_terminal_access_card]

end SixBirdsBH.Decoding
