import SixBirdsBH.Access.JointSource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction

def jointWire : PhaseWires ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 0) (Sum.elim Fin.elim0 (fun b => if b then 2 else 1))
  invFun i := ![phaseA,phaseB,phaseC] i
  left_inv p := by
    rcases p with u | p
    · cases u; rfl
    · rcases p with p | b
      · exact Fin.elim0 p
      · cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def jointOriginalWord := jointWord.map (CliffordGate.map jointWire.symm.toEmbedding)
def jointSchedule : LegalSchedule phaseOrder := firstSchedule phaseOrder jointOriginalWord

theorem joint_initial_return (d : Bool) :
    (classicalConditioned (Z:=Bool) (fun _ : Unit => d) (fun _ : Fin 0 => false)).reindex
      (wireBasisEquiv jointWire)=jointInput d := by
  unfold classicalConditioned jointInput
  rw [basisState_reindex]
  congr 1
  funext i
  fin_cases i <;> cases d <;> rfl

theorem joint_physical_chart :
    (wireBasisEquiv jointWire).trans jointBasis=phasePhysicalChart := by
  apply Equiv.ext
  intro b
  rfl

/-- One legal schedule works for both original classical diary inputs, at every
cut after preparation. The formation environment is empty; no reference or
auxiliary operation is supplied by this classical source return. -/
theorem joint_original_source_return (d : Bool) (t : ℕ) (ht : 1≤t) :
    ((jointSchedule.state (phaseInitial d) t).marginalRight).reindex phasePhysicalChart=
      jointDensity d := by
  have hm : relocate (wireBasisEquiv jointWire) (jointSchedule.cumulative t)=cliffordCircuitMatrix jointWord := by
    rw [← LegalSchedule.compiled_matrix]
    change relocate _ (cliffordCircuitMatrix ((firstSchedule phaseOrder jointOriginalWord).compiled t))=_
    rw [first_schedule_compiled_positive phaseOrder jointOriginalWord (by decide) t ht]
    unfold jointOriginalWord
    rw [cliffordWord_map_equiv]
    exact relocate_inverse _ _
  rw [← joint_physical_chart,← density_reindex_trans]
  unfold phaseInitial
  rw [LegalSchedule.state_physical_marginal,classicalScheduleInitial,density_tensor_marginal,
    density_reindex_encode,joint_initial_return]
  apply density_ext
  change relocate jointBasis
    (relocate (wireBasisEquiv jointWire) (jointSchedule.cumulative t) * (jointInput d).matrix *
      (relocate (wireBasisEquiv jointWire) (jointSchedule.cumulative t))ᴴ)=_
  rw [hm]
  rfl

theorem joint_actual_cut_return (d : Bool) :
    (jointSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart=jointDensity d := by
  unfold LegalSchedule.atCut
  rw [density_reindex_trans,phase_cut_diagram,← density_reindex_trans,empty_env_reindex]
  exact joint_original_source_return d 2 (by omega)

def jointRadiation (d : Bool) : Density (Qubit × Qubit) :=
  ((jointSchedule.atCut (phaseInitial d) 2).marginalRight).reindex phaseRadiationBasis

theorem joint_radiation_return (d : Bool) : jointRadiation d=exteriorView (jointDensity d) := by
  rw [← joint_actual_cut_return d]
  unfold exteriorView phaseCutChart
  rw [← density_reindex_trans]
  have hs := density_reindex_symm
    ((jointSchedule.atCut (phaseInitial d) 2).reindex (Equiv.prodCongr phaseRadiationBasis phaseComplementBasis))
    (Equiv.prodComm (Qubit × Qubit) Qubit)
  have hm := congrArg Density.marginalRight hs
  simp only [Equiv.prodComm_symm] at hm
  rw [hm]
  exact (density_marginal_reindex_prod _ phaseRadiationBasis phaseComplementBasis).symm

end SixBirdsBH.Access
