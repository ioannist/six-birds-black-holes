import SixBirdsBH.Adequacy.ClassicalBridge
import SixBirdsBH.Adequacy.ClassicalConverseControl
import SixBirdsBH.Examples.AdequacyControls

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Adequacy
open SixBirdsNeedles.XiCore

theorem biasedDiaryBase_diagonal : biasedDiaryBase.matrix.IsDiag := by
  change ((Matrix.diagonal (fun b : Qubit => if b=0 then (2/3 : ℂ) else 1/3)).submatrix
    unitBasisQubit unitBasisQubit).IsDiag
  exact (Matrix.isDiag_diagonal _).submatrix unitBasisQubit.injective

theorem one_diary_classical_physical_bridge :
    classicalPhysicalXi oneDiarySchedule (terminalClock 1) ∅=0 :=
  classical_zero_budget_zero_physicalXi _ _ (classical_budgets_terminal oneDiarySchedule).2

theorem formation_classical_physical_bridge :
    classicalPhysicalXi coherentFormationSchedule (terminalClock 2) ∅=0 :=
  classical_zero_budget_zero_physicalXi _ _ (classical_budgets_terminal coherentFormationSchedule).2

theorem initial_classical_diary_physical_bridge : classicalPhysicalXi oneDiarySchedule 0 diarySet=0 :=
  classical_recovery_zero_physicalXi _ _ _
    ((classical_descriptive_iff_operational _ _ _).mp (classical_initial_successful oneDiarySchedule))

theorem empty_classical_physical_bridge : classicalPhysicalXi emptyBudgetSchedule 0 ∅=0 := by
  simpa using classical_zero_budget_zero_physicalXi emptyBudgetSchedule (terminalClock 0)
    (classical_budgets_terminal emptyBudgetSchedule).2

theorem nondegenerate_classical_density_paths (x : ClassicalDirections oneDiarySchedule (terminalClock 1)) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → ∃ σ : Density (Basis Unit),σ.matrix.IsDiag ∧
      σ.matrix=biasedDiaryBase.matrix+s • HS.toMatrix (classicalDiaryProbe oneDiarySchedule (terminalClock 1) x).val ∧
      ((physicalEncodingChannel oneDiarySchedule 1).apply σ).matrix=
        (encodedBase oneDiarySchedule (terminalClock 1) biasedDiaryBase).matrix+s • HS.toMatrix x.val.val.val :=
  classical_density_paths _ _ _ biasedDiaryBase_posDef biasedDiaryBase_diagonal x

theorem qubitDephasing_map (P : CMatrix Qubit Qubit) :
    krausMap qubitDephasing.op P=Matrix.diagonal (Matrix.diag P) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitDephasing,krausMap,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.diagonal,Matrix.diag,Fin.sum_univ_succ,
      Matrix.vecMul,dotProduct,Qubit]

def dephasingDiagonalProbe : DiagonalLogical Qubit →L[ℝ] HS.TracelessSpace Qubit :=
  qubitDephasing.tracelessMap.toContinuousLinearMap ∘L diagonalQubitProbe

theorem dephasingDiagonalProbe_return : dephasingDiagonalProbe=diagonalQubitProbe := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  apply HS.toMatrix_injective
  change krausMap qubitDephasing.op (HS.toMatrix v.val.val)=HS.toMatrix v.val.val
  rw [qubitDephasing_map]
  exact v.property.diagonal_diag

theorem dephasing_zero_diagonal_residual : xi diagonalQubitProbe dephasingDiagonalProbe=0 := by
  have he := exact_adequacy diagonalQubitProbe dephasingDiagonalProbe
  exact he.1.mpr (he.2.1.mpr ⟨ContinuousLinearMap.id ℝ _,by rw [dephasingDiagonalProbe_return]; rfl⟩)

def phaseDirection : HS.TracelessSpace Qubit where
  val := HS.hermitianEquiv Qubit ⟨xMatrix,by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [xMatrix,Matrix.conjTranspose_apply]⟩
  property := by
    change (Matrix.trace xMatrix).re=0
    norm_num [Matrix.trace,xMatrix,Fin.sum_univ_succ,Qubit]

theorem phaseDirection_nonzero : phaseDirection≠0 := by
  intro hz
  have he := congrArg (fun v : HS.TracelessSpace Qubit => HS.toMatrix v.val 0 1) hz
  change xMatrix 0 1=0 at he
  norm_num [xMatrix] at he

theorem dephasing_loses_phase_direction : qubitDephasing.tracelessMap phaseDirection=0 := by
  apply Subtype.ext
  apply HS.toMatrix_injective
  change krausMap qubitDephasing.op xMatrix=0
  rw [qubitDephasing_map]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal,Matrix.diag,xMatrix]

theorem dephasing_nonzero_full_residual :
    xi (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit)) qubitDephasing.tracelessMap.toContinuousLinearMap≠0 := by
  intro hz
  have he := exact_adequacy (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit)) qubitDephasing.tracelessMap.toContinuousLinearMap
  have hk := (he.2.1.trans he.2.2).mp (he.1.mp hz)
  exact phaseDirection_nonzero (hk dephasing_loses_phase_direction)

/-- Exact diagonal adequacy and actual lost coherent phase on one physical channel. -/
theorem diagonal_full_target_separation :
    xi diagonalQubitProbe dephasingDiagonalProbe=0 ∧
      xi (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit)) qubitDephasing.tracelessMap.toContinuousLinearMap≠0 :=
  ⟨dephasing_zero_diagonal_residual,dephasing_nonzero_full_residual⟩

theorem general_classical_converse_fails : xi diagonalQubitProbe noisyBitDiagonalProbe=0 ∧
    ¬OperationalClassicalRecovery noisyBitStates id :=
  ⟨noisyBit_zero_diagonal_residual,noisyBit_no_classical_recovery⟩

end SixBirdsBH.Examples
