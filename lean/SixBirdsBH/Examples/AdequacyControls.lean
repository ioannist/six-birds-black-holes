import SixBirdsBH.Adequacy.PhysicalRepair
import SixBirdsBH.Adequacy.EncodedPaths
import SixBirdsBH.Adequacy.ConverseControl
import SixBirdsBH.Examples.CoherentBudgetControls

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Adequacy

def biasedQubitBase : Density Qubit where
  matrix := Matrix.diagonal (fun b => if b=0 then (2/3 : ℂ) else 1/3)
  positive := Matrix.posSemidef_diagonal_iff.mpr (by intro b; fin_cases b <;> norm_num [Complex.le_def])
  trace_one := by norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Qubit]

theorem biasedQubitBase_posDef : biasedQubitBase.matrix.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro b
  fin_cases b <;> norm_num

theorem biasedQubitBase_distinct_weights : biasedQubitBase.matrix 0 0≠biasedQubitBase.matrix 1 1 := by
  norm_num [biasedQubitBase]

def unitBasisQubit : Basis Unit ≃ Qubit where
  toFun b := b ()
  invFun b := fun _ => b
  left_inv b := by funext u; cases u; rfl
  right_inv _ := rfl

def biasedDiaryBase : Density (Basis Unit) := biasedQubitBase.reindex unitBasisQubit.symm

theorem biasedDiaryBase_posDef : biasedDiaryBase.matrix.PosDef := by
  change ((Matrix.diagonal (fun b : Qubit => if b=0 then (2/3 : ℂ) else 1/3)).submatrix unitBasisQubit unitBasisQubit).PosDef
  rw [Matrix.submatrix_diagonal_equiv]
  apply Matrix.posDef_diagonal_iff.mpr
  intro b
  by_cases hb : b ()=0 <;> norm_num [unitBasisQubit,hb]

theorem one_diary_physical_tangent_paths
    (x : EncodedDirections oneDiarySchedule (terminalClock 1)) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → ∃ ρ : Density (Basis (ClassicalWires Unit (Fin 0) (Fin 0))),
      ρ.matrix=(encodedBase oneDiarySchedule (terminalClock 1) biasedDiaryBase).matrix+
        s • HS.toMatrix x.val.val :=
  encoded_direction_density_path _ _ _ biasedDiaryBase_posDef x

theorem one_diary_nondegenerate_physical_bridge :
    biasedDiaryBase.matrix.PosDef ∧ physicalXi oneDiarySchedule (terminalClock 1) ∅=0 :=
  ⟨biasedDiaryBase_posDef,coherent_zero_budget_zero_physicalXi _ _ one_diary_coherent_budget_terminal⟩

theorem formation_terminal_physical_bridge : physicalXi coherentFormationSchedule (terminalClock 2) ∅=0 :=
  coherent_zero_budget_zero_physicalXi _ _ formation_coherent_budget_terminal

theorem initial_diary_access_physical_bridge : physicalXi oneDiarySchedule 0 diarySet=0 :=
  coherent_recovery_zero_physicalXi _ _ _ (coherent_initial_successful oneDiarySchedule)

/-- The pure boundary has zero two-sided spectral margin. The positive-base
path theorem cannot be applied there without checking its PosDef premise. -/
theorem pure_base_no_positive_margin :
    ¬∃ δ : ℝ,0<δ ∧ algebraMap ℝ (CMatrix Qubit Qubit) δ≤(basisState (0 : Qubit)).matrix := by
  rintro ⟨δ,hδ,hm⟩
  have hp := ((Matrix.le_iff).mp hm).diag_nonneg (i:=1)
  have hr : (0 : ℝ)≤-δ := by
    simpa [Algebra.algebraMap_eq_smul_one,Matrix.sub_apply,Matrix.smul_apply,
      basisState,Density.pure,Matrix.vecMulVec,smul_eq_mul] using (Complex.le_def.mp hp).1
  linarith

theorem pure_base_two_sided_diagonal_obstruction (ε : ℝ) (hε : 0<ε) :
    ∃ s : ℝ,|s|<ε ∧ ¬((basisState (0 : Qubit)).matrix+s • zMatrix).PosSemidef := by
  refine ⟨ε/2,by rw [abs_of_pos (by positivity)]; linarith,?_⟩
  intro hp
  have hh := hp.diag_nonneg (i:=1)
  have hr : (0 : ℝ)≤-(ε/2) := by
    simpa [Matrix.add_apply,Matrix.smul_apply,basisState,Density.pure,Matrix.vecMulVec,
      zMatrix,smul_eq_mul] using (Complex.le_def.mp hh).1
  linarith

theorem general_cptp_linear_converse_fails :
    SixBirdsNeedles.XiCore.xi (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit))
      noisyPhase.tracelessMap.toContinuousLinearMap=0 ∧ ¬CoherentRecovery noisyPhaseChoi :=
  ⟨noisyPhase_zero_linear_residual,noisyPhase_no_coherent_recovery⟩

theorem one_diary_scalar_repair_certificate :
    ∃ m : ℕ,∃ M : EncodedDirections oneDiarySchedule 0 →L[ℝ] EuclideanSpace ℝ (Fin m),
      SixBirdsNeedles.XiCore.xi (diaryProbe oneDiarySchedule 0)
        (SixBirdsNeedles.XiCore.joint (accessProbe oneDiarySchedule 0 ∅) M)=0 ∧
      physicalHiddenRank oneDiarySchedule 0 ∅=m := by
  obtain ⟨idx,_,hz⟩ := physical_minimum_repair oneDiarySchedule 0 ∅
  exact ⟨_,SixBirdsQGGR.MinimumRepair.addedMeasurement (accessProbe oneDiarySchedule 0 ∅)
    (coordinateDiaryProbe oneDiarySchedule 0) idx,
    coordinate_repair_returns_diary _ _ _ _ hz,rfl⟩

theorem empty_physical_bridge : physicalXi emptyBudgetSchedule 0 ∅=0 :=
  coherent_zero_budget_zero_physicalXi _ _ empty_coherent_budget_collapse.1

end SixBirdsBH.Examples
