import SixBirdsBH.Recovery.TwoCoordinate.Budgets
import SixBirdsBH.Architecture.PredictionRecovery
import SixBirdsBH.Recovery.CoherentInitial
import SixBirdsBH.Prediction.GridLoss

noncomputable section
open scoped BigOperators ENNReal Matrix
namespace SixBirdsBH.Recovery.TwoCoordinate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Recovery SixBirdsBH.Examples SixBirdsBH.Architecture

/-- The existing actual n=1 emitted-diary idle schedule, with both original
diary labels present. This prior is explicit and has positive mass on both. -/
abbrev OneLabels := ClassicalLabel Unit (Fin 0)
def idleClassicalPrior : FiniteLaw (EvaporationClock 1 × OneLabels) :=
  (FiniteLaw.uniform OneLabels).atClock 0

theorem idle_classical_entropy (d : Unit → Bool) (f : Fin 0 → Bool) (t : ℕ) :
    emittedDiarySchedule.entropy (classicalScheduleInitial (Z:=Fin 0) d f) t=0 := by
  rw [classical_schedule_baseline,basisState_tensor]
  exact idle_basis_entropy oneDiaryOrder t

theorem idle_classical_grid (c : EvaporationClock 1) (l : OneLabels) :
    classicalGridObservation emittedDiarySchedule (c,l)=(c,0) := by
  simp [classicalGridObservation,classicalScheduleObservation,idle_classical_entropy,entropyIndex]

theorem idle_prior_both_diaries (b : Bool) :
    0 < idleClassicalPrior.mass (0,(diaryFlags b,emptyFormation)) := by
  rw [idleClassicalPrior,FiniteLaw.atClock_mass]
  simp only [ite_true]
  change 0<(Fintype.card OneLabels : ℝ)⁻¹
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Here the named Hawking law has genuinely infinite loss, whereas the
actual schedule's true law has zero loss on the SAME prior and SAME lens. -/
theorem idle_hawking_loss_top :
    predictiveLoss idleClassicalPrior (classicalGridObservation emittedDiarySchedule)
      (fun h => FiniteLaw.point (classicalGridObservation emittedDiarySchedule (scheduleMicroNext h)))
      hawkingKernel=∞ := by
  apply (grid_hawking_top_iff _ _).mpr
  apply (point_mismatch_pos_iff _ _ _).mpr
  refine ⟨(0,(diaryFlags false,emptyFormation)),idle_prior_both_diaries false,?_⟩
  simp only [Function.comp_apply]
  rw [show scheduleMicroNext (0,(diaryFlags false,emptyFormation))=
      (nextClock (0 : EvaporationClock 1),(diaryFlags false,emptyFormation)) from rfl,
    idle_classical_grid,idle_classical_grid]
  norm_num [hawkingNext,terminalClock,nextClock,hawkingEntropy]

theorem idle_true_loss_zero :
    predictiveLoss idleClassicalPrior (classicalGridObservation emittedDiarySchedule)
      (fun h => FiniteLaw.point (classicalGridObservation emittedDiarySchedule (scheduleMicroNext h)))
      (classicalScheduleTrueKernel emittedDiarySchedule (entropyIndex 1))=0 :=
  classical_schedule_true_loss_zero emittedDiarySchedule (entropyIndex 1) idleClassicalPrior

/-- These are two recovery coordinates for different original diary tasks;
no equality of their general criteria or decoder costs is asserted. -/
theorem idle_recovery_budgets :
    operationalBudget emittedDiarySchedule (0 : EvaporationClock 1)=1 ∧
    coherentBudget emittedDiarySchedule (0 : EvaporationClock 1)=1 ∧
    operationalBudget emittedDiarySchedule (terminalClock 1)=0 ∧
    coherentBudget emittedDiarySchedule (terminalClock 1)=0 := by
  refine ⟨?_,?_,(classical_budgets_terminal emittedDiarySchedule).2,
    coherentBudget_terminal emittedDiarySchedule⟩
  · simpa using operationalBudget_initial emittedDiarySchedule
  · simpa using coherentBudget_initial emittedDiarySchedule

/-- A minimum-loss law is present before radiation-only recovery is possible.
The statement compares success predicates, not numerical costs across criteria. -/
theorem idle_law_repaired_but_interior_still_required :
    predictiveLoss idleClassicalPrior (classicalGridObservation emittedDiarySchedule)
      (fun h => FiniteLaw.point (classicalGridObservation emittedDiarySchedule (scheduleMicroNext h)))
      (classicalScheduleTrueKernel emittedDiarySchedule (entropyIndex 1))=0 ∧
    operationalBudget emittedDiarySchedule (0 : EvaporationClock 1)=1 ∧
    ¬LawClassicalRecovery emittedDiarySchedule (0 : EvaporationClock 1) ∅ (entropyIndex 1)
      (classicalScheduleTrueKernel emittedDiarySchedule (entropyIndex 1)) := by
  refine ⟨idle_true_loss_zero,idle_recovery_budgets.1,?_⟩
  apply classical_positive_budget_blocks_law_only
  rw [idle_recovery_budgets.1]
  decide

/-- At full emission the physical original radiation contains both different
diary labels, while the unchanged spectral lens still identifies them. -/
theorem idle_terminal_actual_split :
    emittedDiarySpectral false=emittedDiarySpectral true ∧
    emittedDiaryRadiation false≠emittedDiaryRadiation true ∧
    diaryTrueProbability (emittedDiaryRadiation false)=0 ∧
    diaryTrueProbability (emittedDiaryRadiation true)=1 := by
  refine ⟨?_,radiation_split_pair,?_,?_⟩
  · rw [emittedDiarySpectral_constant,emittedDiarySpectral_constant]
  · simpa using emittedDiary_readout false
  · simpa using emittedDiary_readout true

end SixBirdsBH.Recovery.TwoCoordinate
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_prior_both_diaries
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_hawking_loss_top
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_true_loss_zero
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_recovery_budgets
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_law_repaired_but_interior_still_required
#print axioms SixBirdsBH.Recovery.TwoCoordinate.idle_terminal_actual_split
