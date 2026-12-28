import SixBirdsBH.Adequacy.PrimaryConverse
import SixBirdsBH.Examples.AdequacyControls

noncomputable section
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Adequacy

theorem one_diary_initial_physical_residual_nonzero : physicalXi oneDiarySchedule 0 ∅≠0 := by
  intro h
  have hz := (physicalXi_radiation_zero_iff_budget oneDiarySchedule 0).mp h
  rw [one_diary_coherent_budget_initial] at hz
  contradiction

theorem formation_initial_physical_residual_nonzero : physicalXi coherentFormationSchedule 0 ∅≠0 := by
  intro h
  have hz := (physicalXi_radiation_zero_iff_budget coherentFormationSchedule 0).mp h
  rw [formation_coherent_budget_initial] at hz
  contradiction

theorem one_diary_exact_physical_transition (c : EvaporationClock 1) :
    physicalXi oneDiarySchedule c ∅=0 ↔ 1≤c.val := by
  rw [physicalXi_radiation_zero_iff_after_collapse,one_diary_coherent_collapse]

theorem formation_primary_converse (c : EvaporationClock 2)
    (J : Finset (ClassicalWires Unit Unit (Fin 0))) :
    physicalXi coherentFormationSchedule c J=0 ↔ UniformCoherentRecovery coherentFormationSchedule c J :=
  physicalXi_zero_iff_uniform_coherent _ _ _

theorem empty_primary_converse : physicalXi emptyBudgetSchedule 0 ∅=0 ∧
    UniformCoherentRecovery emptyBudgetSchedule 0 ∅ := by
  have hz := empty_physical_bridge
  exact ⟨hz,(physicalXi_zero_iff_uniform_coherent _ _ _).mp hz⟩

def twoDiaryConverseOrder : ClassicalWires (Fin 2) Unit (Fin 0) ≃ Fin 3 :=
  (Fintype.equivFin _).trans (finCongr (by simp [ClassicalWires]))

def twoDiaryConverseSchedule : LegalSchedule twoDiaryConverseOrder := idleSchedule twoDiaryConverseOrder

theorem two_diary_initial_physical_residual_nonzero : physicalXi twoDiaryConverseSchedule 0 ∅≠0 := by
  intro h
  have hz := (physicalXi_radiation_zero_iff_budget twoDiaryConverseSchedule 0).mp h
  have hi : coherentBudget twoDiaryConverseSchedule 0=2 := by
    simpa using coherentBudget_initial twoDiaryConverseSchedule
  omega

theorem two_diary_terminal_uniform_return : physicalXi twoDiaryConverseSchedule (terminalClock 3) ∅=0 ∧
    UniformCoherentRecovery twoDiaryConverseSchedule (terminalClock 3) ∅ := by
  have hz := (physicalXi_radiation_zero_iff_budget twoDiaryConverseSchedule (terminalClock 3)).mpr
    (coherentBudget_terminal twoDiaryConverseSchedule)
  exact ⟨hz,(physicalXi_zero_iff_uniform_coherent _ _ _).mp hz⟩

/-- The primary theorem does not turn a general injective CPTP response into
a physical recovery theorem. The previously proved obstruction is retained. -/
theorem primary_source_boundary_retained :
    SixBirdsNeedles.XiCore.xi (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit))
      noisyPhase.tracelessMap.toContinuousLinearMap=0 ∧ ¬CoherentRecovery noisyPhaseChoi :=
  general_cptp_linear_converse_fails

end SixBirdsBH.Examples
