import SixBirdsBH.Closure.Approximate.SelectedEarlyFailure
import SixBirdsBH.Closure.Approximate.SelectedExactRecovery127
import SixBirdsBH.Closure.Approximate.SelectedZeroCode127

/-! The six source tests concern one 127-wire native draw throughout. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Closure.Approximate.SelectedInstanceChecks
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.RecoveryFailure
open NativeLaw SelectedNativeHistory SelectedEntropy127 SelectedEarlyFailure
open SelectedReferenceDefect SelectedLateDefect

/-- The actual entropy, exact-recovery probe, early and late defect,
zero-depth wire, and receiver admission checks on one retained history. -/
def failedCheck {L : ℕ} (x : History emissionOrder L) : Fin 6 → Prop :=
  ![¬ClassicalGood emissionOrder entropyWindow x ∨ ¬QuantumGood emissionOrder entropyWindow x,
    SelectedExactRecovery127.exactProbeFailure x,
    earlyDefectFailure (h:=63) emissionOrder 11 x,
    lateDefectFailure (h:=63) emissionOrder 11 x,
    ∃ p, (1/2:ℝ) ≤ SelectedZeroCode127.zeroWireScore x p,
    (1/64:ℝ) < referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i)]

private def allowances : Fin 6 → ℝ :=
  ![11/4096, 1/4096, 1/4096, 1/4096, 1/4096, 1/4096]

private theorem exact_allowance :
    min 1 (2*127*(1/Real.sqrt ((2:ℝ)^127) + 4/((2:ℝ)^127+1))) ≤ 1/4096 := by
  have hs : (2:ℝ)^63 ≤ Real.sqrt ((2:ℝ)^127) := Real.le_sqrt_of_sq_le (by norm_num)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^63) hs
  apply (min_le_right _ _).trans
  calc
    _ ≤ 2*127*(1/((2:ℝ)^63) + 4/((2:ℝ)^127+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add hi (le_refl _)) (by norm_num)
    _ ≤ _ := by norm_num

private theorem check_failure_bound (net : Source) (concentration : HaarConcentration (Fin 126))
    (i : Fin 6) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x => failedCheck x i) ≤ allowances i := by
  fin_cases i
  · exact selected_entropy_failure net
  · exact (SelectedExactRecovery127.selected_exact_recovery_failure net).trans exact_allowance
  · exact selected_early_failure_127 net concentration
  · exact (selected_late_defect_failure_127 net).trans ((min_le_right _ _).trans (by norm_num [allowances]))
  · exact (SelectedZeroCode127.selected_zero_wire_failure net).trans (by norm_num [allowances])
  · exact (SelectedReceiver127.selected_first_receiver_test net).trans (by norm_num [allowances])

/-- The six-check pass probability is strictly above 99/100. The only
external input here is the published Haar concentration theorem. -/
theorem selected_six_checks_pass (net : Source) (concentration : HaarConcentration (Fin 126)) :
    (99/100:ℝ) < eventMass (selectedLaw emissionOrder paddingWire net)
      (fun x => ∀ i, ¬failedCheck x i) := by
  classical
  let ν := selectedLaw emissionOrder paddingWire net
  let B (x : History emissionOrder (commonLength net.length 127)) := ∃ i, failedCheck x i
  have hfail : eventMass ν B ≤ 1/256 := by
    calc
      _ ≤ ∑ i : Fin 6, eventMass ν (fun x => failedCheck x i) := finite_union_bound ν failedCheck
      _ ≤ ∑ i : Fin 6, allowances i := Finset.sum_le_sum (fun i _ => check_failure_bound net concentration i)
      _ = _ := by norm_num [allowances,Fin.sum_univ_succ]
  have hsum : eventMass ν (fun x => ∀ i, ¬failedCheck x i) + eventMass ν B = 1 := by
    unfold eventMass
    rw [← Finset.sum_add_distrib,← ν.total]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : B x
    · have hnot : ¬∀ i, ¬failedCheck x i := by
        intro hg
        obtain ⟨i,hi⟩ := h
        exact hg i hi
      simp [h,hnot]
    · have hg : ∀ i, ¬failedCheck x i := fun i hi => h ⟨i,hi⟩
      simp [h,hg]
  exact (by linarith : (99/100:ℝ) < 1-eventMass ν B).trans_le (by linarith)

#print axioms selected_six_checks_pass

end SixBirdsBH.Closure.Approximate.SelectedInstanceChecks
