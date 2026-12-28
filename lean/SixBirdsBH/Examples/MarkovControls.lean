import SixBirdsBH.Information.DeterministicDeficit
import SixBirdsBH.Examples.FiniteInformation

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Examples
open Information

theorem fair_entropy : fairBit.entropy = Real.log 2 := by
  simp [FiniteLaw.entropy, fairBit]

theorem fair_hidden_deficit :
    intrinsicDeficit fairBit (fun _ => false) FiniteLaw.point = ENNReal.ofReal (Real.log 2) := by
  have he := deterministic_deficit_eq_entropy fairBit (fun _ => false) (fun b : Bool => b)
  have hh : intrinsicDeficit fairBit (fun _ => false) FiniteLaw.point =
      ENNReal.ofReal (conditionalEntropy fairBit (fun _ => false) FiniteLaw.point) := by
    simpa using he
  rw [hh]
  congr 1
  simp only [conditionalEntropy, Fintype.sum_bool]
  rw [mixed_conditional_row, fair_entropy]
  norm_num [FiniteLaw.push, fairBit]

theorem fair_true_kernel_zero_misspecification :
    misspecification fairBit (fun _ => false) FiniteLaw.point
      (fairBit.conditional (fun _ => false) FiniteLaw.point) = 0 :=
  misspecification_true _ _ _

theorem fair_predictive_split :
    0 < intrinsicDeficit fairBit (fun _ => false) FiniteLaw.point := by
  apply (deterministic_deficit_pos_iff_split_pair fairBit (fun _ => false) id).mpr
  exact ⟨false, true, by norm_num [fairBit], by norm_num [fairBit], rfl, by decide⟩

theorem fair_wrong_kernel_infinite :
    predictiveLoss fairBit (fun _ => false) FiniteLaw.point (fun _ => FiniteLaw.point true) = ∞ := by
  apply (weightedKL_top_iff _ _ _).mpr
  refine ⟨false, by norm_num [fairBit], ?_⟩
  intro h
  have hf := h false (by simp [FiniteLaw.point])
  norm_num [FiniteLaw.point] at hf

theorem fair_decomposition_infinite :
    predictiveLoss fairBit (fun _ => false) FiniteLaw.point (fun _ => FiniteLaw.point true) =
      ENNReal.ofReal (Real.log 2) +
        misspecification fairBit (fun _ => false) FiniteLaw.point (fun _ => FiniteLaw.point true) := by
  rw [markov_kl_decomposition, fair_hidden_deficit]

theorem identity_observation_closed :
    intrinsicDeficit fairBit id FiniteLaw.point = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x x' _ _ h
  exact congrArg FiniteLaw.point h

/-- Refutes deleting the intrinsic term from the decomposition on a coarse
current observation. The true macro law has zero misspecification. -/
theorem fair_cannot_drop_intrinsic :
    predictiveLoss fairBit (fun _ => false) FiniteLaw.point
        (fairBit.conditional (fun _ => false) FiniteLaw.point) ≠
      misspecification fairBit (fun _ => false) FiniteLaw.point
        (fairBit.conditional (fun _ => false) FiniteLaw.point) := by
  intro h
  change intrinsicDeficit fairBit (fun _ => false) FiniteLaw.point = _ at h
  rw [misspecification_true] at h
  exact (ne_of_gt fair_predictive_split) h

theorem fair_wrong_kernel_not_minimum :
    predictiveLoss fairBit (fun _ => false) FiniteLaw.point (fun _ => FiniteLaw.point true) ≠
      intrinsicDeficit fairBit (fun _ => false) FiniteLaw.point := by
  intro h
  have hc := intrinsicDeficit_ne_top fairBit (fun _ => false) FiniteLaw.point
  apply hc
  rw [← h, fair_wrong_kernel_infinite]

/-- A deliberately wrong macro row at an unsupported current value cannot
change the supported minimum. This also tests a source law with a zero atom. -/
theorem unsupported_macro_row_does_not_change_optimum :
    predictiveLoss (FiniteLaw.point false) id FiniteLaw.point (fun _ => FiniteLaw.point false) =
      intrinsicDeficit (FiniteLaw.point false) id FiniteLaw.point := by
  have hloss : predictiveLoss (FiniteLaw.point false) id FiniteLaw.point
      (fun _ => FiniteLaw.point false) = 0 := by
    simp [predictiveLoss, weightedKL, FiniteLaw.point]
  have hdef : intrinsicDeficit (FiniteLaw.point false) id FiniteLaw.point = 0 := by
    apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
    intro x x' _ _ h
    exact congrArg FiniteLaw.point h
  rw [hloss, hdef]

end SixBirdsBH.Examples
