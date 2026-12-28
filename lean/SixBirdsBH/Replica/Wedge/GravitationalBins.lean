import SixBirdsBH.Limits.NativeNearestGrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual proposal-grid return for the new gravitational vN error budget.
The Gaussian Gram-neighborhood proof earns the spectral entropy bounds
mathematically. This file converts those nats bounds to the original Fin4
nearest-up bins; it does not substitute Renyi2 for a perturbed vN entropy. -/
noncomputable section
namespace SixBirdsBH.Replica.Wedge.GravitationalBins
open SixBirdsBH.Limits.NativeNearestGrid

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def errorNats : ℝ := (2 + 7 * Real.log 2) / 32

theorem errorNats_lt_half : errorNats < Real.log 2 / 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  unfold errorNats
  linarith

/-- The actual finite j1 grid applied to intrinsic vN entropy, converted to bits. -/
def natsIndex (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ Real.log 2) : Fin 4 :=
  finiteGridIndex 3 1 (by decide) (s / Real.log 2)
    (div_nonneg hs0 log_two_pos.le) (by
      have h : s / Real.log 2 ≤ 1 := (div_le_one log_two_pos).mpr hs1
      exact h.trans (by norm_num))

theorem natsIndex_zero (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ Real.log 2)
    (herr : s ≤ errorNats) : natsIndex s hs0 hs1 = 0 := by
  apply Fin.ext
  change nearestGridIndex 1 (s / Real.log 2) = 0
  apply (nearestGridIndex_eq_iff 1 _ (div_nonneg hs0 log_two_pos.le) 0).mpr
  have h : s / Real.log 2 < 1 / 2 :=
    (div_lt_iff₀ log_two_pos).mpr (by have := errorNats_lt_half; linarith)
  norm_num
  constructor
  · have := div_nonneg hs0 log_two_pos.le
    linarith
  · exact h

theorem natsIndex_one (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ Real.log 2)
    (herr : |s - Real.log 2| ≤ errorNats) : natsIndex s hs0 hs1 = 1 := by
  apply Fin.ext
  change nearestGridIndex 1 (s / Real.log 2) = 1
  apply (nearestGridIndex_eq_iff 1 _ (div_nonneg hs0 log_two_pos.le) 1).mpr
  have hlo : 1 / 2 ≤ s / Real.log 2 :=
    (le_div_iff₀ log_two_pos).mpr (by
      have := (abs_le.mp herr).1
      have := errorNats_lt_half
      linarith)
  have hhi : s / Real.log 2 ≤ 1 := (div_le_one log_two_pos).mpr hs1
  norm_num
  exact ⟨hlo, by linarith⟩

#print axioms errorNats
#print axioms errorNats_lt_half
#print axioms natsIndex
#print axioms natsIndex_zero
#print axioms natsIndex_one
end SixBirdsBH.Replica.Wedge.GravitationalBins
