import SixBirdsBH.Information.FiniteKL
import SixBirdsBH.Prediction.Saturation

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Examples
open Information

def fairBit : FiniteLaw Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

theorem deterministic_support_loss :
    kl (FiniteLaw.point false) (FiniteLaw.point true) = ∞ := by
  apply (kl_eq_top_iff _ _).mpr
  exact ⟨false, by norm_num [FiniteLaw.point], by simp [FiniteLaw.point]⟩

theorem deterministic_correct :
    kl (FiniteLaw.point false) (FiniteLaw.point false) = 0 := kl_self _

/-- Distinct deterministic next values behind a constant current observation
give the actual fair conditional row, by the constructed finite Bayes formula. -/
theorem mixed_conditional_row :
    fairBit.conditional (fun _ => false) FiniteLaw.point false = fairBit := by
  apply FiniteLaw.ext
  intro z
  cases z <;> norm_num [FiniteLaw.conditional, FiniteLaw.posterior,
    FiniteLaw.push, FiniteLaw.mixture, FiniteLaw.point, fairBit, Fintype.sum_bool]

theorem mixed_loss_log_two (b : Bool) :
    kl (FiniteLaw.point b) fairBit = ENNReal.ofReal (Real.log 2) := by
  rw [kl_point_of_pos b fairBit (by norm_num [fairBit])]
  congr 1
  simp [fairBit]

theorem mixed_loss_positive (b : Bool) : 0 < kl (FiniteLaw.point b) fairBit := by
  rw [mixed_loss_log_two, ENNReal.ofReal_pos]
  exact Real.log_pos (by norm_num)

theorem unsupported_current_row : (fairBit.push (fun _ => false)).mass true = 0 := by
  simp [FiniteLaw.push]

theorem unsupported_row_not_charged (q : FiniteLaw Bool) :
    ENNReal.ofReal ((fairBit.push (fun _ => false)).mass true) * kl fairBit q = 0 := by
  simp [unsupported_current_row]

/-- The represented one-step entropy law of the exact two-wire state orbit.
The return from the Python orbit count to this law is still an external bridge. -/
def orbitEntropyLaw : FiniteLaw Bool where
  mass b := if b then 2 / 5 else 3 / 5
  nonneg b := by cases b <;> norm_num
  total := by norm_num [Fintype.sum_bool]

theorem orbit_entropy_value : orbitEntropyLaw.entropy =
    -((3 / 5 : ℝ) * Real.log (3 / 5) + (2 / 5 : ℝ) * Real.log (2 / 5)) := by
  simp [FiniteLaw.entropy, orbitEntropyLaw]
  ring

theorem orbit_entropy_positive : 0 < orbitEntropyLaw.entropy := by
  rw [orbit_entropy_value]
  have h3 : Real.log (3 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : Real.log (2 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

theorem orbit_next_row_not_tropical : orbitEntropyLaw ≠ FiniteLaw.point true := by
  intro h
  have hh := congrArg (fun p : FiniteLaw Bool => p.mass false) h
  norm_num [orbitEntropyLaw, FiniteLaw.point] at hh

theorem orbit_tropical_kl_infinite : kl orbitEntropyLaw (FiniteLaw.point true) = ∞ := by
  apply (kl_eq_top_iff _ _).mpr
  exact ⟨false, by norm_num [orbitEntropyLaw], by simp [FiniteLaw.point]⟩

theorem bell_terminal_saturation :
    Prediction.Saturated 1 1 (fun t => if t = 0 then 0 else 1) 1 := by
  norm_num [Prediction.Saturated]

theorem bell_first_step_hawking_correct :
    (1 : ℝ) = min ((0 : ℝ) + 1) 1 := by norm_num

end SixBirdsBH.Examples
