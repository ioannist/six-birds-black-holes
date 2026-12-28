import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

open Real
def pulse (s : ℝ) :=
  (-s-s^2/2)*smoothTransition (4*s+2)*smoothTransition (2-4*s)

def ramp (y : ℝ) :=
  smoothTransition (8*y+3) * ((1-smoothTransition (16*y-1)) +
    smoothTransition (16*y-1) * (smoothTransition (400*(1/3-y)) * (1-3*y)))

theorem smooth :
    ContDiff ℝ ∞ pulse ∧ ContDiff ℝ ∞ ramp := by
  unfold pulse ramp
  constructor <;> fun_prop

theorem pulse_zero (s : ℝ) (h : 1/2 ≤ |s|) : pulse s = 0 := by
  rcases le_abs.mp h with h|h
  · simp [pulse,smoothTransition.zero_of_nonpos (by linarith : 2-4*s ≤ 0)]
  · simp [pulse,smoothTransition.zero_of_nonpos (by linarith : 4*s+2 ≤ 0)]

theorem pulse_middle (s : ℝ) (h : |s| ≤ 1/4) : pulse s = -s-s^2/2 := by
  rw [abs_le] at h
  simp [pulse,smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*s+2),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-4*s)]

theorem ramp_zero (y : ℝ) (h : 3/8 ≤ |y|) : ramp y = 0 := by
  rcases le_abs.mp h with h|h
  · simp [-one_div,ramp,smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*y-1),
      smoothTransition.zero_of_nonpos (by linarith : 400*(1/3-y) ≤ 0)]
  · simp [-one_div,ramp,smoothTransition.zero_of_nonpos (by linarith : 8*y+3 ≤ 0)]

theorem ramp_top (y : ℝ) (h : |y| ≤ 1/16) : ramp y = 1 := by
  rw [abs_le] at h
  simp [-one_div,ramp,smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*y+3),
    smoothTransition.zero_of_nonpos (by linarith : 16*y-1 ≤ 0)]

theorem middle (y : ℝ) (h : y ∈ Icc (1/8:ℝ) (33/100)) : ramp y = 1-3*y := by
  simp [-one_div,ramp,smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ 8*y+3),
    smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ 16*y-1),
    smoothTransition.one_of_one_le (by linarith [h.2] : 1 ≤ 400*(1/3-y))]

theorem range_ramp (y : ℝ) : 0 ≤ ramp y ∧ ramp y ≤ 1 := by
  let L := smoothTransition (8*y+3)
  let T := smoothTransition (16*y-1)
  let U := smoothTransition (400*(1/3-y)) * (1-3*y)
  have hl : 0 ≤ L := smoothTransition.nonneg _
  have hlu : L ≤ 1 := smoothTransition.le_one _
  have ht : 0 ≤ T := smoothTransition.nonneg _
  have htu : T ≤ 1 := smoothTransition.le_one _
  by_cases hy : y ≤ 0
  · simpa [ramp,L,smoothTransition.zero_of_nonpos (by linarith : 16*y-1 ≤ 0)] using And.intro hl hlu
  have hu : 0 ≤ U ∧ U ≤ 1 := by
    by_cases hz : 1/3 ≤ y
    · simp [-one_div,U,smoothTransition.zero_of_nonpos (by linarith : 400*(1/3-y) ≤ 0)]
    · exact ⟨mul_nonneg (smoothTransition.nonneg _) (by linarith),
        (mul_le_of_le_one_left (by linarith : 0 ≤ 1-3*y) (smoothTransition.le_one _)).trans (by linarith)⟩
  have h₀ : 0 ≤ 1-T+T*U := add_nonneg (by linarith) (mul_nonneg ht hu.1)
  have h₁ : 1-T+T*U ≤ 1 := by linarith [mul_le_of_le_one_right ht hu.2]
  exact ⟨mul_nonneg hl h₀,(mul_le_of_le_one_left h₀ hlu).trans h₁⟩

#print axioms smooth
#print axioms pulse_zero
#print axioms pulse_middle
#print axioms ramp_zero
#print axioms ramp_top
#print axioms middle
#print axioms range_ramp
end SixBirdsBH.Closure.Smoothness.NormalCollar
