import SixBirdsBH.Replica.Gravitational.WallWeightsConditional

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

def centreLeft (x y : ℝ) := x + (y-x)/4
def centreRight (x y : ℝ) := y - (y-x)/4

theorem middle_floor (ha : 0 < a) (hx : |x| ≤ a) (hy : |y| ≤ a) (h : x ≤ y)
    (hz : z ∈ Icc (centreLeft x y) (centreRight x y)) :
    a/4*(y-x) ≤ a^2-z^2 := by
  obtain ⟨hl,hr⟩ := hz
  unfold centreLeft at hl
  unfold centreRight at hr
  have he : |z| ≤ a-(y-x)/4 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hy).2]⟩
  have hd : (y-x)/4 ≤ a-|z| := by linarith
  have hf := mul_le_mul hd (le_add_of_nonneg_right (abs_nonneg z) : a ≤ a+|z|)
    ha.le ((by linarith : 0 ≤ (y-x)/4).trans hd)
  nlinarith only [hf,sq_abs z]

theorem profile_minimum (hl : 0 < lam) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  obtain ⟨x,hx,he⟩ := (isCompact_Icc (a := -a) (b := a)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) (bohr_raw_q_profile_smooth hl).continuous.continuousOn
  exact ⟨_,bohr_raw_q_profile_positive hl (abs_le.mpr hx),fun _ hu => he (abs_le.mp hu)⟩

def lowerScale (lam m : ℝ) := m * √(bohrRawRadius lam / 4) / (4*π)

include hl in
theorem lowerScale_pos (hm : 0 < m) : 0 < lowerScale lam m := by
  have := radius_pos hl
  unfold lowerScale; positivity

#print axioms centreLeft
#print axioms centreRight
#print axioms middle_floor
#print axioms profile_minimum
#print axioms lowerScale
#print axioms lowerScale_pos
end SixBirdsBH.Replica.Gravitational.WallInverse
