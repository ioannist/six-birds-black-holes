import SixBirdsBH.Closure.Smoothness.TrainCoefficients
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {f g : ℕ → ℝ} {a b z : ℝ}
variable {d D : ℝ} {ι : Type*}

def factor (d z : ℝ) := (1+(1-z)*d)⁻¹
def circle (d : ℝ) (n : ℕ) := (1+d)⁻¹ * (d/(1+d))^n

theorem exp_range : exp 1 ∈ Icc (1:ℝ) 3 :=
  ⟨one_le_exp_iff.mpr zero_le_one,by linarith [Real.exp_one_lt_d9]⟩

theorem factor_bound (hd : |d| ≤ D) (hs : D ≤ 1/8) (hz : z ∈ Icc (0:ℝ) 3) :
    0 < factor d z ∧ factor d z ≤ exp (4*D) := by
  have hn := (abs_nonneg _).trans hd
  have he : |(1-z)*d| ≤ 2*D := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩) hd
      (abs_nonneg _) (by norm_num)
  have he' := (abs_le.mp he).1
  unfold factor
  have hp : 0 < 1+(1-z)*d := by linarith
  refine ⟨by positivity,le_trans ?_ (add_one_le_exp (4*D))⟩
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg hn (show 0 ≤ (1-z)*d+2*D by linarith)]

theorem circle_sum (hd : |d| ≤ 1/8) (hz : z ∈ Icc (0:ℝ) 3) :
    Series (circle d) z (factor d z) := by
  have hp : 0 < 1+d := by linarith [(abs_le.mp hd).1]
  have hr : ‖d/(1+d)*z‖ < 1 := by
    rw [norm_mul,Real.norm_eq_abs,abs_div,abs_of_pos hp,Real.norm_of_nonneg hz.1,
      div_mul_eq_mul_div,div_lt_iff₀ hp]
    have he := mul_le_mul hd hz.2 hz.1 (show (0:ℝ) ≤ 1/8 by norm_num)
    linarith [(abs_le.mp hd).1]
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left ((1+d)⁻¹)
  have he : (1+d)⁻¹*(1-d/(1+d)*z)⁻¹ = factor d z := by
    rw [← mul_inv]
    unfold factor
    congr 1
    field_simp
    <;> ring
  rw [he] at h
  simpa only [Series,circle,mul_pow,← mul_assoc] using h

theorem series_prod (s : Finset ι) (D : ι → ℝ) (hd : ∀ i, |D i| ≤ 1/8) :
    ∃ f : ℕ → ℝ, ∀ z ∈ Icc (0:ℝ) 3, Series f z (∏ i ∈ s, factor (D i) z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f,h⟩ := constant
    exact ⟨f,fun z _ => by simpa using h z⟩
  | @insert i t hi ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨join (circle (D i)) f,fun z hz => ?_⟩
    rw [Finset.prod_insert hi]
    exact joined (circle_sum (hd i) hz) (h z hz)

#print axioms exp_range
#print axioms factor_bound
#print axioms circle_sum
#print axioms series_prod
end SixBirdsBH.Closure.Smoothness.CompactReader
