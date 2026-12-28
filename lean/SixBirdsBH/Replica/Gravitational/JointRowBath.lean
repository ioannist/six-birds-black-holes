import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import SixBirdsBH.Replica.Gravitational.JointRowTaggedEstimate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


variable {Ω a b d r x y z : ℝ} {χ ψ : ℝ → ℝ}

def response (Ω : ℝ) (χ : ℝ → ℝ) (x : ℝ) := emissionBath Ω x * χ x

theorem none (hx : x ≤ 0) : response Ω χ x = 0 := by
  simp [response,emissionBath,max_eq_right hx]

theorem response_le (ho : 0 < Ω) (hχ : |χ x| ≤ 1) :
    |response Ω χ x| ≤ 1 := by
  unfold response emissionBath
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ max x 0 / (Ω + max x 0))]
  exact mul_le_one₀ ((div_le_one (by positivity)).mpr (by linarith)) (abs_nonneg _) hχ

theorem small_response (ho : 0 < Ω) (hχ : |χ x| ≤ 1) (hd : 0 ≤ d) (hx : x ≤ d) :
    |response Ω χ x| ≤ d/Ω := by
  unfold response emissionBath
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ max x 0 / (Ω + max x 0))]
  exact (mul_le_of_le_one_right (by positivity) hχ).trans
    (div_le_div₀ hd (max_le hx hd) ho (by linarith [le_max_right x (0:ℝ)]))

theorem double_response (ho : 0 < Ω) (hχ : |χ x| ≤ 1) (hψ : |ψ y| ≤ 1)
    (hd : 0 ≤ d) (he : x+y ≤ d) :
    |response Ω χ x * response Ω ψ y| ≤ (d/Ω)^2 := by
  by_cases hx : x ≤ 0
  · rw [none hx,zero_mul,abs_zero];exact sq_nonneg _
  by_cases hy : y ≤ 0
  · rw [none hy,mul_zero,abs_zero];exact sq_nonneg _
  rw [abs_mul,sq]
  exact mul_le_mul (small_response ho hχ hd (by linarith))
    (small_response ho hψ hd (by linarith)) (abs_nonneg _) (by positivity)

#print axioms none
#print axioms response_le
#print axioms small_response
#print axioms double_response
end SixBirdsBH.Replica.Gravitational.Joint
