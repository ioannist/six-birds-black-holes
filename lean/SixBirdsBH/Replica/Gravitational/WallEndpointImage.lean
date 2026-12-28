import SixBirdsBH.Replica.Gravitational.WallEndpointRadialPrice

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

variable {b₀ d : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b)

def tailWeight (b d : ℝ) (n : ℕ) :=
  (sinh ((d+(n+1:ℝ)*b)/2) ^ 4)⁻¹

/-- n+1 and −n−2 are the two disjoint rays of non-simple windings.
The latter argument is reflected using evenness of the fourth power. -/
def imageSum (b d : ℝ) := ∑' n, (tailWeight b d n + tailWeight b (b-d) n)

def imageFactor (b₀ : ℝ) := 16/(1-exp (-b₀))^4

theorem reflected (b d : ℝ) (n : ℕ) :
    (sinh ((d + (-(n:ℝ)-2)*b)/2) ^ 4)⁻¹ = tailWeight b (b-d) n := by
  rw [show (d + (-(n:ℝ)-2)*b)/2 = -((b-d+(n+1:ℝ)*b)/2) by ring,Real.sinh_neg,tailWeight]
  ring

theorem ray_formula (x : ℝ) :
    (sinh (x/2)^4)⁻¹ = imageFactor x * exp (-2*x) := by
  have he : sinh (x/2) = exp (x/2) * (1-exp (-x)) / 2 := by
    rw [Real.sinh_eq,mul_sub,mul_one,←exp_add,show x/2 + -x = -(x/2) by ring]
  rw [he,div_pow,mul_pow,←exp_nat_mul,show -2*x = -((4:ℕ)*(x/2)) by push_cast; ring,
    Real.exp_neg ((4:ℕ)*(x/2)),imageFactor]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

theorem imageFactor_nn (b₀ : ℝ) : 0 ≤ imageFactor b₀ := by unfold imageFactor; positivity

include hb₀ in
theorem ray_bound (hx : b₀ ≤ x) :
    (sinh (x/2)^4)⁻¹ ≤ imageFactor b₀ * exp (-2*x) := by
  rw [ray_formula]
  have h0 := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₀))
  have he : 1-exp (-b₀) ≤ 1-exp (-x) := sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hx)) _
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos h0 4)
      (pow_le_pow_left₀ h0.le he 4)) (exp_pos _).le

#print axioms tailWeight
#print axioms imageSum
#print axioms imageFactor
#print axioms reflected
#print axioms ray_formula
#print axioms imageFactor_nn
#print axioms ray_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
