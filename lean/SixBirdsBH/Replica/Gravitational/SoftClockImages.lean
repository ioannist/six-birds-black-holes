import SixBirdsBH.Replica.Gravitational.SoftClockSegment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

/-- The non-simple images. The first pair has positive lengths b+d
and 2b-d. The inverse fourth power is even in the image length. -/
def inv4 (x : ℝ) := (sinh (x/2))⁻¹ ^ 4
def unitCost (b₀ : ℝ) := (2 / (1 - exp (-b₀)))^4
def ratio (b₀ : ℝ) := exp (-2*b₀)
def imageCost (b₀ : ℝ) := 2 * unitCost b₀ * (1 - ratio b₀)⁻¹

theorem inv4_le {x b₀ : ℝ} (hb₀ : 0 < b₀) (hx : b₀ ≤ x) :
    inv4 x ≤ unitCost b₀ * exp (-2*x) := by
  have hh : 0 < 1 - exp (-b₀) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₀))
  have he : sinh (x/2) = (exp (x/2)*(1-exp (-x))) / 2 := by
    rw [sinh_eq,mul_sub,mul_one,← exp_add]
    ring_nf
  have hx' : 0 < sinh (x/2) := sinh_pos_iff.mpr (half_pos (hb₀.trans_le hx))
  have hu : (sinh (x/2))⁻¹ ≤ (2/(1-exp (-b₀)))*exp (-(x/2)) := by
    rw [exp_neg (x/2),← div_eq_mul_inv,← one_div (sinh _)]
    field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx)) (exp_pos (x/2)).le]
  refine (pow_le_pow_left₀ (inv_pos.mpr hx').le hu 4).trans_eq ?_
  rw [mul_pow,← exp_nat_mul]
  rw [show (↑(4:ℕ):ℝ)*(-(x/2)) = -2*x by norm_num;ring]
  rfl

theorem ratio_ok {b₀ : ℝ} (hb₀ : 0 < b₀) : ratio b₀ ∈ Ioo (0:ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩

theorem imageCost_nn {b₀ : ℝ} (hb₀ : 0 < b₀) : 0 ≤ imageCost b₀ := by
  have := sub_pos.mpr (ratio_ok hb₀).2
  unfold imageCost unitCost
  positivity

theorem image_side {b b₀ t : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (ht : 0 ≤ t) (n : ℕ) :
    inv4 (b+t+n*b) ≤ unitCost b₀ * exp (-2*b) * ratio b₀ ^ n := by
  have hb' := hb₀.trans_le hb
  refine (inv4_le hb₀ (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb'.le] :
    b₀ ≤ b+t+n*b)).trans ?_
  rw [ratio,← exp_nat_mul,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)])) (by
      unfold unitCost; positivity)

#print axioms inv4_le
#print axioms ratio_ok
#print axioms imageCost_nn
#print axioms image_side
end SixBirdsBH.Replica.Gravitational.SoftClock
