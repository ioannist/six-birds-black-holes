import SixBirdsBH.Replica.Gravitational.JointRowMesh

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


open Real
variable {c D J₀ J L d M B Ω : ℝ}

theorem head_one (h : 1 ≤ J₀) : 1 ≤ head c D J₀ :=
  one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

theorem head_half (hc : 0 < c) (hd : 1 < D) (hn : 1 ≤ J₀) (h₀ : J₀ ≤ log D)
    (hy : 1 ≤ log (log D)) (hh : 48*c ≤ log (log D))
    (hD : 12*log (log D) ≤ log D) :
    head c D J₀ ≤ D / 2 := by
  let y := log (log D)
  have he : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have ht : 0 < log 2 := log_pos (by norm_num)
  have ht' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := log_pos hd
  have hj : 0 < J₀ := lt_of_lt_of_le zero_lt_one hn
  have h₁ : c * (12 * log D / y) ≤ log D / 4 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ he).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh hp.le,
      show y = log (log D) from rfl,show y * log D = log (log D) * log D from rfl]
  have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 12 * log D / y)).le hc.le
  let r := c * (⌈12 * log D / y⌉₊ : ℝ)
  have h₃ := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by unfold r; positivity : 0 ≤ r/log 2)).le ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h₃
  have hp' : 0 < head c D J₀ := lt_of_lt_of_le zero_lt_one (head_one hn)
  apply (log_le_log_iff hp' (by positivity)).mp
  rw [head,log_mul hj.ne' (by positivity),log_pow,log_div (by positivity) (by norm_num)]
  have hk := log_le_log hj h₀
  unfold r y at *
  linarith

#print axioms head_one
#print axioms head_half
end SixBirdsBH.Replica.Gravitational.Joint
