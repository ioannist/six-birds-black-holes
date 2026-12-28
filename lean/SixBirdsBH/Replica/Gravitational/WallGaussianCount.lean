import SixBirdsBH.Replica.Gravitational.WallGaussianOne

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint
variable {c L M B Ω S : ℝ} {T : Type*} {l : Filter T} {A J d K : T → ℝ}
variable (sch : Schedule l c L A J d K)

variable {D J₀ : ℝ}

theorem log_cell_count (hc : 0 < c) (hd : 1 < D) (hn : 1 ≤ J₀) (h₀ : J₀ ≤ log D)
    (hy : 1 ≤ log (log D)) (hh : 48*c ≤ log (log D))
    (hD : 12*log (log D) ≤ log D) :
    log (J₀ * Joint.head c D J₀) ≤ log D * (3/4) := by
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
  have hp' : 0 < Joint.head c D J₀ := lt_of_lt_of_le zero_lt_one (head_one hn)
  rw [log_mul hj.ne' hp'.ne',Joint.head,log_mul hj.ne' (by positivity),log_pow]
  have hk := log_le_log hj h₀
  unfold r y at *
  linarith

def radiusPair (x S : ℝ) := x^(1/8:ℝ) / x * S

theorem radiusPair_eq (hd : 0 < D) (S : ℝ) :
    radiusPair D S = exp (-(log D * (7/8))) * S := by
  rw [radiusPair,Real.rpow_def_of_pos hd,div_eq_mul_inv,show D⁻¹ = exp (-log D) by rw [Real.exp_neg,exp_log hd],
    ←exp_add]
  congr 2
  ring

include sch in
theorem count_bound :
    ∀ᶠ i in l, 1 ≤ K i ∧ log (K i) ≤ log (A i) * (3/4) := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp sch.dimension)
  filter_upwards [sch.upper,sch.stage,sch.count,grows sch.dimension sch.positive,
    ht.eventually (eventually_ge_atTop (48*c))] with i hi hj hk hh hy
  refine ⟨hi.1,?_⟩
  rw [hk]
  exact log_cell_count sch.positive hh.1 hj.1 hj.2 hh.2.1 hy hh.2.2.2

#print axioms log_cell_count
#print axioms radiusPair
#print axioms radiusPair_eq
#print axioms count_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
