import SixBirdsBH.Replica.Gravitational.SoftClockGamma

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

def cn (b : ℝ) (n : ℕ) := 8 * ‖Complex.Gamma (gammaRay (frequency b n))‖^2 / (3*b)
def alpha (b : ℝ) (n : ℕ) := (if n=0 then 2 else 4) * b * (cn b n)^2
def cCost (a B : ℝ) := 8 * (1+B/π)^2 / (3*a)
def alphaCost (a B : ℝ) := 4 * B * (cCost a B)^2

variable {a b B : ℝ}

theorem alpha_meas {W : Type*} [MeasurableSpace W] {r : W → ℝ} {n : W → ℕ}
    (hb : Measurable r) (hn : Measurable n) :
    Measurable (fun x => alpha (r x) (n x)) := by
  have hf : Measurable (fun x => frequency (r x) (n x)) := by unfold frequency; fun_prop
  have hg := gamma_continuous.measurable.comp hf
  have hc : Measurable (fun x => cn (r x) (n x)) :=
    (measurable_const.mul (hg.norm.pow_const 2)).div (hb.const_mul 3)
  exact ((Measurable.ite (measurableSet_eq_fun hn measurable_const)
    measurable_const measurable_const).mul hb).mul (hc.pow_const 2)

theorem c_price (ha : 0 < a) (hb : a ≤ b) (hB : b ≤ B) (n : ℕ) :
    cn b n ≤ cCost a B / (n+1:ℝ)^2 := by
  have ht := gamma_frequency (ha.trans_le hb) hB n
  have hm := div_le_div_of_nonneg_left (show 0 ≤ 8 *
      ‖Complex.Gamma (gammaRay (frequency b n))‖^2 by positivity)
      (by positivity : 0 < 3*a) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3))
  refine hm.trans ?_
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ 3*a)
  refine hi.trans_eq ?_
  unfold cCost
  rw [div_pow]
  ring

theorem alpha_price (ha : 0 < a) (hb : a ≤ b) (hB : b ≤ B) (n : ℕ) :
    0 ≤ alpha b n ∧ alpha b n ≤ alphaCost a B / (n+1:ℝ)^4 := by
  have hp := ha.trans_le hb
  have ht : 0 ≤ cn b n := by unfold cn; positivity
  have hh : (if n = 0 then 2 else 4 : ℝ) ≤ 4 := by split <;> norm_num
  have hh' : (0:ℝ) ≤ if n = 0 then 2 else 4 := by split <;> norm_num
  refine ⟨mul_nonneg (mul_nonneg hh' hp.le) (sq_nonneg _),?_⟩
  have he := mul_le_mul hh hB hp.le (by norm_num)
  refine (mul_le_mul he (pow_le_pow_left₀ ht (c_price ha hb hB n) 2)
    (sq_nonneg _) (mul_nonneg (by norm_num) (hp.le.trans hB))).trans_eq ?_
  rw [div_pow, ← pow_mul]
  unfold alphaCost
  ring

#print axioms alpha_meas
#print axioms c_price
#print axioms alpha_price
end SixBirdsBH.Replica.Gravitational.SoftClock
