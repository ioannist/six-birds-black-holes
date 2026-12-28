import SixBirdsBH.Replica.Gravitational.JointRowHead

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


open Real
variable {c D J₀ J L d M B Ω : ℝ}

theorem price_power {r a : ℝ} (hd : 1 < D) (hn : 0 ≤ J₀) (h₀ : J₀ ≤ log D)
    (hj : 0 < J) (hr : J ≤ r)
    (h : log (log D) + log r + 2 * (log r * a) ≤ -log (log D)) :
    J₀ * J * (r^a)^2 ≤ exp (-log (log D)) := by
  have hp := hj.trans_le hr
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h₀ hr hj.le (log_pos hd).le)
    (sq_nonneg _)) ?_
  rw [Real.rpow_def_of_pos hp,←Real.exp_nat_mul,←exp_log (log_pos hd),
    ←exp_log hp,Real.log_exp,←exp_add,←exp_add]
  exact exp_le_exp.mpr (by simpa only [Real.log_exp,Nat.cast_ofNat] using h)

def diameter (L J D : ℝ) :=
  L * (J^((-2:ℝ)/3)+D^((-7:ℝ)/12))

theorem mesh_price (hd : 1 < D) (hn : 1 ≤ J₀) (h₀ : J₀ ≤ log D)
    (hj : 0 < J) (hr : J ≤ D) (hJ : 6*log (log D) ≤ log J)
    (hD : 12*log (log D) ≤ log D)
    (ha : 0 ≤ d) (hb : d ≤ diameter L J D) :
    J₀ * J * d^2 ≤ 4 * L^2 * exp (-log (log D)) := by
  have ht := le_trans zero_le_one hn
  have h₁ := price_power (a := (-2:ℝ)/3) hd ht h₀ hj le_rfl (by linarith)
  have h₂ := price_power (a := (-7:ℝ)/12) hd ht h₀ hj hr (by linarith)
  have hs : (J^((-2:ℝ)/3)+D^((-7:ℝ)/12))^2 ≤
      2*((J^((-2:ℝ)/3))^2 + (D^((-7:ℝ)/12))^2) := by
    nlinarith [sq_nonneg (J^((-2:ℝ)/3) - D^((-7:ℝ)/12))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 2) (by positivity : 0 ≤ J₀*J)).trans ?_
  rw [diameter,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg L))
    (mul_nonneg ht hj.le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg L)]

#print axioms price_power
#print axioms diameter
#print axioms mesh_price
end SixBirdsBH.Replica.Gravitational.Joint
