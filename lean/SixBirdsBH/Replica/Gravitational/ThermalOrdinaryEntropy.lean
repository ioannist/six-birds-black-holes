import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDiagonal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Extended von Neumann entropy in bits of a trace-class density in
its complete eigenbasis. The value may be infinite. -/
def entropy (p : ℕ → ℝ) :=
  ∑' i, ENNReal.ofReal ((-log (p i)/log 2)*p i)

theorem slope_log (hx : 0 < x) (hb : x ≤ 1/2+δ) :
    1-2*δ/log 2 ≤ -log x/log 2 := by
  have he := Real.log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [Real.log_mul (by norm_num) hx.ne'] at he
  field_simp
  linarith

theorem bit {p : ℕ → ℝ} (hn : ∀ i, 0 ≤ p i)
    (ht : ∑' i, ENNReal.ofReal (p i) = 1) (hh : ∀ i, p i ≤ 1/2+δ) :
    ENNReal.ofReal (1-2*δ/log 2) ≤ entropy p := by
  by_cases hv : 0 ≤ 1-2*δ/log 2
  · have he : ENNReal.ofReal (1-2*δ/log 2) = ∑' i,
        ENNReal.ofReal (1-2*δ/log 2) * ENNReal.ofReal (p i) := by
      rw [ENNReal.tsum_mul_left,ht,mul_one]
    rw [he]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [←ENNReal.ofReal_mul hv]
    apply ENNReal.ofReal_le_ofReal
    rcases (hn i).eq_or_lt with h|h
    · simp [←h]
    exact mul_le_mul_of_nonneg_right (slope_log h (hh i)) h.le
  rw [ENNReal.ofReal_of_nonpos (not_le.mp hv).le]
  exact zero_le _

theorem charge (hμ : 1 ≤ μ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |share μ*x + (1-share μ)*y - 1/2| ≤ |x-1/2| + (1-share μ)
      := by
  by_cases hm : 0 ≤ 1-share μ
  · have he := abs_add_le (x-1/2) ((1-share μ)*(y-x))
    rw [abs_mul,abs_of_nonneg hm] at he
    have hh := mul_le_of_le_one_right hm (show |y-x| ≤ 1 by rw [abs_le];constructor <;> linarith)
    rw [show share μ*x+(1-share μ)*y-1/2 = x-1/2+(1-share μ)*(y-x) by ring]
    exact he.trans (add_le_add le_rfl hh)
  exact False.elim (hm (sub_nonneg.mpr (share_unit hμ).2))

#print axioms entropy
#print axioms slope_log
#print axioms bit
#print axioms charge
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
