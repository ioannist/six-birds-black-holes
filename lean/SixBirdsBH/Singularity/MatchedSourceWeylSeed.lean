import SixBirdsBH.Singularity.MatchedSourceWeylBound

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

def stock (M d k x : ℝ) := M-d*x^(-k)
def lapse (a k x : ℝ) := Real.exp (a/(1+k)*x^(-k-1))

theorem slow {x k : ℝ} (M d a : ℝ) (hx : 0 < x) (hk : 0 < k) :
    HasDerivAt (stock M d k) (k*d*x^(-k)*x⁻¹) x ∧
    HasDerivAt (lapse a k) (-(a*x^(-k))*(x⁻¹)^2*lapse a k x) x := by
  have hh := Real.hasDerivAt_rpow_const (x:=x) (p:=-k) (Or.inl hx.ne')
  have he := Real.hasDerivAt_rpow_const (x:=x) (p:=-k-1) (Or.inl hx.ne')
  constructor
  · refine ((hh.const_mul d).const_sub M).congr_deriv ?_
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  · have hl : 0 < 1+k := by positivity
    refine ((he.const_mul (a/(1+k))).exp).congr_deriv ?_
    unfold lapse
    rw [Real.rpow_sub hx (-k-1) 1,Real.rpow_sub hx (-k) 1,Real.rpow_one]
    field_simp
    ring

theorem seed_bounds {x k M d a N : ℝ} (hx : 1 ≤ x) (hk : 0 < k)
    (hd : 0 < d) (ha : 0 < a) (hm : |M|+d ≤ N) (hs : k*d ≤ N) (ht : a ≤ N) :
    |stock M d k x| ≤ N ∧ |k*d*x^(-k)| ≤ N ∧ |a*x^(-k)| ≤ N ∧
    ∃ t ∈ Icc 0 N, lapse a k x = Real.exp (t*x⁻¹) := by
  have hp := zero_lt_one.trans_le hx
  have hb : x^(-k) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hk.le)
  have he := Real.rpow_pos_of_pos hp (-k)
  refine ⟨?_,?_,?_,a/(1+k)*x^(-k),⟨by positivity,?_⟩,?_⟩
  · exact (abs_sub _ _).trans ((add_le_add le_rfl ((abs_of_pos (mul_pos hd he)).trans_le
      (mul_le_of_le_one_right hd.le hb))).trans hm)
  · rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hb).trans hs
  · rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right ha.le hb).trans ht
  · exact (mul_le_of_le_one_right (by positivity) hb).trans
      ((div_le_self ha.le (by linarith)).trans ht)
  · rw [lapse,Real.rpow_sub hp,Real.rpow_one]
    congr 1
    ring

end Weyl

#print axioms Weyl.slow
#print axioms Weyl.seed_bounds
end SixBirdsBH.Singularity.MatchedSource
