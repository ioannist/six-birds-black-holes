import SixBirdsBH.Singularity.FormationCapMargin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Profile
variable (s : Profile) {r : ℝ}
theorem jet (x : ℝ) : HasDerivAt s.shape
    (-(s.α*s.shape x*(2*x-ψ x)/(x^2+θ x))) x := by
  have hh : 0 < x^2 + θ x := zero_lt_one.trans_le (denom x)
  have he := ((hasDerivAt_pow 2 x).add (θ_deriv x)).rpow_const
    (p:=-s.α) (Or.inl hh.ne')
  refine he.congr_deriv ?_
  dsimp
  rw [Real.rpow_sub_one hh.ne',shape]
  norm_num
  <;> ring

theorem floor (hr : r ∈ window) : 1/36 ≤ s.shape r := by
  have hb := denom r
  have hl : 0 < r^2+θ r := zero_lt_one.trans_le hb
  have hv : r^2+θ r ≤ 6 := by nlinarith [hr.1,hr.2,(θ_bounds r).2]
  have hk : -(2:ℝ) ≤ -s.α := by unfold α; linarith [s.slow.2]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hb hk)
  rw [Real.rpow_neg hl.le,Real.rpow_two,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem strict_drop (hr : r ∈ window) : 1/216 ≤ -r*deriv s.shape r := by
  have hx : 1 ≤ r := by linarith [hr.1]
  have hh : 1 ≤ 2*r-ψ r := by linarith [(ψ_bounds r).2]
  have he : 1 ≤ s.α := by unfold α; linarith [s.slow.1]
  have hl : 0 < r^2+θ r := zero_lt_one.trans_le (denom r)
  have hv : r^2+θ r ≤ 6 := by nlinarith [hr.1,hr.2,(θ_bounds r).2]
  have hq := s.floor hr
  have h₁ : 1/36 ≤ s.α*s.shape r := hq.trans
    (le_mul_of_one_le_left (s.shape_bounds _).1.le he)
  have h₂ : 1/36 ≤ s.α*s.shape r*(2*r-ψ r) :=
    h₁.trans (le_mul_of_one_le_right (by linarith) hh)
  have h₃ : 1/216 ≤ s.α*s.shape r*(2*r-ψ r)/(r^2+θ r) :=
    (le_div_iff₀ hl).mpr (by linarith)
  rw [(s.jet r).deriv,neg_mul_neg]
  exact h₃.trans (le_mul_of_one_le_left (by linarith) hx)
end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.jet
#print axioms Plant.Source.Profile.floor
#print axioms Plant.Source.Profile.strict_drop
end SixBirdsBH.Singularity.Formation
