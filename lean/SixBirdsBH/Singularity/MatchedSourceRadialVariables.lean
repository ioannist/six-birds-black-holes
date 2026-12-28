import SixBirdsBH.Singularity.MatchedSourceGluedInstallation

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
/-- C and D are the negatives of the two Weyl coefficients. -/
structure Slice where
  r : ℝ
  x : ℝ
  C : ℝ
  D : ℝ
  large : 1 ≤ r
  valid : 0 < x
  c : 0 ≤ C
  d : 0 ≤ D
  area : r = x*(1-C/x^2-D/x^3)

def base (a k r : ℝ) := a/(r^2*r^k)

namespace Slice
variable (p : Slice)
def ω := p.r/p.x
def J := 1+p.C/p.x^2+2*p.D/p.x^3
def j := p.J⁻¹
def grow := 2*p.C/p.x^3+3*p.D/p.x^4
def drop := 2*p.C/p.x^3+6*p.D/p.x^4
def slope (a k : ℝ) := (2*p.grow/p.ω + base a k p.x + p.drop*p.j)*p.j

theorem pos : 0 < p.r := zero_lt_one.trans_le p.large
theorem identity : p.ω = 1-p.C/p.x^2-p.D/p.x^3 := by
  rw [ω,p.area,mul_div_cancel_left₀ _ p.valid.ne']

theorem jac : 1 ≤ p.J := by
  have := p.valid
  have := p.c
  have := p.d
  unfold J
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem op : p.ω ∈ Ioc (0:ℝ) 1 := by
  have := p.valid
  have := p.c
  have := p.d
  refine ⟨div_pos p.pos p.valid,?_⟩
  rw [p.identity]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem jp : p.j ∈ Ioc (0:ℝ) 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le p.jac),inv_le_one_of_one_le₀ p.jac⟩

theorem order : p.r ≤ p.x := (div_le_one p.valid).mp p.op.2

theorem shift {N : ℝ} (hc : p.C ≤ N) (hd : p.D ≤ N) :
    1-p.ω ≤ 2*N/p.r^2 ∧ 1-p.j ≤ 3*N/p.r^2 := by
  have hr := p.pos
  have hx := p.valid
  have he := p.large.trans p.order
  have hl := pow_le_pow_left₀ hr.le p.order 2
  have hu : p.r^2 ≤ p.x^3 := hl.trans (pow_le_pow_right₀ he (by decide))
  have h₁ : p.C/p.x^2 ≤ N/p.r^2 := (div_le_div_of_nonneg_right hc (by positivity)).trans
    (div_le_div_of_nonneg_left (p.c.trans hc) (by positivity) hl)
  have h₂ : p.D/p.x^3 ≤ N/p.r^2 := (div_le_div_of_nonneg_right hd (by positivity)).trans
    (div_le_div_of_nonneg_left (p.d.trans hd) (by positivity) hu)
  constructor
  · rw [p.identity,mul_div_assoc]; linarith only [h₁,h₂]
  · have hh : 1-p.j ≤ p.J-1 := by
      have ht : 0 < p.J := zero_lt_one.trans_le p.jac
      unfold j
      field_simp
      nlinarith [sq_nonneg (p.J-1)]
    refine hh.trans ?_
    unfold J
    rw [mul_div_assoc,mul_div_assoc]; linarith only [h₁,h₂]

end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.pos
#print axioms Weyl.Radial.Slice.identity
#print axioms Weyl.Radial.Slice.jac
#print axioms Weyl.Radial.Slice.op
#print axioms Weyl.Radial.Slice.jp
#print axioms Weyl.Radial.Slice.order
#print axioms Weyl.Radial.Slice.shift
end SixBirdsBH.Singularity.MatchedSource
