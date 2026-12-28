import SixBirdsBH.Singularity.MatchedSourceRadialVariables

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
namespace Slice
variable (p : Slice)

def conformal (x : ℝ) := 1-p.C/x^2-p.D/x^3
def radial (x : ℝ) := 1+p.C/x^2+2*p.D/x^3
def pulled (a k x : ℝ) :=
  p.conformal x ^ 2 / (lapse a k x * p.radial x)

theorem factor : HasDerivAt p.conformal p.grow p.x := by
  have hx := p.valid
  have h := hasDerivAt_id' p.x
  refine ((((hasDerivAt_const _ p.C).div (h.pow 2) (pow_ne_zero _ hx.ne')).const_sub 1).sub
    ((hasDerivAt_const _ p.D).div (h.pow 3) (pow_ne_zero _ hx.ne'))).congr_deriv ?_
  unfold grow
  norm_num
  field_simp
  ring

theorem jacobian : HasDerivAt p.radial (-p.drop) p.x := by
  have hx := p.valid
  have h := hasDerivAt_id' p.x
  refine ((((hasDerivAt_const _ p.C).div (h.pow 2) (pow_ne_zero _ hx.ne')).const_add 1).add
    ((hasDerivAt_const _ (2*p.D)).div (h.pow 3) (pow_ne_zero _ hx.ne'))).congr_deriv ?_
  unfold drop
  norm_num
  field_simp
  ring

theorem inverse {X : ℝ → ℝ} (h : DifferentiableAt ℝ X p.r) (hx : X p.r = p.x)
    (ha : ∀ᶠ z in 𝓝 p.r, X z * p.conformal (X z) = z) :
    HasDerivAt X p.j p.r := by
  have hc : HasDerivAt p.conformal p.grow (X p.r) := hx.symm ▸ p.factor
  have hd := (h.hasDerivAt.mul (hc.comp p.r h.hasDerivAt)).unique
    ((hasDerivAt_id' p.r).congr_of_eventuallyEq ha)
  have he : p.conformal p.x+p.x*p.grow = p.J := by
    have := p.valid
    unfold conformal grow J
    field_simp
    ring
  rw [Function.comp_apply,hx] at hd
  refine h.hasDerivAt.congr_deriv ?_
  have hj : 0 < p.J := zero_lt_one.trans_le p.jac
  rw [j,← one_div,eq_div_iff hj.ne',← he]
  linarith

end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.factor
#print axioms Weyl.Radial.Slice.jacobian
#print axioms Weyl.Radial.Slice.inverse
end SixBirdsBH.Singularity.MatchedSource
