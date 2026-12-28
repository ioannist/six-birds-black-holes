import SixBirdsBH.Singularity.MatchedSourceRadialInverse

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
namespace Slice
variable (p : Slice)

theorem log_pull {a k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun z => Real.log (p.pulled a k z))
      (2*p.grow/p.ω + base a k p.x + p.drop*p.j) p.x := by
  have he : p.conformal p.x = p.ω := p.identity.symm
  have hx := p.valid
  have hp := p.op.1
  have hj : 0 < p.J := zero_lt_one.trans_le p.jac
  have hr : 0 < p.radial p.x := hj
  have h := (slow 0 0 a p.valid hk).2
  have hh : 0 < lapse a k p.x := Real.exp_pos _
  have hu : 0 < p.conformal p.x := he.symm ▸ hp
  have ht := ((p.factor.pow 2).div (h.mul p.jacobian) (mul_pos hh hr).ne').log
    (div_pos (pow_pos hu 2) (mul_pos hh hr)).ne'
  refine ht.congr_deriv ?_
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.div_apply,he,show p.radial p.x = p.J from rfl,
    Real.rpow_neg hx.le,j,base]
  norm_num
  field_simp
  ring

theorem computed {a k : ℝ} (hk : 0 < k) {X : ℝ → ℝ} (h : DifferentiableAt ℝ X p.r)
    (hx : X p.r = p.x) (ha : ∀ᶠ z in 𝓝 p.r, X z * p.conformal (X z) = z) :
    HasDerivAt (fun z => Real.log (p.pulled a k (X z))) (p.slope a k) p.r := by
  have hb : HasDerivAt (fun z => Real.log (p.pulled a k z))
      (2*p.grow/p.ω + base a k p.x + p.drop*p.j) (X p.r) := hx.symm ▸ p.log_pull hk
  exact hb.comp p.r (p.inverse h hx ha)

end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.log_pull
#print axioms Weyl.Radial.Slice.computed
end SixBirdsBH.Singularity.MatchedSource
