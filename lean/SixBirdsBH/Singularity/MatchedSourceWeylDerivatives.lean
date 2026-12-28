import SixBirdsBH.Singularity.MatchedSourceWeylMotion

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Motion
variable (p : Motion)

theorem inv_motion {w : ℝ} (h : HasDerivAt p.x w p.v) :
    HasDerivAt p.y (-w*(p.y p.v)^2) p.v := by
  refine (h.inv p.seed.ne').congr_deriv ?_
  unfold y
  ring

theorem motion : HasDerivAt p.x (p.u*p.X) p.v := by
  have hx := p.move.hasDerivAt
  have hy := p.inv_motion hx
  have h := (hx.add (p.dc.mul hy)).add (p.dd.mul (hy.pow 2))
  have hi : p.x+p.c*p.y+p.d*p.y^2 =ᶠ[𝓝 p.v] (fun _ => p.ρ) := p.held
  have hz := (h.congr_of_eventuallyEq hi.symm).unique (hasDerivAt_const _ _)
  have he : deriv p.x p.v*p.J = -(p.a p.v*p.y p.v + p.b p.v*(p.y p.v)^2) := by
    unfold J
    norm_num [Pi.pow_apply] at hz
    linarith only [hz]
  refine hx.congr_deriv ?_
  apply mul_right_cancel₀ (lt_of_lt_of_le zero_lt_one p.lower).ne'
  rw [he,p.change,X,mul_assoc p.u,mul_assoc,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one p.lower).ne']
  ring

theorem radial : HasDerivAt p.y (p.u^3*p.Y) p.v := by
  refine (p.inv_motion p.motion).congr_deriv ?_
  rw [p.change,Y]
  ring

theorem transport : HasDerivAt (fun z => p.E (p.x z)) (p.u^2*p.V) p.v := by
  refine (p.lapse.comp p.v p.motion).congr_deriv ?_
  change -p.D*(p.y p.v)^2*p.E (p.x p.v)*(p.u*p.X) = _
  rw [p.change,V]
  ring

theorem seed_C : HasDerivAt p.C (p.u^3*p.F) p.v := by
  have h := p.mass.comp p.v p.motion
  refine ((((h.const_mul 2).mul p.radial).const_sub 1)).congr_deriv ?_
  simp only [Function.comp_apply]
  change -(2*(p.A*p.y p.v*(p.u*p.X))*p.y p.v+2*p.m (p.x p.v)*(p.u^3*p.Y)) = _
  rw [p.change,F]
  ring

theorem ratio_deriv :
    HasDerivAt p.q (p.u^2*(-2*p.a p.v+p.u*p.S)) p.v := by
  have h := ((p.dc.const_mul 2).mul p.radial).add ((p.dd.const_mul 3).mul (p.radial.pow 2))
  refine ((h.const_mul p.u).const_sub 1).congr_deriv ?_
  norm_num
  have hz := p.gap
  rw [p.change] at hz
  rw [p.change,S]
  linear_combination -2*p.a p.v*p.u*hz

end Motion
end Weyl

#print axioms Weyl.Motion.inv_motion
#print axioms Weyl.Motion.motion
#print axioms Weyl.Motion.radial
#print axioms Weyl.Motion.transport
#print axioms Weyl.Motion.seed_C
#print axioms Weyl.Motion.ratio_deriv
end SixBirdsBH.Singularity.MatchedSource
