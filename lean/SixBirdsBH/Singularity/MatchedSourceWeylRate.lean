import SixBirdsBH.Singularity.MatchedSourceWeylDerivatives

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Motion
variable (p : Motion)
theorem factor : HasDerivAt p.actual
    (p.H*p.E (p.x p.v)+p.ν*p.u + p.u^2*cost p.box) p.v := by
  have hc : p.C p.v = 1+p.u*(-2*p.m (p.x p.v)*p.Ω) := by
    rw [C,compactness,p.change]
    ring
  have hq : p.q p.v = 1+p.u^2*p.Q := by
    rw [q,ratio,p.change,Q]
    ring
  have he : p.E (p.x p.v) = 1+p.u*p.G := by
    rw [G]
    linear_combination -(p.E (p.x p.v)-1)*p.one
  have hz := separate (a:=p.a p.v) (b:=p.b p.v) (H:=p.H) (ν:=p.ν)
    (F:=p.F) (S:=p.S) (V:=p.V) (Y:=p.Y) p.one hc hq he p.gap
  exact (fixed p.seed_C p.ratio_deriv p.transport p.da p.db p.radial).congr_deriv hz

theorem raw {O : ℝ → ℝ} (h : ∀ᶠ z in 𝓝 p.v,
    O z = p.ρ/2*(1-
      ((1-2*p.m (p.x z)/p.x z)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3)^2+
      2*p.E (p.x z)*(p.a z/p.x z+p.b z/p.x z^2)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3))/
      (1+p.c z/p.x z^2+p.d z/p.x z^3)^2)) :
    HasDerivAt O (p.H*p.E (p.x p.v)+p.ν*p.u+p.u^2*cost p.box) p.v := by
  refine p.factor.congr_of_eventuallyEq ?_
  filter_upwards [h,p.held,p.move.continuousAt.eventually (lt_mem_nhds p.seed)]
    with z hz ht hx
  have hr : p.ρ = p.x z*(1+p.c z/p.x z^2+p.d z/p.x z^3) := by
    rw [← ht]
    field_simp
  exact hz.trans (chart (a:=p.a z) (b:=p.b z) (m:=p.m (p.x z)) (E:=p.E (p.x z))
    p.pos hx hr).2

end Motion
end Weyl

#print axioms Weyl.Motion.factor
#print axioms Weyl.Motion.raw
end SixBirdsBH.Singularity.MatchedSource
