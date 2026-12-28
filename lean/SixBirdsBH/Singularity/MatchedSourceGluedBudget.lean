import SixBirdsBH.Singularity.MatchedSourceGluedPoint

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
variable {p} {ρ : ℝ} (y : Point p ρ) (w : Seed)
open Ingress Ingress.Size Sphere

def Point.outer (z : ℝ) :=
  let x := y.x z
  ρ/2*(1-
    ((1-2*stock w.M w.d w.k x/x)*(1-p.c z/x^2-2*p.d z/x^3)^2+
      2*lapse w.a w.k x*(p.a z/x+p.b z/x^2)*(1-p.c z/x^2-2*p.d z/x^3))/
      (1+p.c z/x^2+p.d z/x^3)^2)

structure Budget (p : Calendar) (w : Seed) where
  s : Size
  R : ℝ
  exp : s.k = w.k
  pay : w.L ≤ s.L
  scale : s.σ = w.U*w.d
  share : s.c = w.c
  coupling : s.κ = w.κ
  pulse : ∀ v ∈ p.clock, p.H v ∈ Icc 0 s.Q
  uniform : ∀ ρ ≥ R, ∀ y : Point p ρ,
    HasDerivAt (y.outer w) (deriv (y.outer w) y.v) y.v ∧
    (0 < p.H y.v → ∃ z e, s.ν ≤ z ∧ |e| ≤ s.L/ρ^2 ∧
      deriv (y.outer w) y.v = p.H y.v+z/ρ+e) ∧
    (p.H y.v = 0 → 0 ≤ deriv (y.outer w) y.v)

variable (p)
theorem price : Nonempty (Budget p w) := by
  obtain ⟨N,hn,ht⟩ := p.uniform w.bound
  obtain ⟨δ,hd,hm⟩ := p.minimum
  obtain ⟨L,hL,R,hR,hs⟩ := whole N p.hl hd
  have hp : 0 < N := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  let s : Size := ⟨w.k,w.c,w.κ,w.U*w.d,δ,max w.L L,N,w.slow.1,w.slow.2,
    w.share,w.coupling,mul_pos w.held w.tail,hd,lt_max_of_lt_right hL,hp⟩
  refine ⟨s,R,rfl,le_max_left _ _,rfl,rfl,rfl,?_,?_⟩
  · intro v hv
    exact ⟨p.sign v,(le_abs_self _).trans (ht v hv).2.2.2.2.1⟩
  · intro ρ hr y
    have hc := y.dates w hm
    exact hs s (le_max_right _ _) (y.motion w) (y.chart w hn ht) hr
      (fun _ => hc.1) hc.2 (y.outer w) (Eventually.of_forall fun _ => rfl)

end Calendar
end Weyl

#print axioms Weyl.Calendar.price
end SixBirdsBH.Singularity.MatchedSource
