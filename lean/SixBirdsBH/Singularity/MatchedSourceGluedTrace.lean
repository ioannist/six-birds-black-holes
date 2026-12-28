import SixBirdsBH.Singularity.MatchedSourceGluedBudget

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

def remaining (p : Calendar) (w : Seed) (h : ℝ → ℝ) (v : ℝ) :=
  1-p.prim (fun t => w.U*p.H t+h t/16) v

def Point.mixed (h : ℝ → ℝ) (χ : ℝ) :=
  join w.M w.d (ρ^w.k) χ (remaining p w h) (p.prim p.H) (y.outer w)

/-- The chart quantities here precede the fixed-area sign test.
No field supplies a time derivative of either mass. -/
structure Frame (p : Calendar) (w : Seed) (ρ : ℝ) where
  q : Point p ρ
  B : ℝ → ℝ
  C : ℝ
  r : ℝ
  R : ℝ
  n : ℝ
  t : ℝ
  A : Form
  χ : ℝ
  rem : ℝ
  h : ℝ → ℝ
  clear : 0 < B ρ
  debit : (B ρ)⁻¹-1 ≤ w.L/(ρ*ρ^w.k)
  chi : χ ∈ Icc 0 1
  smooth : Continuous h
  active : 0 ≤ h q.v
  escape : 1/2 ≤ C
  ample : 16*w.c ≤ w.a
  remainder : |rem| ≤ w.L/ρ^4
  jet : HasDerivAt (fun x => Real.log (B x)) (w.a/(ρ^2*ρ^w.k)+χ*(-6*p.c q.v/ρ^3+rem)) ρ
  radial : r = C^2 * deriv (fun x => Real.log (B x)) ρ/(2*ρ) +
    2*deriv (q.mixed w h χ) q.v/(B ρ*ρ^2)
  ingoing : n = 2*deriv (fun x => Real.log (B x)) ρ/ρ
  angle : w.c*(1/(ρ^3*ρ^w.k)) ≤ t+R
  sym : Aᵀ = A

namespace Frame
variable {w} (f : Frame p w ρ) (j : Budget p w)

def trace (hr : j.R ≤ ρ) (M : ℝ) :
    Trace j.s f.B f.C (p.H f.q.v) (deriv (f.q.mixed w f.h f.χ) f.q.v)
      ρ f.r f.R f.n f.t M f.A := by
  obtain ⟨hu,hw,ho⟩ := j.uniform ρ hr f.q
  have hp := zero_lt_one.trans_le f.q.positive
  refine ⟨f.clear,?_,j.pulse _ f.q.date,f.χ,f.chi,w.M,w.d,
    w.U*p.H f.q.v+f.h f.q.v/16,remaining p w f.h,p.prim p.H,f.q.outer w,f.q.v,
    deriv (f.q.outer w) f.q.v,⟨w.U,f.h f.q.v,w.tail,f.active,j.scale,rfl⟩,
    ?_,p.primitive p.cont _,hu,hw,ho,?_,f.escape,p.c f.q.v,f.rem,w.a,
    (p.signs f.q.date.1).1,?_,?_,?_,f.radial,f.ingoing,?_,f.sym⟩
  · rw [j.exp]
    exact f.debit.trans (div_le_div_of_nonneg_right j.pay (by positivity))
  · have hh : Continuous (fun t => w.U*p.H t+f.h t/16) :=
      (continuous_const.mul p.cont).add (f.smooth.div_const 16)
    exact (p.primitive hh _).const_sub 1
  · rw [j.exp]; rfl
  · rw [j.share]; exact f.ample
  · exact f.remainder.trans (div_le_div_of_nonneg_right j.pay (by positivity))
  · rw [j.exp]; exact f.jet
  · rw [j.share,Size.W,j.exp]; exact f.angle
end Frame

end Calendar
end Weyl

#print axioms Weyl.Calendar.Frame.trace
end SixBirdsBH.Singularity.MatchedSource
