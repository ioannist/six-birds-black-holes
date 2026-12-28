import SixBirdsBH.Singularity.MatchedSourceRadialEscape

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar Ingress Sphere

def enlarge (w : Seed) (N : ℝ) : Seed where
  k := w.k
  M := w.M
  d := w.d
  a := w.a
  U := w.U
  c := min w.c (w.a/16)
  κ := w.κ
  L := max w.L (max (fee w.a N) (Real.exp (w.a+18*N)*(w.a+18*N)))
  slow := w.slow
  tail := w.tail
  lapse := w.lapse
  held := w.held
  share := lt_min w.share (div_pos w.lapse (by norm_num))
  coupling := w.coupling
  price := lt_max_of_lt_left w.price

structure Native (p : Calendar) (w : Seed) (ρ : ℝ) where
  q : Point p ρ
  s : Splice p q.v
  match_chart : s.X ρ = q.x q.v
  R : ℝ
  t : ℝ
  A : Form
  angle : w.c*(1/(ρ^3*ρ^w.k)) ≤ t+R
  sym : Aᵀ = A

namespace Native
variable {p : Calendar} {w : Seed} {ρ N : ℝ} (f : Native p w ρ)

def lapse := B (f.s.f w.a w.k)
def mixed (h : ℝ → ℝ) := f.q.mixed w h (f.s.χ ρ)
def C (h : ℝ → ℝ) := 1-2*f.mixed h f.q.v/ρ
def r (h : ℝ → ℝ) := f.C h ^ 2 * deriv (fun x => Real.log (f.lapse x)) ρ/(2*ρ)
  + 2*deriv (f.mixed h) f.q.v/(f.lapse ρ*ρ^2)
def n := 2*deriv (fun x => Real.log (f.lapse x)) ρ/ρ

def frame (hr : 4 ≤ ρ) (ht : Dominates p N) (h : ℝ → ℝ)
    (hh : Continuous h) (ha : ∀ t, 0 ≤ h t) (he : 1/2 ≤ f.C h) :
    Frame p (enlarge w N) ρ := by
  have hc := (ht _ f.q.date).2.1
  have hd := (ht _ f.q.date).2.2.2.1
  have hu := (f.s.bill w.lapse w.slow hc hd hr).1
  have hj := (f.s.bill w.lapse w.slow hc hd hr).2
  have hb := (f.s.paid w.lapse w.slow hc hd hr).2
  have hp : 0 < ρ := by linarith
  refine ⟨f.q,f.lapse,f.C h,f.r h,f.R,f.n,f.t,f.A,f.s.χ ρ,
    (f.s.part ρ).rem w.a w.k,h,Real.exp_pos _,?_,f.s.bounds _ hr,hh,ha _,he,?_,?_,
    hj,rfl,rfl,?_,f.sym⟩
  · exact hb.trans (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  · change 16*min w.c (w.a/16) ≤ w.a
    linarith only [min_le_right w.c (w.a/16)]
  · exact hu.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · exact (mul_le_mul_of_nonneg_right (min_le_left w.c (w.a/16))
      (show 0 ≤ 1/(ρ^3*ρ^w.k) by positivity)).trans f.angle

end Native

end Radial
end Weyl

#print axioms Weyl.Radial.enlarge
#print axioms Weyl.Radial.Native.frame
end SixBirdsBH.Singularity.MatchedSource
