import SixBirdsBH.Singularity.MatchedSourceRadialSplice

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar
namespace Splice
variable {p : Calendar} {v : ℝ} (s : Splice p v)
variable {a k N r : ℝ}

theorem r_eq (hr : 4 ≤ r) : (s.part r).r = r := max_eq_right hr
theorem x_eq (hr : 4 ≤ r) : (s.part r).x = s.X r := congrArg s.X (max_eq_right hr)

theorem at_chart (hk : k ∈ Ioo (0:ℝ) 1) (hr : 4 < r) :
    HasDerivAt (fun z => Real.log ((s.part r).pulled a k (s.X z))) ((s.part r).slope a k) r := by
  have he : ∀ᶠ z in 𝓝 (s.part r).r, s.X z * (s.part r).conformal (s.X z) = z := by
    rw [s.r_eq hr.le]
    filter_upwards [lt_mem_nhds hr] with z hz
    exact (s.area z hz.le).symm
  have hj : 4 ≤ (s.part r).r := le_max_left _ _
  have hx : s.X (s.part r).r = (s.part r).x := rfl
  have hu := (s.part r).computed (a:=a) hk.1 (s.radial _ hj) hx he
  rwa [s.r_eq hr.le] at hu

theorem raw (hk : k ∈ Ioo (0:ℝ) 1) (hr : 4 < r) :
    s.f a k r = (1-s.χ r)*base a k r + s.χ r *
      deriv (fun z => Real.log ((s.part r).pulled a k (s.X z))) r := by
  rw [(s.at_chart hk hr).deriv,f,Slice.blend,s.r_eq hr.le,max_eq_right hr.le]

theorem cap (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) (hc : |p.c v| ≤ N)
    (hd : |p.d v| ≤ N) (x : ℝ) :
    s.f a k x ∈ Icc 0 (base (a+18*N) k (max 4 x)) :=
  (s.part x).envelope (s.bounds _ (le_max_left _ _)) ha hk
    ((neg_le_abs _).trans hc) ((neg_le_abs _).trans hd)

theorem paid (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) (hc : |p.c v| ≤ N)
    (hd : |p.d v| ≤ N) (hr : 4 ≤ r) :
    -logValue (s.f a k) r ∈ Icc 0 ((a+18*N)/(r*r^k)) ∧
    (B (s.f a k) r)⁻¹-1 ≤ Real.exp (a+18*N)*(a+18*N)/(r*r^k) := by
  have hn := (abs_nonneg _).trans hc
  refine currency hk.1 (by positivity) (s.cf a k)
    (fun x => (s.cap ha hk hc hd x).1) (fun x hx => ?_) hr
  simpa only [max_eq_right hx] using (s.cap ha hk hc hd x).2

theorem bill (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) (hc : |p.c v| ≤ N)
    (hd : |p.d v| ≤ N) (hr : 4 ≤ r) :
    |(s.part r).rem a k| ≤ fee a N/r^4 ∧
    HasDerivAt (fun x => Real.log (B (s.f a k) x))
      (a/(r^2*r^k)+s.χ r*(-6*p.c v/r^3+(s.part r).rem a k)) r := by
  have hh := (s.part r).error ha hk (N:=N) ((neg_le_abs _).trans hc) ((neg_le_abs _).trans hd)
  rw [s.r_eq hr] at hh
  refine ⟨hh,(logarithm (s.cf a k) r).congr_deriv ?_⟩
  rw [f,Slice.form,s.r_eq hr,max_eq_right hr,base,show (s.part r).C = -p.c v from rfl]
  ring

end Splice

end Radial
end Weyl

#print axioms Weyl.Radial.Splice.r_eq
#print axioms Weyl.Radial.Splice.x_eq
#print axioms Weyl.Radial.Splice.at_chart
#print axioms Weyl.Radial.Splice.raw
#print axioms Weyl.Radial.Splice.cap
#print axioms Weyl.Radial.Splice.paid
#print axioms Weyl.Radial.Splice.bill
end SixBirdsBH.Singularity.MatchedSource
