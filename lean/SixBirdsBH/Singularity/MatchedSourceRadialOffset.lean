import SixBirdsBH.Singularity.MatchedSourceRadialCutoff
import SixBirdsBH.Singularity.MatchedSourceRadialSite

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

theorem constant {a k r b : ℝ} (hk : 0 < k) (hr : 4 ≤ r) (hb : r ≤ b)
    (hz : ∀ x ∈ Icc r b, s.χ x = 0) : offset s a k r = offset s a k b := by
  let G := fun x => offset s a k x
  have hd (x : ℝ) (hx : x ∈ Icc r b) : HasDerivAt G 0 x := by
    have hu := hr.trans hx.1
    have he := ((walk_d (s.cf a k) x).sub_const (⨆ t, walk (s.f a k) t)).add
      (primitive a hk (show 0 < x by linarith))
    refine he.congr_deriv ?_
    rw [f,Slice.blend,s.r_eq hu,max_eq_right hu,hz x hx]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=r) (b:=b) (f:=G) (f':=fun _ => 0)
    (by rw [uIcc_of_le hb]; exact hd) intervalIntegrable_const
  simp [G] at hh
  linarith

theorem inner_lapse {a k r b Λ : ℝ} (hk : 0 < k) (hr : 4 ≤ r) (hb : r ≤ b)
    (hl : 1 < Λ) (hs : s.χ = switch b Λ) :
    B (s.f a k) r = Real.exp (offset s a k b) / lapse a k r := by
  have he := s.constant (a:=a) hk hr hb (fun x hx => by
    rw [hs]; exact switch_zero (by linarith) hl hx.2)
  rw [← he,B,offset,lapse,integral,show -(1+k) = -k-1 by ring,Real.exp_add,
    mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

end Splice

end Radial
end Weyl

#print axioms Weyl.Radial.Splice.constant
#print axioms Weyl.Radial.Splice.inner_lapse
end SixBirdsBH.Singularity.MatchedSource
