import SixBirdsBH.Singularity.FormationTimeRate
import SixBirdsBH.Singularity.FormationDeficit

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
structure Eligible {f : FrontData} {μ : ℝ} (e : Held f μ) (a d w : ℝ) : Prop where
  width : f.width w
  stock : f.legal w μ
  radius : 0 < a
  safe : 5*a ≤ μ*f.s.mass (1/4)
  trial : d ∈ Icc (0:ℝ) 1

namespace Eligible
variable {f : FrontData} {μ w a t r d c K : ℝ} {e : Held f μ} {u : ℝ → ℝ}
  (h : Eligible e a d w)
include h

theorem upper (ht : t ∈ Icc (f.S-4) (f.S+9)) (hr : r ∈ (e.plant a).tube) :
    (e.plant a).G d t r ≤ 1/2 := by
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let l := e.family a h.stock hu hv
  have he := (s.charges b l (g.front b l) h.radius h.trial ht hr).2.1
  have hp := sub_nonneg.mpr h.trial.2
  have ha := h.radius
  have hy := (s.profile (r/a) (div_nonneg hr.1 ha.le)).1
  have hc : 0 ≤ (e.plant a).core d r :=
    div_nonneg (mul_nonneg (mul_nonneg hp ha.le) hy) (by norm_num)
  have hn : (e.plant a).C d (t,r) ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (add_nonneg hc he)) hr.1)
  have hb := e.paid h.stock ht (e.tube hr)
  have hm := (mul_le_of_le_one_right (low_pos.le.trans hb.1) hn).trans hb.2.le
  exact div_le_div_of_nonneg_right hm (by norm_num)

theorem behind (ht : t ∈ Icc (f.S-4) (f.S+9)) (hh : (e.plant a).Hit c K d u)
    (ht' : dist t (f.S+8) ≤ 1/500) :
    u t ∈ Ioo (199/100:ℝ) (201/100) := by
  have hm : f.S+8 ∈ Icc (f.S-4) (f.S+9) := ⟨by linarith,by linarith⟩
  have ho : MonotoneOn (fun z => z/2-u z) (Icc (f.S-4) (f.S+9)) := by
    have hg (z : ℝ) (hz : z ∈ Icc (f.S-4) (f.S+9)) :=
      ((hasDerivAt_id' z).div_const 2).sub (hh.track.2.2.2 z hz).2
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' := interior_subset hz
    change 0 ≤ deriv ((fun y : ℝ => y/2)-u) z
    rw [(hg z hz').deriv]
    exact sub_nonneg.mpr (h.upper hz' (hh.track.atTube hz'))
  have hb := e.paid h.stock hm (e.tube (a:=a) (hh.track.atTube hm))
  have hl : low ≤ e.B (f.S+8,u (f.S+8)) := hb.1
  have hs : e.B (f.S+8,u (f.S+8)) < 1 := hb.2
  have hx : u (f.S+8) = 2*e.B (f.S+8,u (f.S+8)) := hh.matched
  unfold low at hl
  rw [Real.dist_eq,abs_le] at ht'
  change 199/100 < u t ∧ u t < 201/100
  rcases le_total t (f.S+8) with he|he
  · have hd : t/2-u t ≤ (f.S+8)/2-u (f.S+8) := ho ht hm he
    have hi := hh.track.2.2.1 ht hm he
    constructor <;> linarith [ht'.1]
  · have hd : (f.S+8)/2-u (f.S+8) ≤ t/2-u t := ho hm ht he
    have hi := hh.track.2.2.1 hm ht he
    constructor <;> linarith [ht'.2]
end Eligible

end Source
end Plant

#print axioms Plant.Source.Eligible.upper
#print axioms Plant.Source.Eligible.behind
end SixBirdsBH.Singularity.Formation
