import SixBirdsBH.Singularity.FormationActualSpeed

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def clip (p : Plant) (d : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  max 0 (min 1 (Chart.along p d u t))

theorem clip_bound (p : Plant) (d : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    clip p d u t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

namespace Held
variable {f : FrontData} {μ w a t r d : ℝ} (e : Held f μ)
def exponent (a d : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  e.base (u (f.S+8)) + ∫ z in (f.S+8)..t, clip (e.plant a) d u z
def central (a d : ℝ) (u : ℝ → ℝ) (t : ℝ) := Real.exp (e.exponent a d u t)

theorem initial (a d : ℝ) (u : ℝ → ℝ) :
    e.central a d u (f.S+8) = (e.B (f.S+8,u (f.S+8)))^2 := by
  simp only [central,exponent,intervalIntegral.integral_same,add_zero,e.init]

theorem variation (a d : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    |e.exponent a d u t-e.base (u (f.S+8))| ≤ dist t (f.S+8) := by
  rw [exponent,add_sub_cancel_left,Real.dist_eq]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=clip (e.plant a) d u) (a:=f.S+8) (b:=t) (C:=1) (by
      intro z _
      have hz := clip_bound (e.plant a) d u z
      rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2)
  simpa only [Real.norm_eq_abs,one_mul] using hh

end Held

namespace Eligible
variable {f : FrontData} {μ w a t r d c K : ℝ} {e : Held f μ} {u : ℝ → ℝ}
  (h : Eligible e a d w)
include h
theorem clip_eq (hh : (e.plant a).Hit c K d u)
    (ht : dist t (f.S+8) ≤ 1/500) :
    clip (e.plant a) d u t = e.B (t,u t)*(e.plant a).C d (t,u t)/u t := by
  have ht' : t ∈ Icc (f.S-4) (f.S+9) := by
    rw [Real.dist_eq,abs_le] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hx := h.behind ht' hh ht
  have hr : u t ∈ window := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let l := e.family a h.stock hu hv
  have hp := (collar s b l (g.front b l) h.radius h.trial ht' hr).2
  have he := h.upper ht' (hh.track.atTube ht')
  have hz : 1 ≤ u t := by linarith [hx.1]
  have hn := zero_lt_one.trans_le hz
  have ha : e.B (t,u t)*(e.plant a).C d (t,u t)/u t ∈ Icc (0:ℝ) 1 := by
    change 0 < e.B (t,u t)*(e.plant a).C d (t,u t)/2 at hp
    change e.B (t,u t)*(e.plant a).C d (t,u t)/2 ≤ 1/2 at he
    exact ⟨div_nonneg (by linarith) hn.le,(div_le_iff₀ hn).mpr (by linarith)⟩
  unfold clip Chart.along
  rw [max_eq_left hz,show (e.plant a).B = e.B from rfl,min_eq_right ha.2,max_eq_right ha.1]
end Eligible

end Source
end Plant

#print axioms Plant.Source.clip_bound
#print axioms Plant.Source.Held.initial
#print axioms Plant.Source.Held.variation
#print axioms Plant.Source.Eligible.clip_eq
end SixBirdsBH.Singularity.Formation
