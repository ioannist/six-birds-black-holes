import SixBirdsBH.Singularity.RetirementVelocity

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

theorem tail_limit {g : ℝ → ℝ} {d : ℝ} (hi : IntegrableOn g (Ioi d)) :
    Tendsto (fun r => ∫ s in Ioi r, g s) atTop (𝓝 0) := by
  have he : (⋃ r : ℝ, Ioc d r) = Ioi d := by
    ext x
    simp only [mem_iUnion,mem_Ioc,mem_Ioi]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨x,h,le_rfl⟩⟩
  have ht := tendsto_setIntegral_of_monotone
    (μ:=volume) (s:=fun r : ℝ => Ioc d r) (fun _ => measurableSet_Ioc)
    (fun _ _ h => Ioc_subset_Ioc_right h) (he ▸ hi)
  rw [he] at ht
  have hx := ht.const_sub (∫ x in Ioi d, g x)
  rw [sub_self] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop d] with r hr
  have hh := setIntegral_union (Ioc_disjoint_Ioi_same (a:=d) (b:=r))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hr))
  rw [Ioc_union_Ioi_eq_Ioi hr] at hh
  rw [hh,add_sub_cancel_left]

include h
theorem lapse_match (a : ℝ) (w : Clock) (u : ℝ) (hr : 3*b/4 ≤ r) :
    B p b a w u r =
      exp (-(∫ x in Ioi r, sat (w.q u*retirementRadialWeight b a cut x)*p.slope x)) := by
  have he : EqOn (fun x => share b a w u x * fbar p b x)
      (fun x => sat (w.q u*retirementRadialWeight b a cut x)*p.slope x) (Ioi r) := by
    intro x hx
    dsimp only [share,W]
    rw [h.fbar_outer (hr.trans hx.le)]
  rw [B,fractionalEscapeLapse,setIntegral_congr_fun measurableSet_Ioi he]

theorem lapse_end (a : ℝ) (w : Clock) (u : ℝ) :
    Tendsto (B p b a w u) atTop (𝓝 1) := by
  have hi : IntegrableOn (fun x => share b a w u x*fbar p b x) (Ioi (0:ℝ)) := by
    refine h.fbar_integrable.mono'
      ((h.share_cont a w u).mul h.fbar_cont).measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hh := h.fbar_nonneg _ hx.le
    have hs := share_range b a w u x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.1 hh)]
    exact mul_le_of_le_one_left hh hs.2
  have he := (tail_limit hi).neg.rexp
  rw [neg_zero,exp_zero] at he
  exact he

include hw in
theorem compact_end (a : ℝ) (u : ℝ) :
    Tendsto (C p b a w u) atTop (𝓝 1) := by
  have hy : Tendsto (fun r => 2*(2*p.μ)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (fun r => 2*enclosed p b a w u r/r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact div_nonneg (mul_nonneg (by norm_num) (h.weak_mass a hw u hx).1) hx
    filter_upwards [eventually_ge_atTop b] with x hx
    have hn := h.t.pos.le.trans hx
    have hi := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hn
      (fun y => (h.hold_bounds a w u y).1)
    have hh := intervalIntegral.integral_mono_on (μ:=volume) hn
      (h.hold_int a w u x) (h.finite_density x) (fun y _ => (h.hold_bounds a w u y).2)
    have hm : enclosed p b a w u x ≤ mbar p b x :=
      (mul_le_of_le_one_left hi (last_level hw)).trans hh
    rw [h.mass_outside (show b/2 ≤ x by linarith)] at hm
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm.trans (h.t.value _ hx).2.le) (by norm_num)) hn
  simpa only [sub_zero] using he.const_sub 1
end Wide

#print axioms Wide.tail_limit
#print axioms Wide.lapse_match
#print axioms Wide.lapse_end
#print axioms Wide.compact_end
end SixBirdsBH.Singularity.Retirement
