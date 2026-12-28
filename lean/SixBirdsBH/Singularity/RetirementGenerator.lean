import SixBirdsBH.Singularity.RetirementUniform

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

include h
theorem slope_int (a : ℝ) (w : Clock) (u : ℝ) :
    IntegrableOn (fun x => share b a w u x*fbar p b x) (Ioi (0:ℝ)) := by
  refine h.fbar_integrable.mono'
    ((h.share_cont a w u).mul h.fbar_cont).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hh := h.fbar_nonneg _ hx.le
  have hd := share_range b a w u x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd.1 hh)]
  exact mul_le_of_le_one_left hh hd.2

theorem B_cont (a : ℝ) (w : Clock) (u : ℝ) : ContinuousOn (B p b a w u) (Ici 0) := by
  let g := fun x => share b a w u x*fbar p b x
  have hc : Continuous g := (h.share_cont a w u).mul h.fbar_cont
  have hi := slope_int h a w u
  let G := fun r => exp ((∫ s in 0..r, g s) - ∫ s in Ioi (0:ℝ), g s)
  have he : Continuous G := continuous_exp.comp
    ((intervalIntegral.continuous_primitive hc.intervalIntegrable 0).sub continuous_const)
  refine he.continuousOn.congr fun r hr => ?_
  have ht := setIntegral_union (Ioc_disjoint_Ioi_same (a:=(0:ℝ)) (b:=r))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hr))
  rw [Ioc_union_Ioi_eq_Ioi hr] at ht
  change exp (-(∫ x in Ioi r, g x)) = G r
  change (∫ x in Ioi 0, g x) = (∫ x in Ioc 0 r, g x)+(∫ x in Ioi r, g x) at ht
  dsimp only [G]
  rw [intervalIntegral.integral_of_le hr,ht]
  congr 1
  ring

include hw
theorem generator (a : ℝ) (u : ℝ) (hr : b ≤ r) (j : Core) :
    Tendsto (fun y => ∫ x in r..y, light j p b a w u x) atTop atTop ∧
    Tendsto (light j p b a w u) atTop (𝓝 1) ∧ Tendsto (rad j p b a w u) atTop (𝓝 1) := by
  have hl : EqOn (light j p b a w u) (B p b a w u) (Ici r) :=
    fun x hx => (tube_value a w u (hr.trans hx) j p).1
  have ht := eventually_ge_atTop r
  refine ⟨outgoing_exterior_affine_extent (lapseFloor:=floorB p b) (exp_pos _)
    (((B_cont h a w u).mono (Ici_subset_Ici.mpr (h.t.pos.le.trans hr))).congr hl) ?_,
    (h.lapse_end a w u).congr' (ht.mono fun _ hx => (hl hx).symm),
    (h.compact_end hw a u).congr' (ht.mono fun _ hx =>
      (tube_value a w u (hr.trans hx) j p).2.symm)⟩
  intro x hx
  rw [hl hx]
  exact (h.basic a hw u (h.t.pos.le.trans (hr.trans hx))).1
end Held

#print axioms Held.slope_int
#print axioms Held.B_cont
#print axioms Held.generator
end SixBirdsBH.Singularity.Retirement
