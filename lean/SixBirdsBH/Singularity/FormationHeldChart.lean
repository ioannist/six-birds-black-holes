import SixBirdsBH.Singularity.FormationJointJets

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)
open Regular

theorem regular_B : Regular (fun _ t r => e.B (t,r)) := by
  have hh : Continuous (joint (fun _ t r => e.B (t,r))) :=
    e.continuous_B.comp continuous_snd
  refine ⟨hh,fun _ t r => e.B (t,r)*(e.ζ*μ*(r*f.s.shape r)),?_,
    fun _ t r => e.derivative_B t r⟩
  exact hh.mul (continuous_const.mul
    (continuous_snd.snd.mul (f.s.shape_cont.comp continuous_snd.snd)))

theorem regular_C (ha : 0 < a) : Regular (fun d t r => (e.plant a).C d (t,r)) := by
  let p := e.plant a
  have hm : Regular (fun d _ _ => p.removed d) :=
    by
      have hh := (((Regular.const 1).sub parameter).mul (Regular.const a) |>.mul
        (Regular.const p.total) |>.mul (Regular.const (2:ℝ)⁻¹))
      exact hh
  have hs := ((Regular.const 1).sub parameter).mul (radius (scaled_diff f.s.L f.s.large a ha))
  have hd := (Regular.const μ).mul (radius f.s.axial_diff)
  have he := (advance e.time).mul (hd.sub (hm.mul (radius cut_diff)))
  have ht := ((advance f.H.cont).add (((Regular.const 1).sub (advance e.time)).mul
    ((Regular.const (μ*f.s.amount)).sub hm))).mul (radius two_diff)
  have hh := (Regular.const 1).sub (hs.add ((Regular.const 2).mul (he.add ht)))
  convert hh using 1
  funext d t r
  simp only [p,C,M,core,regular,plant,Profile.axial,div_eq_mul_inv]
  ring

theorem chart (ha : 0 < a) : Nonempty (Chart (e.plant a)) := by
  have hc := e.regular_C ha
  have hg : Regular (e.plant a).G := by
    have hu := (e.regular_B.mul hc).mul (Regular.const (2:ℝ)⁻¹)
    exact hu
  obtain ⟨g,hr,hd⟩ := hg.2
  exact ⟨e.continuous_B,fun d =>
    hc.1.comp (continuous_const.prodMk continuous_id'),g,hr,hd⟩
end Held

end Source
end Plant

#print axioms Plant.Source.Held.regular_B
#print axioms Plant.Source.Held.regular_C
#print axioms Plant.Source.Held.chart
end SixBirdsBH.Singularity.Formation
