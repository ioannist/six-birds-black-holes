import SixBirdsBH.Singularity.RetirementBondi

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Tube
variable {p : Frozen} {b : ℝ} (t : Tube p b)
include t
theorem integrable : IntegrableOn p.density (Ioi b) := by
  have he := (integrableOn_Ioi_rpow_of_lt (by linarith [p.small.1] : -1-p.k < -1)
    t.pos).const_mul (2*p.d*p.k)
  refine he.mono' p.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (t.tail _ hr).1]
  exact (t.tail _ hr).2

theorem measure {r : ℝ} (hr : b ≤ r) :
    (∫ x in Ioc b r, p.density x) = p.mass r-p.mass b := by
  rw [← intervalIntegral.integral_of_le hr]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hr]
    exact fun x hx => t.jet _ hx.1
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact t.integrable.mono_set (fun _ hx => hx.1)
end Tube

namespace Readout
variable {p : Frozen} {b a M : ℝ} {w : Clock} (t : Tube p b)
  (ha : 0 < a) (hak : a < p.k) (hw : w.Fits)

theorem weight (hb : 0 < b) (ha : 0 < a) {r : ℝ} (hr : b ≤ r) :
    1 ≤ retirementRadialWeight b a cut r := by
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg ha.le (intervalIntegral.integral_nonneg_of_forall hr
    (fun x => div_nonneg (cut_range _).1 (hb.le.trans (le_max_left _ _))))

theorem flat (hb : 0 < b) (a : ℝ) {r : ℝ} (hr : r ≤ 2*b) :
    retirementRadialWeight b a cut r = 1 := by
  have he : EqOn (fun s => cut (s/b)/max b s) (fun _ => 0) (uIcc b r) := by
    intro x hx
    have hh : x ≤ 2*b := hx.2.trans (max_le (by linarith) hr)
    simp [low ((div_le_iff₀ hb).mpr hh)]
  rw [retirementRadialWeight,intervalIntegral.integral_congr he]
  simp

include t ha in
theorem early_mass {r u : ℝ} (hu : u ≤ w.u₁) (hr : b ≤ r) :
    enclosed p b a w u r = w.lam u*p.mass r := by
  have he : EqOn (fun x => sat (w.q u*retirementRadialWeight b a cut x)*p.density x)
      p.density (Ioc b r) := by
    intro x hx
    dsimp only
    rw [w.hold hu,one_mul,right (weight t.pos ha hx.1.le),one_mul]
  rw [enclosed,fractionalEnclosedMass,setIntegral_congr_fun measurableSet_Ioc he,
    w.hold hu,right le_rfl,one_mul,t.measure hr]
  ring

include t ha hak in
theorem before {u : ℝ} (hu : u ≤ w.u₁) :
    bondi p b a w u = w.lam u*p.μ := by
  refine tendsto_nhds_unique (at_infinity t ha hak w u)
    ((p.mass_jet.value.const_mul (w.lam u)).congr' ?_)
  filter_upwards [eventually_ge_atTop b] with r hr
  exact (early_mass t ha hu hr).symm

end Readout

#print axioms Tube.integrable
#print axioms Tube.measure
#print axioms Readout.weight
#print axioms Readout.flat
#print axioms Readout.early_mass
#print axioms Readout.before
end SixBirdsBH.Singularity.Retirement
