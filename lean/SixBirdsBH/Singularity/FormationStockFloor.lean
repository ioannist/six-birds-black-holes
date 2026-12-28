import SixBirdsBH.Singularity.FormationCapMargin

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
theorem lower_ball {r : ℝ} (hr : r ∈ window) : 7/10 ≤ two r := by
  let b := shell (a:=17/5) (by norm_num)
  have he : 0 ≤ Ball.mass (radii (17/5)) r := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [b.span] with R hR
    have hu : 0 < R := by linarith [hR.1]
    have hv : 0 < r := by linarith [hr.1]
    exact le_min (by positivity) zero_le_one
  rw [two,(shell (a:=9/5) (by norm_num)).full (by linarith [hr.1])]
  linarith

namespace Held
variable {f : FrontData} {μ w a t r d : ℝ} (e : Held f μ)
def bracket (a d r : ℝ) :=
  ((e.plant a).stock-(e.plant a).removed d)*(e.plant a).Q r -
    ((e.plant a).diffuse r - (e.plant a).removed d*(e.plant a).cut r)

theorem bracket_floor (hh : f.legal w μ) (hk : f.s.k ≤ 1/2)
    (ha : 0 < a) (hd : d ∈ Icc (0:ℝ) 1) (hr : r ∈ window) :
    μ/16 ≤ e.bracket a d r := by
  have hp := hh.1
  have hx : 0 ≤ r := by linarith [hr.1]
  have hq := lower_ball hr
  have hq' := ((blend (p:=e.plant a) rfl).limits hx).2.1
  obtain ⟨hl,hu⟩ := f.s.margin hk hr
  have hs := mul_pos hp f.s.stock_pos
  have ht := ((average f.s.L f.s.large).prices (x:=0) le_rfl)
  have hc : 0 ≤ (e.plant a).total := ht.1.trans ht.2.2.1
  have hz : 0 ≤ (e.plant a).removed d := by
    have he := sub_nonneg.mpr hd.2
    exact div_nonneg (mul_nonneg (mul_nonneg he ha.le) hc) (by norm_num)
  have hw := mul_le_mul_of_nonneg_left hq hs.le
  have hn := mul_le_of_le_one_right hz hq'
  change (e.plant a).removed d * two r ≤ _ at hn
  change μ/16 ≤ (μ*f.s.amount-(e.plant a).removed d)*two r -
    (μ*f.s.mass r - (e.plant a).removed d*cut r)
  rw [cut_full (by linarith [hr.1])]
  linarith only [hn,hw,mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_left hu hp.le,hp]

end Held

end Source
end Plant

#print axioms Plant.Source.lower_ball
#print axioms Plant.Source.Held.bracket_floor
end SixBirdsBH.Singularity.Formation
