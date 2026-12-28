import SixBirdsBH.Singularity.FormationStockFloor
import SixBirdsBH.Singularity.FormationCenteredPulse

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Held
variable {f : FrontData} {μ w a t r d : ℝ} (e : Held f μ)

theorem mass_change (a d t r : ℝ) :
    HasDerivAt (fun v => (e.plant a).M d v r)
      (f.H.rate t * two r + (e.U*f.H.rate t + e.h.rate t/16)*e.bracket a d r) t := by
  have he : HasDerivAt e.remain (-(e.U*f.H.rate t + e.h.rate t/16)) t :=
    (((f.H.derivative t).const_mul e.U).add ((e.h.derivative t).div_const 16)).const_sub 1
  let L := (e.plant a).stock-(e.plant a).removed d
  let Z := (e.plant a).diffuse r - (e.plant a).removed d*(e.plant a).cut r
  have hd := ((he.mul_const Z).add (((f.H.derivative t).add
    ((he.const_sub 1).mul_const L)).mul_const (two r))).const_add ((e.plant a).core d r)
  apply hd.congr_deriv
  unfold bracket L Z
  change _ = _ + _ * (_ * two r - _)
  ring

theorem paid_rate {η : ℝ} (h : Width η) (hh : f.legal w μ) (hk : f.s.k ≤ 1/2)
    (ha : 0 < a) (hd : d ∈ Icc (0:ℝ) 1) (hr : r ∈ window)
    (hb : e.h = f.centered h) (hs : ∀ t, dist t (f.S+8) ≤ 4*η → f.H.rate t = 0) (ht : dist t (f.S+8) ≤ 2*η) :
    f.H.rate t = 0 ∧ μ/(2048*η) ≤ deriv (fun v => (e.plant a).M d v r) t := by
  have he := hs t (by linarith [h.pos])
  refine ⟨he,?_⟩
  rw [(e.mass_change a d t r).deriv,he,hb,zero_mul,mul_zero,zero_add,zero_add]
  have hw := h.pos
  have hp := hh.1
  have hz := e.bracket_floor hh hk ha hd hr
  have hm := div_le_div_of_nonneg_right (f.covers h ht) (by norm_num : (0:ℝ) ≤ 16)
  refine le_trans ?_ (mul_le_mul hm hz (by positivity)
    (le_trans (by positivity) hm))
  exact le_of_eq (by field_simp; ring)

end Held

end Source
end Plant

#print axioms Plant.Source.Held.mass_change
#print axioms Plant.Source.Held.paid_rate
end SixBirdsBH.Singularity.Formation
