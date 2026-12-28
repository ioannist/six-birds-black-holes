import SixBirdsBH.Singularity.FormationMeanDerivatives

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def budget (f : FrontData) (C : ℝ) := C*(2*f.reserve+2)
theorem budget_pos {f : FrontData} {C : ℝ} (hb : CutoffBounds C) :
    0 < budget f C := by
  have := zero_lt_one.trans_le hb.1
  have := f.reserve_pos
  unfold budget
  positivity

namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
variable {C : ℝ}
theorem radial_bound (hb : CutoffBounds C) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    |m.dr t r| ≤ 2*budget f C*(e.ζ*μ) := by
  have hc := zero_lt_one.trans_le hb.1
  obtain ⟨_,h⟩ := m.admissible
  have hp := mul_pos e.small.1 h.stock.1
  have hf := (m.regular t r).1
  obtain ⟨ha,hv⟩ := m.positive_pad ht
  have hh := square_bounds (x:=t) (flat (f.S+8) m.toWidth)
  rw [m.radial,abs_div,abs_of_pos (by linarith : 0 < m.actual t r),abs_neg,
    abs_mul,abs_mul,abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr ha.2.le)]
  have he := (mul_le_of_le_one_left (sub_nonneg.mpr ha.2.le) hh.2).trans hv.2
  have hd := mul_le_mul (hb.2.1 r hr) he (mul_nonneg hh.1 (sub_nonneg.mpr ha.2.le)) hc.le
  rw [div_le_iff₀ (by linarith : 0 < m.actual t r)]
  have hh' := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*budget f C*(e.ζ*μ) by
    have := budget_pos (f:=f) hb; positivity)
  unfold budget at *
  linarith only [hd,hh']

theorem temporal_bound (hb : CutoffBounds C) (hl : Good f l) (he : η = l*(e.ζ*μ))
    (ht : dist t (f.S+8) ≤ 2*η) (r : ℝ) : |m.dv t r| ≤ 2*(budget f C/l+1) := by
  obtain ⟨b,hb',hd⟩ := cap_price m.toWidth hb ht
  have hc := zero_lt_one.trans_le hb.1
  have hp := m.pos
  have h₀ := hl.1
  have hf := (m.regular t r).1
  obtain ⟨ha,hv⟩ := m.positive_pad ht
  have hh := square_bounds (x:=t) (flat (f.S+8) m.toWidth)
  have hy := square_bounds (x:=r) shoulderBand
  have hg := clip_bound (e.plant a) d u t
  have hn := sub_nonneg.mpr ha.2.le
  have ha₀ : 0 ≤ e.central a d u t := by linarith [ha.1]
  rw [m.temporal hd,abs_div,abs_of_pos (by linarith : 0 < m.actual t r),abs_neg,
    abs_mul,abs_of_nonneg hy.1]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) hy.2) (by linarith))
  rw [div_le_iff₀ (by linarith : 0 < m.actual t r)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hn,abs_mul,abs_of_nonneg hh.1,abs_neg,
    abs_of_nonneg (mul_nonneg ha₀ hg.1)]
  have hu := mul_le_mul hb' hv.2 hn (div_nonneg hc.le hp.le)
  have h₁ := (mul_le_of_le_one_left (mul_nonneg ha₀ hg.1) hh.2).trans
    ((mul_le_of_le_one_right ha₀ hg.2).trans ha.2.le)
  have ha' : C/η * ((2*f.reserve+2)*(e.ζ*μ)) = budget f C / l := by
    unfold budget
    field_simp
    rw [he]
    ring
  rw [ha'] at hu
  have hh' := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*(budget f C/l+1) by
    have := budget_pos (f:=f) hb; positivity)
  linarith only [h₁,hu,hh']
end Mean

end Source
end Plant

#print axioms Plant.Source.budget_pos
#print axioms Plant.Source.Mean.radial_bound
#print axioms Plant.Source.Mean.temporal_bound
end SixBirdsBH.Singularity.Formation
