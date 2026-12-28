import SixBirdsBH.Singularity.RetirementLapse

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

def W (b a : ℝ) := retirementRadialWeight b a cut
theorem W_pos (b a r : ℝ) : 0 < W b a r := Real.exp_pos _
theorem W_cont (hb : 0 < b) (a : ℝ) : Continuous (W b a) :=
  retirementWeight_continuous hb Readout.cut_cont

def Priced (p : Frozen) (b : ℝ) :=
  ∀ r ∈ Ioi b, p.slope r ≤ (p.a+p.charge)*r^(-1-p.k)

theorem eventual (p : Frozen) : ∀ᶠ b in atTop, Wide p b ∧ Priced p b := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp p.slope_bound
  filter_upwards [p.wide,eventually_ge_atTop B] with b hb hu
  refine ⟨hb,?_⟩
  intro r hr
  have hh := (abs_le.mp (hB _ (hu.trans hr.le)).2.1).2
  have ht := hb.t.large.trans hr.le
  rw [add_mul]
  have h₀ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (by linarith : -2-p.k ≤ -1-p.k)) p.lapse.le
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (by linarith [p.small.1] : -2-2*p.k ≤ -1-p.k)) p.charge_pos.le
  linarith

theorem union_half {f : ℝ → ℝ} (hb : 0 ≤ b) (hc : Continuous f)
    (ht : IntegrableOn f (Ioi b)) : IntegrableOn f (Ioi (0:ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ht

include h
theorem fbar_integrable : IntegrableOn (fbar p b) (Ioi (0:ℝ)) := by
  have hb := h.t.pos
  refine union_half hb.le h.fbar_cont ?_
  refine (h.integrable.mono_set (Ioi_subset_Ioi (by linarith : b/4 ≤ b))).congr_fun ?_
    measurableSet_Ioi
  exact fun r hr => (h.fbar_outer (by linarith [show b < r from hr])).symm

theorem paid (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) :
    IntegrableOn (fun r => W b a r*fbar p b r) (Ioi (0:ℝ)) := by
  have hb := h.t.pos
  refine union_half hb.le ((W_cont hb a).mul h.fbar_cont)
    (fractional_retirement_weighted_stock (C:=p.a+p.charge) hb ha hk Readout.cut_cont
      (fun r => (cut_range r).2) h.fbar_cont.measurable ?_)
  intro r hr
  refine ⟨h.fbar_nonneg _ (hb.le.trans hr.le),?_⟩
  rw [h.fbar_outer (by linarith [show b < r from hr])]
  exact hp _ hr
end Wide

#print axioms Wide.W_pos
#print axioms Wide.W_cont
#print axioms Wide.eventual
#print axioms Wide.union_half
#print axioms Wide.fbar_integrable
#print axioms Wide.paid
end SixBirdsBH.Singularity.Retirement
