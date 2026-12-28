import SixBirdsBH.Singularity.RetirementDifferentiate

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}

def bill (g : ℝ → ℝ) (b a : ℝ) := ∫ x in Ioi (0 : ℝ), |W b a x * g x|
theorem bill_nn (g : ℝ → ℝ) (b a : ℝ) : 0 ≤ bill g b a :=
  integral_nonneg fun _ => abs_nonneg _

theorem charges {g : ℝ → ℝ} {S : Set ℝ}
    (hi : IntegrableOn (fun x => W b a x * g x) (Ioi (0:ℝ))) (hs : S ⊆ Ioi 0) :
    (∫ x in S, |W b a x * g x|) ≤ bill g b a :=
  setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hs)

include h
theorem rate_int (hr : 0 ≤ r) : IntegrableOn (rate p b) (Ioc 0 r) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp (h.finite_density r)

theorem rate_paid (ha : 0 ≤ a) (hk : a < p.k) :
    IntegrableOn (fun x => W b a x * rate p b x) (Ioi (0:ℝ)) := by
  have hb := h.t.pos
  rw [← Ioc_union_Ioi_eq_Ioi hb.le]
  have hi := fractional_retirement_weighted_stock hb ha hk Readout.cut_cont
    (fun x => (cut_range _).2) p.measurable h.t.tail
  refine IntegrableOn.union ((h.rate_int hb.le).congr_fun ?_ measurableSet_Ioc)
    (hi.congr_fun ?_ measurableSet_Ioi)
  · intro x hx
    dsimp only [W]
    rw [Readout.flat hb a (by linarith [hx.2] : x ≤ 2*b),one_mul]
  · intro x hx
    dsimp only [rate,W]
    rw [h.density_outside (show b/2 ≤ x by linarith [show b < x from hx])]

theorem rate_cost (ha : 0 ≤ a) (hk : a < p.k) (hr : 0 ≤ r) :
    (∫ x in Ioc (0:ℝ) r, |W b a x*rate p b x|) ≤ (1+bill (rate p b) b a)*r := by
  have hb := h.t.pos
  have hp := bill_nn (rate p b) b a
  rcases le_total b r with hs|hs
  · exact (charges (h.rate_paid ha hk) Ioc_subset_Ioi_self).trans
      ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (h.t.large.trans hs)))
  have he : EqOn (fun x => |W b a x*rate p b x|) (rate p b) (Ioc (0:ℝ) r) := by
    intro x hx
    dsimp only [W]
    rw [Readout.flat hb a (by linarith [hx.2] : x ≤ 2*b),one_mul,
      abs_of_nonneg (h.rate_nn _)]
  rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le hr]
  exact (h.stock_bound hr).2.trans (by linarith only [hr,mul_nonneg hp hr])
end Wide

#print axioms Wide.bill_nn
#print axioms Wide.charges
#print axioms Wide.rate_int
#print axioms Wide.rate_paid
#print axioms Wide.rate_cost
end SixBirdsBH.Singularity.Retirement
