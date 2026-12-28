import SixBirdsBH.Singularity.FormationLogMean

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Eligible
variable {f : FrontData} {μ w a t r d c K : ℝ} {e : Held f μ} {u : ℝ → ℝ}
  (h : Eligible e a d w)
include h
theorem calibration {l : ℝ} (hl : Good f l) (hh : (e.plant a).Hit c K d u)
    (ht : dist t (f.S+8) ≤ 2*(l*(e.ζ*μ))) :
    e.central a d u t ∈ Ico (1/2:ℝ) 1 ∧
    1-e.central a d u t ∈ Icc (f.s.tailLoss/4*(e.ζ*μ)) ((2*f.reserve+2)*(e.ζ*μ)) := by
  let z := e.ζ*μ
  let y := e.exponent a d u t
  have hp : 0 < z := mul_pos e.small.1 h.stock.1
  have hm : z ≤ μ := mul_le_of_le_one_left h.stock.1.le e.small.2
  have hb := e.charge h.stock (Ioo_subset_Icc_self (show
    u (f.S+8) ∈ Ioo (99/50:ℝ) (101/50) from hh.band))
  have hv := abs_le.mp ((e.variation a d u t).trans ht)
  have he : z*f.reserve ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_right hm f.reserve_pos.le).trans
      (h.stock.2.2.2.trans (min_le_left _ _))
  have hi := mul_le_mul_of_nonneg_right hl.2.2 hp.le
  have hs := mul_le_of_le_one_left hp.le hl.2.1
  have hu : -(2*f.reserve+2)*z ≤ y := by
    dsimp only [y,z] at *
    linarith only [hv.1,hb.1,hs]
  have hw : y ≤ -(f.s.tailLoss/2)*z := by
    dsimp only [y,z] at *
    linarith only [hv.2,hb.2,hi,mul_pos hl.1 hp]
  have hy : y < 0 := hw.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos
    (half_pos f.s.beyond)) hp)
  have hg := Real.add_one_le_exp y
  have ha : 1/2 ≤ Real.exp y := by linarith only [hu,hg,he,hm,h.stock.2.1]
  refine ⟨⟨ha,Real.exp_lt_one_iff.mpr hy⟩,?_,?_⟩
  · have hh' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh'
    change f.s.tailLoss/4*z ≤ 1-Real.exp y
    linarith only [hh',hw,mul_le_mul_of_nonneg_left ha (neg_nonneg.mpr hy.le)]
  · change 1-Real.exp y ≤ (2*f.reserve+2)*z
    linarith
end Eligible

end Source
end Plant

#print axioms Plant.Source.Eligible.calibration
end SixBirdsBH.Singularity.Formation
