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
theorem derivative (hh : (e.plant a).Hit c K d u) (t : ℝ) :
    HasDerivAt (e.central a d u) (e.central a d u t * clip (e.plant a) d u t) t := by
  obtain ⟨j⟩ := e.chart (a:=a) h.radius
  have hc := (j.on_ray hh.track (Ioo_subset_Icc_self hh.band)).1
  have hh' : Continuous (clip (e.plant a) d u) :=
    continuous_const.sup (continuous_const.inf hc)
  exact ((primitive hh' (f.S+8) t).const_add (e.base (u (f.S+8)))).exp

theorem whole (hh : (e.plant a).Hit c K d u) (ht : dist t (f.S+8) ≤ 1/500) :
    HasDerivAt (e.central a d u) (e.central a d u t *
      (e.B (t,u t)*(e.plant a).C d (t,u t)/u t)) t := by
  rw [← h.clip_eq hh ht]
  exact h.derivative hh t
end Eligible

def shoulderBand : ContDiffBump (2:ℝ) := ⟨1/100,3/200,by norm_num,by norm_num⟩

theorem level {r : ℝ} (hr : r ∈ Ioo (199/100:ℝ) (201/100)) : shoulderBand r = 1 :=
  shoulderBand.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -((1:ℝ)/100) ≤ r-2 ∧ r-2 ≤ 1/100
    constructor <;> linarith [hr.1,hr.2])

theorem shoulder_support {r : ℝ} (hr : shoulderBand r ≠ 0) : r ∈ window := by
  have ht := lt_of_not_ge (fun h => hr (shoulderBand.zero_of_le_dist h))
  rw [Real.dist_eq,abs_lt] at ht
  change -((3:ℝ)/200) < r-2 ∧ r-2 < 3/200 at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Source
end Plant

#print axioms Plant.Source.Eligible.derivative
#print axioms Plant.Source.Eligible.whole
#print axioms Plant.Source.level
#print axioms Plant.Source.shoulder_support
end SixBirdsBH.Singularity.Formation
