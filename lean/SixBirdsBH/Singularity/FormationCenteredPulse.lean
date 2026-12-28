import SixBirdsBH.Singularity.FormationTransient

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
structure Width (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/1000

def rise (S : ℝ) {η : ℝ} (w : Width η) : ContDiffBump (S+8) :=
  ⟨3*η,4*η,by linarith [w.pos],by linarith [w.pos]⟩
def flat (t : ℝ) {η : ℝ} (w : Width η) : ContDiffBump t :=
  ⟨η,2*η,w.pos,by linarith [w.pos]⟩

namespace FrontData
variable (f : FrontData) {μ w a t r d η : ℝ}
def centered (h : Width η) : Pulse f.S (f.S+9) :=
  Pulse.compact (rise f.S h)
    (show f.S ≤ f.S+8-4*η by linarith [h.small])
    (show f.S+8+4*η ≤ f.S+9 by linarith [h.small])

def short := ∀ y, f.S+1/4 ≤ y → f.H.rate y = 0

theorem late_stock (h : Width η) (ht : (f.centered h).rate t ≠ 0) :
    f.S+1/4 < t ∧ t < f.S+9 ∧ dist t (f.S+8) < 4*η := by
  have hh : t ∈ Function.support ((rise f.S h).normed volume) := ht
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at hh
  change dist t (f.S+8) < 4*η at hh
  refine ⟨?_,?_,hh⟩ <;> rw [Real.dist_eq,abs_lt] at hh <;>
    linarith [h.small,hh.1,hh.2]

theorem covers (h : Width η) (ht : dist t (f.S+8) ≤ 2*η) :
    1/(8*η) ≤ (f.centered h).rate t := by
  let β := rise f.S h
  have hb := β.rOut_pos
  have he := β.integral_le_measure_closedBall volume
  rw [Measure.real,Real.volume_closedBall,ENNReal.toReal_ofReal
    (by positivity)] at he
  have hp := β.integral_pos (μ:=volume)
  have hc : β t = 1 :=
    β.one_of_mem_closedBall (show dist t (f.S+8) ≤ 3*η by linarith [h.pos])
  change 1/(8*η) ≤ β.normed volume t
  rw [ContDiffBump.normed_def,hc]
  apply one_div_le_one_div_of_le hp
  change _ ≤ 2*(4*η) at he
  linarith

end FrontData

end Source
end Plant

#print axioms Plant.Source.FrontData.late_stock
#print axioms Plant.Source.FrontData.covers
end SixBirdsBH.Singularity.Formation
