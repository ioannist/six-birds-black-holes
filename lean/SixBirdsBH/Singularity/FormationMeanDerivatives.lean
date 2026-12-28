import SixBirdsBH.Singularity.FormationCutoffJets

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)

theorem formula (v r : ℝ) :
    m.actual v r = 1 - square shoulderBand r *
      (square (flat (f.S+8) m.toWidth) v * (1-e.central a d u v)) := by
  rcases le_total (dist v (f.S+8)) (2*η) with ht|ht
  · have hh := (m.positive_pad ht).1.2
    rw [actual,amp,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hh.le)]
    rfl
  · rw [(m.off ht).2.2,square,square,(flat (f.S+8) m.toWidth).zero_of_le_dist ht]
    ring

def dr (t r : ℝ) := deriv (fun z => Real.log (m.actual t z)) r
def dv (t r : ℝ) := deriv (fun z => Real.log (m.actual z r)) t

theorem radial (t r : ℝ) :
    m.dr t r = -(deriv (square shoulderBand) r *
      (square (flat (f.S+8) m.toWidth) t * (1-e.central a d u t))) / m.actual t r := by
  have he := ((square_smooth shoulderBand).differentiable one_ne_zero r).hasDerivAt
  have hf : HasDerivAt (m.actual t) _ r :=
    ((he.mul_const (square (flat (f.S+8) m.toWidth) t * (1-e.central a d u t))).const_sub 1
      ).congr_of_eventuallyEq (Eventually.of_forall (m.formula t))
  exact (hf.log (ne_of_gt (by linarith [(m.regular t r).1]))).deriv

theorem temporal {b : ℝ} (hd : HasDerivAt (square (flat (f.S+8) m.toWidth)) b t) (r : ℝ) :
    m.dv t r = -(square shoulderBand r *
      (b * (1-e.central a d u t) + square (flat (f.S+8) m.toWidth) t *
        (-(e.central a d u t * clip (e.plant a) d u t)))) / m.actual t r := by
  obtain ⟨w,h⟩ := m.admissible
  obtain ⟨c,K,hh⟩ := m.tuned
  have he := (h.derivative hh t).const_sub 1
  have hf : HasDerivAt (fun z => m.actual z r) _ t :=
    (((hd.mul he).const_mul (square shoulderBand r)).const_sub 1
      ).congr_of_eventuallyEq (Eventually.of_forall fun z => m.formula z r)
  exact (hf.log (ne_of_gt (by linarith [(m.regular t r).1]))).deriv

end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.formula
#print axioms Plant.Source.Mean.radial
#print axioms Plant.Source.Mean.temporal
end SixBirdsBH.Singularity.Formation
