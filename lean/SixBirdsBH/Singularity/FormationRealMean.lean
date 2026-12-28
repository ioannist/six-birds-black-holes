import SixBirdsBH.Singularity.FormationMeanEquation
import SixBirdsBH.Singularity.FormationUniformMean

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
structure Mean {f : FrontData} {μ : ℝ} (e : Held f μ) (a d : ℝ) (u : ℝ → ℝ) (η : ℝ)
    : Prop extends Width η where
  rate : e.h = f.centered toWidth
  early : ∀ t, dist t (f.S+8) ≤ 4*η → f.H.rate t = 0
  admissible : ∃ w, Eligible e a d w
  tuned : ∃ c K, (e.plant a).Hit c K d u
  price : ∃ l, Good f l ∧ η = l*(e.ζ*μ)

namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
def cap (m : Mean e a d u η) (v : ℝ) := flat (f.S+8) m.toWidth v
def amp (v : ℝ) := m.cap v * Real.sqrt (1-e.central a d u v)
def F (v : ℝ) := 1 - m.amp v ^ 2
def actual (v r : ℝ) := 1 - shoulderBand r ^ 2 * m.amp v ^ 2
def scalar (κ v r : ℝ) := Real.sqrt (6/κ) * shoulderBand r * m.amp v

theorem real {κ : ℝ} (hk : 0 < κ) (t r : ℝ) :
    1-κ*(m.scalar κ t r)^2/6 = m.actual t r := by
  rw [scalar,actual,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem plateau (t : ℝ) (hr : r ∈ Ioo (199/100:ℝ) (201/100)) : m.actual t r = m.F t := by
  rw [actual,level hr,one_pow,one_mul,F]

theorem off (ht : 2*η ≤ dist t (f.S+8)) : m.amp t = 0 ∧ m.F t = 1 ∧ ∀ r, m.actual t r = 1 := by
  have he : m.cap t = 0 := (flat (f.S+8) m.toWidth).zero_of_le_dist ht
  simp [actual,F,amp,he]

include m in
theorem positive_pad (ht : dist t (f.S+8) ≤ 2*η) :
    e.central a d u t ∈ Ico (1/2:ℝ) 1 ∧
    1-e.central a d u t ∈ Icc (f.s.tailLoss/4*(e.ζ*μ)) ((2*f.reserve+2)*(e.ζ*μ)) := by
  obtain ⟨w,h⟩ := m.admissible
  obtain ⟨c,K,hh⟩ := m.tuned
  obtain ⟨l,hl,he⟩ := m.price
  rw [he] at ht
  exact h.calibration hl hh ht

theorem center (ht : dist t (f.S+8) ≤ η) : m.F t = e.central a d u t := by
  have he : m.cap t = 1 := (flat (f.S+8) m.toWidth).one_of_mem_closedBall ht
  have hp := (m.positive_pad (t:=t) (by linarith [m.pos])).1.2
  rw [F,amp,he,one_mul,Real.sq_sqrt (sub_nonneg.mpr hp.le)]
  ring

theorem regular (t r : ℝ) : m.actual t r ∈ Icc (1/2:ℝ) 1 := by
  rcases le_total (2*η) (dist t (f.S+8)) with ht|ht
  · rw [(m.off ht).2.2]; norm_num
  have hh := (m.positive_pad ht).1
  have he : m.cap t ∈ Icc (0:ℝ) 1 := ⟨ContDiffBump.nonneg _,ContDiffBump.le_one _⟩
  have ha := pow_le_pow_left₀ shoulderBand.nonneg (shoulderBand.le_one (x:=r)) 2
  have hb := pow_le_pow_left₀ he.1 he.2 2
  have hc := mul_nonneg (sq_nonneg (m.cap t)) (sub_nonneg.mpr hh.2.le)
  rw [actual,amp,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hh.2.le)]
  simp only [one_pow] at ha hb
  exact ⟨by linarith only [hh.1,mul_le_of_le_one_left hc ha,
    mul_le_of_le_one_left (sub_nonneg.mpr hh.2.le) hb],
    sub_le_self _ (mul_nonneg (sq_nonneg _) hc)⟩
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.real
#print axioms Plant.Source.Mean.plateau
#print axioms Plant.Source.Mean.off
#print axioms Plant.Source.Mean.positive_pad
#print axioms Plant.Source.Mean.center
#print axioms Plant.Source.Mean.regular
end SixBirdsBH.Singularity.Formation
