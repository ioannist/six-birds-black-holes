import SixBirdsBH.Singularity.FormationShoulderGap
import SixBirdsBH.Singularity.FormationActualReserves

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
theorem taper (ht : dist t (f.S+8) < η) (r : ℝ) :
    m.dv t r ≤ m.speed t (u t) := by
  obtain ⟨_,h⟩ := m.admissible
  obtain ⟨_,_,hh⟩ := m.tuned
  have he : square (flat (f.S+8) m.toWidth) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ht)] with v hv
    simp only [square,(flat (f.S+8) m.toWidth).one_of_mem_closedBall
      (Metric.mem_ball.mp hv).le,one_pow]
  have hd := (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he
  have hm := square_bounds (x:=r) shoulderBand
  have hf : 0 < m.actual t r := by linarith [(m.regular t r).1]
  have hv := (clip_bound (e.plant a) d u t).1
  have hg : clip (e.plant a) d u t = m.speed t (u t) := h.clip_eq hh (by linarith [m.small])
  rw [m.temporal hd,he.self_of_nhds,div_le_iff₀ hf,← hg,m.formula,he.self_of_nhds]
  linarith only [mul_le_of_le_one_left hv hm.2]

def outer (t r : ℝ) := (m.speed t r - (m.dv t r + (e.plant a).G d t r * m.dr t r))/2
def inner (t r : ℝ) := -(1/r - m.dr t r/2)

theorem shoulder {W : ℝ} (hb : CutoffBounds W)
    (hl : 2*budget f W*(e.ζ*μ) ≤ 1/4000) (hs : 3*f.s.L*a ≤ 1) :
    ∀ᶠ t in 𝓝 (f.S+8), ∀ r ∈ window, m.inner t r < 0 ∧
      (201/100 ≤ r → 0 < m.outer t r) := by
  filter_upwards [m.near] with t hx
  intro r hr
  have ht : dist t (f.S+8) ≤ 2*η := by linarith [hx.1,m.pos]
  have he := le_trans (le_abs_self _) ((m.radial_bound hb ht hr).trans hl)
  have hc := (m.cone ht hr).2
  constructor
  · have hh : (1:ℝ)/3 ≤ 1/r :=
      one_div_le_one_div_of_le (by linarith [hr.1]) (by linarith [hr.2])
    unfold inner
    linarith
  · intro hu
    have hz := (mul_le_mul_of_nonneg_left he hc.1).trans (mul_le_mul_of_nonneg_right hc.2 (by norm_num))
    unfold outer
    linarith only [hz,m.taper hx.1 r,m.clearance_gap hs ht hx.2 hr hu]
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.taper
#print axioms Plant.Source.Mean.shoulder
end SixBirdsBH.Singularity.Formation
