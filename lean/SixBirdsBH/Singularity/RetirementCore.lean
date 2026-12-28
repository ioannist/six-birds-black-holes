import SixBirdsBH.Singularity.RetirementBall

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

def cm (p : Frozen) (b : ℝ) := (p.mass b-ball (base p b) b)/ball (cap b) b
def density (p : Frozen) (b r : ℝ) := base p b r + cm p b * cap b r
def mbar (p : Frozen) (b : ℝ) := ball (density p b)
theorem measurable (p : Frozen) (b : ℝ) : Measurable (density p b) :=
  (base_meas p b).add ((cap_cont b).measurable.const_mul (cm p b))

include h
theorem base_range (r : ℝ) : base p b r ∈ Icc (0:ℝ) (p.μ/(10*b^3)) :=
  ⟨(h.base_bound r).1.le,(h.base_bound r).2⟩

theorem cm_bound : cm p b ∈ Ioc (0:ℝ) (384*p.μ/b^3) := by
  have hb := h.t.pos
  have hp := p.μ_pos
  have hn := cap_size hb
  have hd : 0 < ball (cap b) b := lt_of_lt_of_le (by positivity) hn
  have hi := ball_bounds (base_meas p b) h.base_range hb.le
  have he : b^3/3*(p.μ/(10*b^3)) = p.μ/30 := by field_simp <;> norm_num
  rw [cm,mem_Ioc,div_le_div_iff₀ hd (by positivity)]
  constructor
  · exact div_pos (by linarith only [h.stock,hi.2,he,hp]) hd
  calc
    _ ≤ 2*p.μ*b^3 := mul_le_mul_of_nonneg_right
      (by linarith only [hi.1,(h.t.value _ le_rfl).2]) (by positivity)
    _ = 384*p.μ*(b^3/192) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem density_bound (r : ℝ) : density p b r ∈ Ioc (0:ℝ) (385*p.μ/b^3) := by
  obtain ⟨hc,he⟩ := h.cm_bound
  obtain ⟨hl,hu⟩ := h.base_bound r
  have hg := mul_le_of_le_one_right hc.le (cap_range b r).2
  have hb := h.t.pos
  have hp := p.μ_pos
  refine ⟨add_pos_of_pos_of_nonneg hl (mul_nonneg hc.le (cap_range b r).1),?_⟩
  apply (add_le_add hu (hg.trans he)).trans
  field_simp
  <;> linarith

theorem density_range (r : ℝ) : density p b r ∈ Icc (0:ℝ) (385*p.μ/b^3) :=
  ⟨(h.density_bound r).1.le,(h.density_bound r).2⟩

theorem inner_weak (hr : 0 ≤ r) (hrb : r ≤ b) :
    mbar p b r ∈ Icc (0:ℝ) (r/8) := by
  have hb := h.t.pos
  have hi := ball_bounds (measurable p b) h.density_range hr
  refine ⟨hi.1,hi.2.trans ?_⟩
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.room (sq_nonneg r)) hr
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrb 2)
    (mul_nonneg hb.le hr)
  field_simp
  <;> linarith only [he,hg,mul_nonneg (pow_nonneg hb.le 3) hr]
end Wide

#print axioms Wide.measurable
#print axioms Wide.base_range
#print axioms Wide.cm_bound
#print axioms Wide.density_bound
#print axioms Wide.density_range
#print axioms Wide.inner_weak
end SixBirdsBH.Singularity.Retirement
