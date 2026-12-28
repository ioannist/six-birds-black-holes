import SixBirdsBH.Singularity.RetirementFar

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
def switch (b r : ℝ) := smoothTransition (4*r/b-1)
def cap (b r : ℝ) := 1-switch b r
def arg (b r : ℝ) := b/4+(r-b/4)*switch b r

theorem range (b r : ℝ) : switch b r ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem cap_range (b r : ℝ) : cap b r ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (range b r).2,sub_le_self _ (range b r).1⟩
theorem switch_cont (b : ℝ) : Continuous (switch b) :=
  smoothTransition.continuous.comp (((continuous_const.mul continuous_id').div_const _).sub
    continuous_const)
theorem cap_cont (b : ℝ) : Continuous (cap b) := continuous_const.sub (switch_cont b)
theorem arg_cont (b : ℝ) : Continuous (arg b) :=
  continuous_const.add ((continuous_id'.sub continuous_const).mul (switch_cont b))

theorem inside (hb : 0 < b) (hr : r ≤ b/4) : switch b r = 0 ∧ cap b r = 1 ∧ arg b r = b/4 := by
  have he : switch b r = 0 := smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hb).mpr (by linarith)))
  simp [cap,arg,he]
theorem outside (hb : 0 < b) (hr : b/2 ≤ r) : switch b r = 1 ∧ cap b r = 0 ∧ arg b r = r := by
  have he : switch b r = 1 := smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr ((le_div_iff₀ hb).mpr (by linarith)))
  rw [cap,arg,he]
  refine ⟨rfl,by ring,by ring⟩
theorem arg_min (hb : 0 < b) (r : ℝ) : b/4 ≤ arg b r := by
  rcases le_total r (b/4) with hr|hr
  · exact (inside hb hr).2.2.ge
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (range _ _).1)

def base (p : Frozen) (b r : ℝ) := p.density (arg b r)/(arg b r)^2
theorem base_meas (p : Frozen) (b : ℝ) : Measurable (base p b) :=
  (p.measurable.comp (arg_cont b).measurable).div ((arg_cont b).measurable.pow_const 2)

include h
theorem base_bound (r : ℝ) : base p b r ∈ Ioc (0:ℝ) (p.μ/(10*b^3)) := by
  have hb := h.t.pos
  have hx := arg_min hb r
  have hp := h.deep.pos.trans_le hx
  have hn := (h.deep.rate _ hx).1
  have ht := h.small _ hx
  have he : b^3 ≤ 64*arg b r^3 := by
    have hh := pow_le_pow_left₀ hb.le (show b ≤ 4*arg b r by linarith) 3
    linarith
  refine ⟨div_pos hn (by positivity), (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg (arg b r))
  linarith only [hu,mul_le_mul_of_nonneg_left he hn.le,mul_nonneg p.μ_pos.le (sq_nonneg (arg b r))]

end Wide

#print axioms Wide.range
#print axioms Wide.cap_range
#print axioms Wide.switch_cont
#print axioms Wide.cap_cont
#print axioms Wide.arg_cont
#print axioms Wide.inside
#print axioms Wide.outside
#print axioms Wide.arg_min
#print axioms Wide.base_meas
#print axioms Wide.base_bound
end SixBirdsBH.Singularity.Retirement
