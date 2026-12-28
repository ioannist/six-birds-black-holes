import SixBirdsBH.Singularity.RetirementCore

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

include h
theorem finite_density (r : ℝ) : IntervalIntegrable (weighted (density p b)) volume 0 r :=
  finite (measurable p b) h.density_range r

theorem on_tube : mbar p b b = p.mass b := by
  have hc := finite (cap_cont b).measurable (cap_range b) b
  have hn := lt_of_lt_of_le (by have := h.t.pos; positivity) (cap_size h.t.pos)
  have he : weighted (density p b) = fun r =>
      weighted (base p b) r + cm p b * weighted (cap b) r := by
    funext r
    simp only [weighted,density]
    ring
  dsimp only [mbar,ball]
  rw [he,intervalIntegral.integral_add (finite (base_meas p b) h.base_range b)
    (hc.const_mul _),intervalIntegral.integral_const_mul]
  change ball (base p b) b + cm p b * ball (cap b) b = _
  rw [cm,div_mul_cancel₀ _ hn.ne']
  ring

theorem density_outside (hr : b/2 ≤ r) : weighted (density p b) r = p.density r := by
  have hb := h.t.pos
  have hx : 0 < r := by linarith
  obtain ⟨_,hc,he⟩ := outside hb hr
  rw [weighted,density,base,hc,he,mul_zero,add_zero,mul_div_cancel₀ _ (by positivity)]

theorem mass_outside (hr : b/2 ≤ r) : mbar p b r = p.mass r := by
  have hb := h.t.pos
  have h₀ := h.finite_density b
  have h₁ := h₀.symm.trans (h.finite_density r)
  have hm : (∫ x in b..r, weighted (density p b) x) = p.mass r-p.mass b := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ h₁
    intro x hx
    have hx' := (le_min (by linarith : b/2 ≤ b) hr).trans hx.1
    rw [h.density_outside hx']
    exact h.deep.jet x (by linarith)
  have he := intervalIntegral.integral_add_adjacent_intervals h₀ h₁
  rw [hm] at he
  change mbar p b b + _ = mbar p b r at he
  rw [← he,h.on_tube]
  ring

theorem stock_bound (hr : 0 ≤ r) : mbar p b r ∈ Icc (0:ℝ) (r/8) := by
  rcases le_total r b with hrb|hrb
  · exact h.inner_weak hr hrb
  rw [h.mass_outside (by linarith)]
  exact ⟨(h.t.value _ hrb).1.le,by linarith [(h.t.value _ hrb).2,h.t.weak]⟩
end Wide

#print axioms Wide.finite_density
#print axioms Wide.on_tube
#print axioms Wide.density_outside
#print axioms Wide.mass_outside
#print axioms Wide.stock_bound
end SixBirdsBH.Singularity.Retirement
