import SixBirdsBH.Closure.Smoothness.TrainCoupled

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : Prices} {a : ℝ}
variable {b : Bank E F p a} {r : Reader b.m}

namespace Coupled
variable (j : Coupled b r)
include j

theorem mixed (h : p.Fits a) :
    p.star*scale a ≤ -log r.pur ∧
    (↑(-log r.pur) : EReal) ≤ r.S ∧ r.pur ≤ exp (-(p.star*scale a)) := by
  obtain ⟨hl,hs⟩ := j.spectrum h
  have hc := p.signs.1
  have h₀ := (b.prices h).2.2
  have h₁ := mul_le_mul_of_nonneg_right h₀ hc.le
  have h₂ := h.2.2.2.2.2
  have h₃ := j.occupied h
  have ht : p.star*scale a ≤ -log r.pur := by
    refine le_trans ?_ hl
    rw [Prices.star,div_mul_eq_mul_div,le_sub_iff_add_le,
      ← mul_div_cancel_right₀ ((Fintype.card (Ax b.m) : ℝ)*(p.C*pitch a)) hc.ne',
      ← add_div,div_le_div_iff_of_pos_right hc]
    linarith
  refine ⟨ht,hs,?_⟩
  rw [← log_le_iff_le_exp r.positive]
  linarith

theorem outgoing (h : p.Fits a) {R : EReal} (hr : r.p.Restricts r.q R) :
    (↑((1/2:ℝ)*p.c₄*scale a) : EReal) ≤ R := by
  obtain ⟨hs,hb,_⟩ := b.prices h
  obtain ⟨Z,hz,hl⟩ := reference r.base (Reader.size _) r.thermal hs hb j.defect
  exact le_trans (EReal.coe_le_coe (by linarith [j.occupied h,h.2.2.2.2.1,
    show (∑ i, r.occupied i) = r.X from rfl])) (r.p.gain r.q hr r.mean hz)

end Coupled

/-- Uniform in the protocol, member and late normal inclusion.
The same smallness threshold suffices for both returns. -/
theorem native (p : Prices) :
    0 < p.star ∧ 0 < p.c₄ ∧
    Tendsto (fun a => p.star*scale a) (𝓝[>] 0) atTop ∧
    Tendsto (fun a => (1/2:ℝ)*p.c₄*scale a) (𝓝[>] 0) atTop ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (V W : Type*) [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] (b : Bank V W p a) (r : Reader b.m), Coupled b r →
      p.star*scale a ≤ -log r.pur ∧ (↑(-log r.pur) : EReal) ≤ r.S ∧
      r.pur ≤ exp (-(p.star*scale a)) ∧ ∀ R : EReal, r.p.Restricts r.q R →
        (↑((1/2:ℝ)*p.c₄*scale a) : EReal) ≤ R := by
  have hs := p.signs.2.2.2
  have hc := p.signs.2.2.1
  refine ⟨hs,hc,grows hs,grows (by positivity),?_⟩
  filter_upwards [p.fits] with a ha
  intro V W _ _ _ _ _ b r j
  obtain ⟨he,hv,hp⟩ := j.mixed ha
  exact ⟨he,hv,hp,fun _ => j.outgoing ha⟩

#print axioms Coupled.mixed
#print axioms Coupled.outgoing
#print axioms native
end SixBirdsBH.Closure.Smoothness.CompactReader
