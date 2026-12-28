import SixBirdsBH.Singularity.MatchedSourceWeylRate
import SixBirdsBH.Singularity.MatchedSourceWeylBound

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- The order ρ^(-1-k) lapse gain belongs to z, outside the
two-sided ρ^(-2) error. This gives exactly Trace.weyl and
Trace.remote, with the old integrated B untouched. -/
theorem application (N : ℝ) :
    ∃ L > 0, ∀ (s : Ingress.Size), L ≤ s.L → ∀ (p : Motion),
      p.Primitive N → (0 < p.H → s.ν ≤ p.ν) →
      ∀ O : ℝ → ℝ, (∀ᶠ z in 𝓝 p.v,
    O z = p.ρ/2*(1-
      ((1-2*p.m (p.x z)/p.x z)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3)^2+
      2*p.E (p.x z)*(p.a z/p.x z+p.b z/p.x z^2)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3))/
      (1+p.c z/p.x z^2+p.d z/p.x z^3)^2)) →
        HasDerivAt O (deriv O p.v) p.v ∧
        (0 < p.H → ∃ z e, s.ν ≤ z ∧ |e| ≤ s.L/p.ρ^2 ∧
          deriv O p.v = p.H+z/p.ρ+e) := by
  obtain ⟨L,hL,hc⟩ := uniform (Motion.size N)
  refine ⟨L,hL,?_⟩
  intro s hs p hP hν O hO
  have hh := p.raw hO
  refine ⟨hh.differentiableAt.hasDerivAt,?_⟩
  intro hH
  refine ⟨p.ν+p.H*p.G,p.u^2*cost p.box,
    (hν hH).trans (le_add_of_nonneg_right (mul_nonneg hH.le (p.excess hP).2.1)),?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _),Motion.u,inv_pow,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((hc _ (p.bounds hP)).trans hs) (sq_nonneg _)
  · rw [hh.deriv,Motion.G,Motion.u]
    have hr := p.pos
    field_simp
    ring

end Weyl

#print axioms Weyl.application
end SixBirdsBH.Singularity.MatchedSource
