import SixBirdsBH.Singularity.MatchedSourceWeylInactive

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- All three outer fields of Ingress.Size.Trace on the same
fixed calendar, including both endpoints of the flat ramp. -/
theorem whole {ℓ δ : ℝ} (N : ℝ) (hl : 0 < ℓ) (hd : 0 < δ) :
    ∃ L > 0, ∃ R ≥ 0, ∀ (s : Ingress.Size), L ≤ s.L → ∀ p : Motion,
      p.Primitive N → R ≤ p.ρ → (p.H = 0 → p.OnCalendar ℓ δ) →
      (0 < p.H → s.ν ≤ p.ν) → ∀ O : ℝ → ℝ, (∀ᶠ z in 𝓝 p.v,
    O z = p.ρ/2*(1-
      ((1-2*p.m (p.x z)/p.x z)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3)^2+
      2*p.E (p.x z)*(p.a z/p.x z+p.b z/p.x z^2)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3))/
      (1+p.c z/p.x z^2+p.d z/p.x z^3)^2)) →
        HasDerivAt O (deriv O p.v) p.v ∧
        (0 < p.H → ∃ z e, s.ν ≤ z ∧ |e| ≤ s.L/p.ρ^2 ∧
          deriv O p.v = p.H+z/p.ρ+e) ∧
        (p.H = 0 → 0 ≤ deriv O p.v) := by
  obtain ⟨L,hL,hw⟩ := application N
  obtain ⟨R,hR,ho⟩ := inactive N hl hd
  refine ⟨L,hL,R,hR,?_⟩
  intro s hs p h hr ht ha O he
  obtain ⟨hv,hv'⟩ := hw s hs p h ha O he
  exact ⟨hv,hv',fun hz => ho p h hr (ht hz) O he hz⟩

end Weyl

#print axioms Weyl.whole
end SixBirdsBH.Singularity.MatchedSource
