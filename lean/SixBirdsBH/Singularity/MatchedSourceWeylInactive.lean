import SixBirdsBH.Singularity.MatchedSourceWeylCalendar

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl

/-- Choose the lower rate only on the part separated from onset. -/
theorem late {a b : ℝ} {ν : ℝ → ℝ} (hab : a ≤ b) (hν : ContinuousOn ν (Icc a b))
    (h : ∀ t ∈ Icc a b, 0 < ν t) :
    ∃ δ > 0, ∀ t ∈ Icc a b, δ ≤ ν t := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hν
  exact ⟨ν x,h x hx,fun _ hy => hm hy⟩

theorem inactive {ℓ δ : ℝ} (N : ℝ) (hl : 0 < ℓ) (hd : 0 < δ) :
    ∃ R ≥ 0, ∀ p : Motion, p.Primitive N → R ≤ p.ρ →
    p.OnCalendar ℓ δ → ∀ O : ℝ → ℝ, (∀ᶠ z in 𝓝 p.v,
    O z = p.ρ/2*(1-
      ((1-2*p.m (p.x z)/p.x z)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3)^2+
      2*p.E (p.x z)*(p.a z/p.x z+p.b z/p.x z^2)*(1-p.c z/p.x z^2-2*p.d z/p.x z^3))/
      (1+p.c z/p.x z^2+p.d z/p.x z^3)^2)) →
      p.H = 0 → 0 ≤ deriv O p.v := by
  obtain ⟨L,hL,hc⟩ := relative (Motion.size N)
  let D := Motion.scale N ℓ δ
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  refine ⟨L*D,mul_nonneg hL hD,?_⟩
  intro p h hr hw O ho hH
  obtain ⟨hn,ha,hb,hν⟩ := p.domination hl hd h hw
  have hq : |cost p.box| ≤ p.ρ*p.ν :=
    (hc p.box (p.bounds h) hH _ ha hb hν).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr hn)
  have he := (abs_le.mp hq).1
  rw [(p.raw ho).deriv,hH,zero_mul,zero_add]
  have hu : 0 ≤ p.u^2 := sq_nonneg _
  have f : p.u^2 * (p.ρ*p.ν) = p.ν*p.u := by
    calc
      _ = p.ρ*p.u*(p.ν*p.u) := by ring
      _ = _ := by rw [p.one,one_mul]
  linarith only [mul_le_mul_of_nonneg_left he hu,f]

end Weyl

#print axioms Weyl.late
#print axioms Weyl.inactive
end SixBirdsBH.Singularity.MatchedSource
