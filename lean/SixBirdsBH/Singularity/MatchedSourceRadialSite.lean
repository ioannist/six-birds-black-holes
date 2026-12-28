import SixBirdsBH.Singularity.MatchedSourceRadialFrame

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
open Calendar Ingress Sphere

theorem selected (p : Calendar) (w : Seed) {h : ℝ → ℝ} (hh : Continuous h) (ha : ∀ t, 0 ≤ h t) :
    ∀ᶠ b in atTop, ∀ T u : ℝ, 0 ≤ T → 0 < u → ∀ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) →
      ∀ᶠ M in atTop, ∀ ρ ≥ b, ∀ f : Native p w ρ,
        ((∀ i j, |f.A i j| ≤ T*(1+Real.log (M*ρ))/(M*ρ)^4) ∨
          (u ≤ 1/(ρ^3*ρ^w.k) ∧ ∀ i j, w.κ*M^2*|f.A i j| ≤ g M)) →
        let E := rev nullMetric4D nullMetric4D
          (source (dust (f.lapse ρ) (p.H f.q.v) 1 ρ)+(w.κ*M^2) • f.A)
        let D := block (f.r h) f.R f.n f.t-E
        Site 9 nullMetric4D (block (f.r h) f.R f.n f.t) E (D 0 1) ∧
        Positive (kinetic nullMetric4D D (D 0 1)) := by
  obtain ⟨N,hn,ht⟩ := p.uniform w.bound
  obtain ⟨R,hR⟩ := eventually_atTop.mp (support p w h hh hn ht)
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop R,
    p.selected (enlarge w N)] with b hb hr he
  intro T u hT hu g hg
  filter_upwards [he T u hT hu g hg] with M hM
  intro ρ hρ f hf
  have hp := hb.trans hρ
  have hc : 1/2 ≤ f.C h := hR _ (hr.trans hρ) f.q _ (f.s.bounds _ hp)
  exact hM ρ hρ (f.frame hp ht h hh ha hc) hf

def offset {p : Calendar} {v : ℝ} (s : Splice p v) (a k b : ℝ) :=
  logValue (s.f a k) b + integral a k b

/-- Uniform in the splice shape. In the compact prefix the
logarithm of the lapse changes by exactly this additive constant. -/
theorem offset_small (p : Calendar) {a k ε : ℝ}
    (ha : 0 < a) (hk : k ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ b in atTop, ∀ v, ∀ s : Splice p v, |offset s a k b| ≤ ε := by
  obtain ⟨N,hn,ht⟩ := p.uniform 1
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop ((a+18*N)/ε)] with b hb hx
  intro v s
  obtain ⟨_,hc,_,hd,_⟩ := ht v s.date
  have hp : 1 ≤ b := by linarith
  have ho : 0 < b := by linarith
  obtain ⟨hl,hu⟩ := (s.paid ha hk hc hd hb).1
  have hw : (a+18*N)/(b*b^k) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ he).mp hx).trans (by
      have hh := le_mul_of_one_le_right ho.le (Real.one_le_rpow hp hk.1.le)
      linarith only [mul_le_mul_of_nonneg_right hh he.le])
  have hi : 0 ≤ integral a k b := by
    have := hk.1
    unfold integral
    positivity
  have hj : integral a k b ≤ ε :=
    (price ha hk.1 hp).1.trans ((div_le_div_of_nonneg_right (by linarith)
      (by positivity)).trans hw)
  unfold offset
  rw [abs_le]
  constructor <;> linarith

end Radial
end Weyl

#print axioms Weyl.Radial.selected
#print axioms Weyl.Radial.offset_small
end SixBirdsBH.Singularity.MatchedSource
