import SixBirdsBH.Singularity.MatchedSourceGluedTrace

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
open Ingress Ingress.Size Sphere

/-- The selected incoming P10 site, uniform for large radius,
followed by large physical scale. The only remaining stress
premises are the raw geometric and Hadamard estimates. -/
theorem selected (w : Seed) :
    ∀ᶠ b in atTop, ∀ T u : ℝ, 0 ≤ T → 0 < u → ∀ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) →
      ∀ᶠ M in atTop, ∀ ρ ≥ b, ∀ f : Frame p w ρ,
        ((∀ i j, |f.A i j| ≤ T*(1+Real.log (M*ρ))/(M*ρ)^4) ∨
          (u ≤ 1/(ρ^3*ρ^w.k) ∧ ∀ i j, w.κ*M^2*|f.A i j| ≤ g M)) →
        let E := rev nullMetric4D nullMetric4D
          (source (dust (f.B ρ) (p.H f.q.v) 1 ρ)+(w.κ*M^2) • f.A)
        let D := block f.r f.R f.n f.t-E
        Site 9 nullMetric4D (block f.r f.R f.n f.t) E (D 0 1) ∧
        Positive (kinetic nullMetric4D D (D 0 1)) := by
  obtain ⟨j⟩ := price (w:=w) (p:=p)
  filter_upwards [eventually_ge_atTop j.R,j.s.exterior] with b hb he
  intro T u hT hu g hg
  filter_upwards [he T u hT hu g hg] with M hM
  intro ρ hρ f hf
  have hh : j.s.Controlled T u g ρ M f.A := by
    rwa [Size.Controlled,Size.W,j.exp,j.coupling]
  have hr := hM ρ hρ _ _ _ _ _ _ _ _ _ (f.trace j (hb.trans hρ) M) hh
  rw [j.coupling] at hr
  exact hr

end Calendar
end Weyl

#print axioms Weyl.Calendar.selected
end SixBirdsBH.Singularity.MatchedSource
