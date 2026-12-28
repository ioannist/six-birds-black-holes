import SixBirdsBH.Singularity.MatchedSourceAdvanceJets
import SixBirdsBH.Singularity.MatchedSourceRaw

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
namespace Size
open Sphere

def Controlled (s : Size) (T w : ℝ) (g : ℝ → ℝ) (ρ M : ℝ) (A : Form) :=
  (∀ i j, |A i j| ≤ T*(1+Real.log (M*ρ))/(M*ρ)^4) ∨
  (w ≤ s.W ρ ∧ ∀ i j, s.κ*M^2*|A i j| ≤ g M)

variable {s : Size} {B : ℝ → ℝ} {C H m ρ r R n t M T w : ℝ} {A : Form} {g : ℝ → ℝ}

theorem threshold (s : Size) (hT : 0 ≤ T) (hw : 0 < w) (hg : Tendsto g atTop (𝓝 0)) :
    ∀ᶠ M in atTop, 0 < M ∧ ∀ ρ A, s.Ready ρ → s.Controlled T w g ρ M A →
      ∀ i j, |A i j| ≤ (s.c/128)*s.W ρ/(s.κ*M^2) := by
  filter_upwards [s.scales T,s.compact hg hw] with M hm hk
  refine ⟨by linarith [hm.1],?_⟩
  intro ρ A hρ h i j
  rcases h with h | h
  · exact tail hρ hm hT (h i j)
  · exact hk _ _ h.1 (h.2 i j)

def Trace.far (p : Trace s B C H m ρ r R n t M A)
    (h : s.Ready ρ) (hs : 0 < M)
    (h₁ : ∀ i j, |A i j| ≤ (s.c/128)*s.W ρ/(s.κ*M^2)) :
    Far B C s.c H m ρ (s.W ρ) r R n t s.κ M A := by
  have hp : 0 < ρ := by linarith [h.1]
  have hk := Real.rpow_pos_of_pos hp s.k
  refine ⟨p.lapse,hp,s.share,by unfold W; positivity,p.incoming.1,
    (p.rates hp).paid h,p.escape,p.χ,p.j,p.rem,p.a/(ρ^2*ρ^s.k),
    p.chi,p.sign,?_,s.remainder h p.remainder,p.jet,p.radial,p.ingoing,p.angle,
    s.coupling,hs,p.sym,h₁⟩
  unfold W
  field_simp
  linarith only [p.ample]

/-- First choose the geometric radius. The compact strip, exterior
constant and physical scale can all be chosen afterwards. -/
theorem exterior (s : Size) :
    ∀ᶠ b in atTop, ∀ T w : ℝ, 0 ≤ T → 0 < w → ∀ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) →
      ∀ᶠ M in atTop, ∀ ρ ≥ b, ∀ B C H m r R n t A,
        Trace s B C H m ρ r R n t M A → s.Controlled T w g ρ M A →
        let E := rev nullMetric4D nullMetric4D (source (dust (B ρ) H 1 ρ)+(s.κ*M^2) • A)
        let D := block r R n t-E
        Site 9 nullMetric4D (block r R n t) E (D 0 1) ∧
        Positive (kinetic nullMetric4D D (D 0 1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 s.large
  filter_upwards [eventually_ge_atTop N] with b hb
  intro T w hT hw g hg
  filter_upwards [s.threshold hT hw hg] with M hM
  intro ρ hρ B C H m r R n t A p h
  have hr := hN _ (hb.trans hρ)
  exact (p.far hr hM.1 (hM.2 _ _ hr h)).active.2.2

end Size
end Ingress

#print axioms Ingress.Size.threshold
#print axioms Ingress.Size.Trace.far
#print axioms Ingress.Size.exterior
end SixBirdsBH.Singularity.MatchedSource
