import SixBirdsBH.Singularity.FormationInstalled
import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
open SixBirdsBH.Closure.Smoothness.UnifiedFourD

def Arrived (p : Plant) (c K : ℝ) : Prop :=
  ∃ d u, p.Hit c K d u ∧
    HasJordanFormationTrappedBand (99/50) (101/50) p.mark (p.B (p.mark,u p.mark)) p.B (p.C d) u ∧
    (∃ F, p.Installed d u F) ∧
    ∀ F, p.Installed d u F → jordanArealRadius (u p.mark) (F p.mark) = 2 ∧
      ∀ κ > 0, ∃ pad > 0, ∀ v, dist v p.mark < pad → p.Strip d u F v ∧
        1-κ*(Real.sqrt (6*(1-F v)/κ))^2/6 = F v

theorem original {p : Plant} {c K : ℝ} (s : Stock p) (b : Blend p)
    (f : Family p) (g : Front p) (a : Pad p) (j : Chart p) (h : s.Ready f c K) :
    p.Arrived c K := by
  obtain ⟨d,u,w⟩ := hit s b f g a j h
  refine ⟨d,u,w,?_,w.exists_mean j,fun F hF => ⟨(w.initial hF).2,
    fun _ hk => w.realized j hF hk⟩⟩
  have ha := j.on_ray w.track (Ioo_subset_Icc_self w.band)
  refine forming_joint_plateau (by norm_num) j.B (j.C d) (j.continuous_D d)
    w.track.2.1.continuous.continuousAt w.band w.deficit ha.1 ha.2 ?_
    (fun t _ hr => j.derivative_D d t hr)
  intro x hx
  obtain ⟨hb,hc,z,hz,hz'⟩ := w.reserve x hx
  rw [← hz'.unique (j.derivative_D d p.mark hx)]
  exact ⟨hb,hc,by linarith⟩

/-- All fixed comparison constants precede a. The lapse, pulse
and splice can be chosen afterwards within these uniform bounds.
There is just one final ray for the two returns. -/
theorem formation {d₁ d₂ L l b total stock J : ℝ} (hw : d₁ < d₂) (hb : 0 < b)
    (hs : 0 < stock) :
    ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∀ (p : Plant) (s : Stock p) (_ : Blend p) (f : Family p) (_ : Front p)
      (_ : Pad p) (_ : Chart p),
      s.d₁ = d₁ → s.d₂ = d₂ → p.L = L → p.l = l → (p.b:ℝ) = b →
      p.total = total → p.stock = stock → (f.J:ℝ) = J → p.a = ρ → p.Arrived c K := by
  obtain ⟨c,K,hc,ho,hb',h⟩ := choose (D:=2*L^2) (L:=L) (l:=l) (total:=total)
    (J:=J) hw hb (show (0:ℝ) < 1/4 by norm_num) hs
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [h] with ρ hρ
  intro p s q f g a j e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  refine original s q f g a j ⟨hc,ho,?_,?_⟩
  · rwa [e₅,e₂,e₁]
  · rwa [e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉]

end Plant

#print axioms Plant.original
#print axioms Plant.formation
end SixBirdsBH.Singularity.Formation
