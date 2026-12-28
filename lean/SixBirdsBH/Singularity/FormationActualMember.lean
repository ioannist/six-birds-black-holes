import SixBirdsBH.Singularity.FormationActualStock

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
open SixBirdsBH.Singularity.MatchedSource.Weyl
open SixBirdsBH.Singularity.MatchedSource.Weyl.Radial

namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)

theorem matched {p : Calendar} (s : Splice p t) {b Λ : ℝ} (hb : r ≤ b)
    (hr : 4 ≤ r) (hl : 1 < Λ) (hs : s.χ = switch b Λ)
    (he : e.y t = offset s (e.ζ*μ) f.s.k b) :
    e.B (t,r) = Radial.B (s.f (e.ζ*μ) f.s.k) r := by
  rw [s.inner_lapse f.s.slow.1 hr hb hl hs]
  simp only [Held.B,he,f.s.due_far hr,Radial.integral,lapse]
  rw [Real.exp_sub]
  congr 2
  rw [show -(1+f.s.k) = -f.s.k-1 by ring]
  ring

end Held

namespace FrontData
variable (f : FrontData)

/-- Use the very clock of the incoming branch. -/
theorem calendar {v₀ v₁ ℓ D : ℝ} (hl : 0 < ℓ) (hd : 0 < D)
    (hs : v₀ ≤ f.S-4) (hv : f.S+9 ≤ v₁) :
    ∃ p : Calendar, p.H = f.H.rate ∧ p.v₀ = v₀ ∧ p.v₁ = v₁ ∧
      p.ℓ = ℓ ∧ p.D = D ∧ p.edge < f.S :=
  Calendar.install hl hd (by linarith : v₀ < f.S) (by linarith)
    f.H.regular f.H.sign (fun z hz => by_contra fun hh => (f.H.span hh).1.not_ge hz)

def Physical (p : Calendar) (a b Λ : ℝ) (y : ℝ → ℝ) : Prop :=
  Continuous y ∧ ∀ t ∈ Icc (f.S-4) (f.S+9), ∃ s : Splice p t,
    s.χ = switch b Λ ∧ y t = offset s a f.s.k b

/-- Only geometric data on the spacetime chart and freely chosen
pulse parameters enter the consumer. No supplied lapse bound. -/
theorem installed : ∀ᶠ μ in 𝓝[>] (0:ℝ),
    ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ p : Calendar, p.v₀ ≤ f.S → p.H = f.H.rate →
      ∀ ζ A : ℝ, 0 < ζ → ζ ≤ 1 → 32*ζ ≤ A →
      ∀ h : Pulse f.S (f.S+9), ∀ᶠ b in atTop, ∀ Λ > 1, ∀ y, f.Physical p (ζ*μ) b Λ y →
        ∃ e : Held f μ, e.ζ = ζ ∧ e.U = 4*ζ/A ∧ e.h = h ∧ e.y = y ∧
        (∀ w : Calendar.Seed, 4*ζ/A = w.U → ∀ t,
          f.H.value t = p.prim p.H t ∧ e.remain t = p.remaining w h.rate t) ∧
        (∀ t ∈ Icc (f.S-4) (f.S+9), ∃ s : Splice p t, s.χ = switch b Λ ∧
          ∀ r ∈ Icc (4:ℝ) b, e.B (t,r) = Radial.B (s.f (ζ*μ) f.s.k) r) ∧
        (e.plant a).Arrived c K := by
  filter_upwards [f.member,self_mem_nhdsWithin] with μ hm hμ
  obtain ⟨c,K,hc,ho,hr⟩ := hm
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [hr] with a ha
  intro p hp hg ζ A hz h₁ hA h
  have hu : 0 < A := by linarith
  have hU : 4*ζ/A ∈ Icc (0:ℝ) (1/8) := ⟨by positivity,(div_le_iff₀ hu).mpr (by linarith)⟩
  have hn := mul_pos hz (show 0 < μ from hμ)
  have he := half_pos (mul_pos hn f.s.beyond)
  filter_upwards [offset_small p hn f.s.slow he] with b hb
  intro Λ hΛ y hy
  let e : Held f μ := ⟨ζ,4*ζ/A,⟨hz,h₁⟩,hU,h,y,hy.1,by
    intro t ht
    obtain ⟨s,_,hs⟩ := hy.2 t ht
    rw [hs]
    exact hb t s⟩
  refine ⟨e,rfl,rfl,rfl,rfl,fun w hw t => e.agreement hp hg w hw t,?_,ha e⟩
  intro t ht
  obtain ⟨s,hs,hh⟩ := hy.2 t ht
  exact ⟨s,hs,fun _ hr => e.matched s hr.2 hr.1 hΛ hs hh⟩

end FrontData

end Source
end Plant

#print axioms Plant.Source.Held.matched
#print axioms Plant.Source.FrontData.calendar
#print axioms Plant.Source.FrontData.installed
end SixBirdsBH.Singularity.Formation
