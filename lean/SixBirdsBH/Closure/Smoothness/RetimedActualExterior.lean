import SixBirdsBH.Closure.Smoothness.RetimedActualPrices

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

namespace Envelope

/-- All input entries refer to the un-reversed scaled tensor at one
    point. The output reads the sum on each probe, including the
    transverse and joint angular directions. -/
theorem exterior (e : Fin (N+1) → Envelope) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop, let u := fun i => (e i).cost N c k ℓ m (B m)
    ∀ W D γ r Y z t κ : ℝ, 0 < W → 0 ≤ D → 0 ≤ γ → γ ≤ 1 →
      c*W ≤ r → c*(W+D) ≤ z → c*W ≤ t+Y →
      ∀ T : Fin (N+1) → Form, let X := fun i => κ • T i
      (X 0)ᵀ = X 0 → quarterᵀ*X 0*quarter = X 0 →
      Base W D (u 0) (X 0) γ →
      (∀ i : Fin N, let F := X i.succ
                    let b := u i.succ
                    Fᵀ = F ∧ |F 0 0| ≤ b*W ∧ |F 1 1| ≤ b*(W+D) ∧
                    |Sphere.joint F| ≤ b*rate γ W (W+D) ∧
                    (∀ a j, |alAnisotropy F a j| ≤ b*rate γ W (W+D)) ∧
                    sides F 0/W + sides F 1/(W+D) ≤ b^2*W) →
      (let E := block r Y z t-rev nullMetric4D nullMetric4D (κ • ∑ i, T i)
       Positive (kinetic nullMetric4D E (step E γ))) ∧
      ∀ (s : Fin (N+1) → FactorizedCQStep I J) (j : Axis),
        (∑ i, (book W D γ s X j i).stressVal) ≤ c/64 ∧
        ∀ (b : Fin (N+1) → Bool) (ρ : Density (R × I)),
          ∑ i, slotUnconditionedStress (book W D γ s X j i) (b i) ρ.matrix =
            (j.read W D γ (κ • ∑ i, T i) : ℂ) := by
  filter_upwards [sum e hk hc hl hh B ha] with m he
  intro u W D γ r Y z t κ hw hd hg hg' hr hz ht T X hs hq hb hp
  have hh : ∀ i, Bounds W (W+D) (angles γ W D) (u i) (X i) := by
    refine paid hw hd X u (he.1 0) hs hq hb ?_
    intro i
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hp i
    exact relative hw hd (he.1 _) le_rfl h₀ h₁ h₂ h₃ h₄ h₅
  have hsum : (∑ i, X i) = κ • ∑ i, T i := raw_total _ _
  rw [← hsum]
  refine ⟨full hc hw hd hg hg' hr hz ht (scalar_and_tensor hw hd hh .pressure).2 he.2,?_⟩
  intro s j
  exact ⟨(literal hw hd hh he.2 s j).1,fun b ρ => reached X s ρ j b⟩

def background (p C : ℝ) (hC : 0 ≤ C) : Envelope :=
  ⟨.absolute,p,C,0,hC,le_rfl⟩

theorem background_far {j J α : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hj : 0 < j) (hj' : j ≤ J) (hw : α * r ^ (-3-k) ≤ W)
    (hc : 0 < c) (hC : 0 ≤ C) (p B : ℝ) (N : ℕ)
    (hk : |T 0 0| ≤ (C*L ℓ M ^ p / M^2)*r ^ (-3-k))
    (hn : |T 1 1| ≤ (C*L ℓ M ^ p / M^2)*r ^ (-2:ℝ))
    (hp : |Sphere.joint T| ≤ (C*L ℓ M ^ p / M^2)*(r ^ (-3-k) + r ^ (-(5+k)/2))) :
    Base W (J/r^2)
      ((background p (C/min α j) (div_nonneg hC (lt_min hα hj).le)).cost N c k ℓ M B) T 1 := by
  obtain ⟨h0,w,d⟩ := far hr hα hj hj' hw
  have hn' : 0 ≤ C*L ℓ M ^ p / M^2 := by unfold L; positivity
  refine absolute hr h0 w d hn' ?_ hk hn hp
  simp only [cost,raw,background,zero_mul,add_zero]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by unfold share; positivity))
  ring
end Envelope
end Scale
end Source

#print axioms Source.Scale.Envelope.exterior
#print axioms Source.Scale.Envelope.background
#print axioms Source.Scale.Envelope.background_far
end SixBirdsBH.Closure.Smoothness.NarrowStation
