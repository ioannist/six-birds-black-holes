import SixBirdsBH.Closure.Smoothness.RetimedCompactTotal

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

namespace Pieces

def ExteriorPoint (E I J R : Type) [AddCommGroup E] [Module ℝ E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (e : Fin 8 → Envelope) (c k ℓ m B : ℝ) : Prop :=
  let u := fun i => share 7 c+(e i).raw k ℓ m B
  ∀ W D γ r Y z t κ : ℝ, 0 < W → 0 ≤ D → 0 ≤ γ → γ ≤ 1 →
    c*W ≤ r → c*(W+D) ≤ z → c*W ≤ t+Y →
    ∀ a : Pieces E, let X := fun i => κ • a.terms i
    (X 0)ᵀ = X 0 → quarterᵀ*X 0*quarter = X 0 →
    Base W D (u 0) (X 0) γ →
    (∀ i : Fin 7, let F := X i.succ
                  let b := u i.succ
                  Fᵀ = F ∧ |F 0 0| ≤ b*W ∧ |F 1 1| ≤ b*(W+D) ∧
                  |Sphere.joint F| ≤ b*rate γ W (W+D) ∧
                  (∀ a j, |alAnisotropy F a j| ≤ b*rate γ W (W+D)) ∧
                  sides F 0/W + sides F 1/(W+D) ≤ b^2*W) →
    (let T := block r Y z t-rev nullMetric4D nullMetric4D (κ • a.measured)
     Positive (kinetic nullMetric4D T (step T γ))) ∧
    ∀ (s : Fin 8 → FactorizedCQStep I J) (j : Axis),
      (∑ i, (book W D γ s X j i).stressVal) ≤ c/64 ∧
      ∀ (b : Fin 8 → Bool) (ρ : Density (R × I)),
        ∑ i, slotUnconditionedStress (book W D γ s X j i) (b i) ρ.matrix =
          (j.read W D γ (κ • a.measured) : ℂ)

theorem exterior_point {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : Fin 8 → Envelope) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ)) :
    ∀ᶠ m in atTop, ExteriorPoint E I J R e c k ℓ m (B m) := by
  filter_upwards [Envelope.exterior (N:=7) (I:=I) (J:=J) (R:=R) e hk hc hl hh B ha] with m he
  unfold ExteriorPoint
  intro u W D γ r Y z t κ hw hd hg hg' hr hz ht a X hs hq hb hp
  have hh := he W D γ r Y z t κ hw hd hg hg' hr hz ht a.terms hs hq hb hp
  rw [a.total] at hh
  exact hh
end Pieces
end Scale
end Source

#print axioms Source.Scale.Pieces.ExteriorPoint
#print axioms Source.Scale.Pieces.exterior_point
end SixBirdsBH.Closure.Smoothness.NarrowStation
