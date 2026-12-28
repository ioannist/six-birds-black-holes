import SixBirdsBH.Closure.Smoothness.RetimedSlots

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
open scoped Topology
variable {W D M a c γ : ℝ} {T : Form} {N : ℕ}

open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]

/-- Select the scale before the spacetime point or the mask.
The limits a may include the fixed aftercare allocations. -/
theorem cofinal {κ : Type*} {l : Filter κ}
    (hc : 0 < c) (u : Fin (N+1) → κ → ℝ) (a : Fin (N+1) → ℝ)
    (hu : ∀ i, Tendsto (u i) l (𝓝 (a i))) (ha : ∑ i, a i < c/64) :
    ∀ᶠ m in l, ∀ W D γ r Y z t : ℝ, 0 < W → 0 ≤ D → 0 ≤ γ → γ ≤ 1 →
      c*W ≤ r → c*(W+D) ≤ z → c*W ≤ t+Y →
      ∀ T : Fin (N+1) → Form, 0 ≤ u 0 m → (T 0)ᵀ = T 0 → quarterᵀ*T 0*quarter = T 0 →
      Base W D (u 0 m) (T 0) γ →
      (∀ i : Fin N, Relative W (W+D) (angles γ W D) (u i.succ m) (T i.succ)) →
      (let E := block r Y z t-rev nullMetric4D nullMetric4D (∑ i, T i)
       Positive (kinetic nullMetric4D E (step E γ))) ∧
      ∀ (s : Fin (N+1) → FactorizedCQStep I J) (j : Axis),
        (∑ i, (book W D γ s T j i).stressVal) ≤ c/64 ∧
        ∀ (b : Fin (N+1) → Bool) (ρ : Density (R × I)),
          ∑ i, slotUnconditionedStress (book W D γ s T j i) (b i) ρ.matrix =
            (j.read W D γ (∑ i, T i) : ℂ) := by
  filter_upwards [late hu ha] with m hm
  intro W D γ r Y z t hw hd hg hg' hr hz ht T h₀ hs hq hb hp
  have hh := paid hw hd T (fun i => u i m) h₀ hs hq hb hp
  refine ⟨full hc hw hd hg hg' hr hz ht (scalar_and_tensor hw hd hh .pressure).2 hm,?_⟩
  intro s j
  exact ⟨(literal hw hd hh hm s j).1,fun b ρ => reached T s ρ j b⟩
end Source

#print axioms Source.cofinal
end SixBirdsBH.Closure.Smoothness.NarrowStation
