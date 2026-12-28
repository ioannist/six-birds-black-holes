import SixBirdsBH.Closure.Smoothness.RetimedScaleBill
import SixBirdsBH.Closure.Smoothness.RetimedScaleExterior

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

/-- Both consumers take the same scale before choosing any point,
    coframe component, state, active mask or field setting. -/
theorem simultaneous (hc : 0 < c) (hl : 0 < ℓ) (hh : 0 < H) (B : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 < B m ∧ m/B m ≤ H*(m/ℓ)^(1/3:ℝ))
    (q : Fin (N+1) → Charge) :
    ∀ᶠ m in atTop, let u := fun i => (q i).price N c ℓ (fun t => t/B t) m
    (∑ i, u i) ≤ c/64 ∧
    (∀ W D γ r Y z t : ℝ, 0 < W → 0 ≤ D → 0 ≤ γ → γ ≤ 1 →
      c*W ≤ r → c*(W+D) ≤ z → c*W ≤ t+Y →
      ∀ T : Fin (N+1) → Form, (T 0)ᵀ = T 0 → quarterᵀ*T 0*quarter = T 0 →
      Base W D (u 0) (T 0) γ →
      (∀ i : Fin N, Relative W (W+D) (angles γ W D) (u i.succ) (T i.succ)) →
      (let E := block r Y z t-rev nullMetric4D nullMetric4D (∑ i, T i)
       Positive (kinetic nullMetric4D E (step E γ))) ∧
      ∀ (s : Fin (N+1) → FactorizedCQStep I J) (j : Axis),
        (∑ i, (book W D γ s T j i).stressVal) ≤ c/64 ∧
        ∀ (b : Fin (N+1) → Bool) (ρ : Density (R × I)),
          ∑ i, slotUnconditionedStress (book W D γ s T j i) (b i) ρ.matrix =
            (j.read W D γ (∑ i, T i) : ℂ)) ∧
    (∀ (g A : Form) (p : ℝ), (∀ v, c*dotProduct v v ≤ test (kinetic g A p) v) →
      ∀ T : Fin (N+1) → Form, (∀ i, ∑ j, ∑ k, T i j k ^ 2 ≤ u i ^ 2) →
      ∀ (s : Fin (N+1) → FactorizedCQStep I J) (j k : Fin 4),
        Positive (kinetic g (A-∑ i, T i) p) ∧
        (∑ i, (slot (s i) (T i j k)).stressVal) ≤ c/2 ∧
        ∀ (b : Fin (N+1) → Bool) (ρ : Density (R × I)),
          ∑ i, slotUnconditionedStress (slot (s i) (T i j k)) (b i) ρ.matrix =
            ((∑ i, T i) j k : ℂ)) := by
  let h := fun t => t / B t
  let v := fun i => (q i).price N c ℓ h
  obtain ⟨hb,hw⟩ := width hl hh B ha
  have ht : ∀ i, Tendsto (v i) atTop (𝓝 (share N c)) :=
    fun i => (q i).limit c N hl hb h hw
  have hy := shares hc N
  have hs := cofinal (I:=I) (J:=J) (R:=R) hc v (fun _ => share N c) ht hy
  filter_upwards [hs,late ht hy,hw,eventually_gt_atTop 0] with m he hm hm' hp
  have hn : ∀ i, 0 ≤ v i m := fun i => (q i).positive N ℓ hc h hp hm'.1
  refine ⟨hm,?_,?_⟩
  · intro W D γ r Y z t hw hd hg hg' hr hz ht T
    exact he W D γ r Y z t hw hd hg hg' hr hz ht T (hn 0)
  · intro g A p hf T hu s j k
    exact point (R:=R) hc hf T (fun i => v i m) hn hu
      (hm.trans (by linarith)) s j k
end Scale
end Source

#print axioms Source.Scale.simultaneous
end SixBirdsBH.Closure.Smoothness.NarrowStation
