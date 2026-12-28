import SixBirdsBH.Closure.Smoothness.RetimedInteriorWitness

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ Ω Y : Type}
    {l : Filter Λ} [NeBot l] {G K c k B ℓ M : ℝ} {e : Fin 8 → Envelope}

namespace HistoryAt
variable (h : HistoryAt Y Ω Λ E l) (y : Y)

def exteriorSlots (s : Fin 8 → FactorizedCQStep I J) (W D γ κ : ℝ) (i : Axis) :=
  book W D γ s (fun b => κ • (h.model y).terms b) i

theorem outside (law : Pieces.ExteriorPoint E I J R e c k ℓ M B)
    (W D γ r Y₀ z t κ : ℝ) (hw : 0 < W) (hd : 0 ≤ D)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hr : c*W ≤ r) (hz : c*(W+D) ≤ z)
    (ht : c*W ≤ t+Y₀) :
    let u := fun i => share 7 c+(e i).raw k ℓ M B
    let X := fun i => κ • (h.model y).terms i
    (X 0)ᵀ = X 0 → quarterᵀ*X 0*quarter = X 0 →
    Base W D (u 0) (X 0) γ →
    (∀ i : Fin 7, let F := X i.succ
                  let b := u i.succ
                  Fᵀ = F ∧ |F 0 0| ≤ b*W ∧ |F 1 1| ≤ b*(W+D) ∧
                  |Sphere.joint F| ≤ b*rate γ W (W+D) ∧
                  (∀ a j, |alAnisotropy F a j| ≤ b*rate γ W (W+D)) ∧
                  sides F 0/W + sides F 1/(W+D) ≤ b^2*W) →
    ∀ w : Ω,
    (let T := block r Y₀ z t-rev nullMetric4D nullMetric4D (κ • h.known w y)
     Positive (kinetic nullMetric4D T (step T γ))) ∧
    ∀ (s : Fin 8 → FactorizedCQStep I J) (i : Axis),
      Observed R (h.exteriorSlots y s W D γ κ i) (c/64)
        (i.read W D γ (κ • h.known w y)) := by
  intro u X hs hq hb hp w
  rw [h.identify]
  exact law W D γ r Y₀ z t κ hw hd hg hg' hr hz ht (h.model y) hs hq hb hp
end HistoryAt
end Live
end Source

#print axioms Source.Live.HistoryAt.exteriorSlots
#print axioms Source.Live.HistoryAt.outside
end SixBirdsBH.Closure.Smoothness.NarrowStation
