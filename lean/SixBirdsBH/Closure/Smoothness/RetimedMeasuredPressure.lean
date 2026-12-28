import SixBirdsBH.Closure.Smoothness.RetimedUniformReading

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ Ω Y : Type}
    {l : Filter Λ} [NeBot l] {G K c k B ℓ M : ℝ} {e : Fin 8 → Envelope}
variable {d : Cut R C (Trains I J)} {P : Prop} (runner : Run d P)
    (h : HistoryAt Y Ω Λ E l) (y : Y)

namespace Run
include runner

omit [NeBot l] in
theorem compact (g j A : Form) (p q κ : ℝ)
    (law : h.Inside y Unit Unit Unit g j A p q κ c) (w : Ω)
    (ops : Fin 8 → FactorizedCQStep C (Trains I J)) (u v : Fin 4)
    (m n : Fin 8 → Bool) :
    Positive (kinetic g (remainder g j A (h.known w y) κ) p) ∧
    P ∧ Reading d (h.compactSlots y ops g j κ q u v) (c/2)
      (compactRead g j κ q (h.known w y) u v) m n := by
  obtain ⟨hp,hs⟩ := law w (fun _ => observe Unit Unit) u v
  exact ⟨hp,runner (fun i => compactRead g j κ q ((h.model y).terms i) u v)
    _ _ hs ops m n⟩

theorem outside (law : Pieces.ExteriorPoint E Unit Unit Unit e c k ℓ M B)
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
    ∀ (s : Fin 8 → FactorizedCQStep C (Trains I J)) (i : Axis) (m n : Fin 8 → Bool),
      P ∧ Reading d (h.exteriorSlots y s W D γ κ i) (c/64)
        (i.read W D γ (κ • h.known w y)) m n := by
  intro u X hs hq hb hp w
  obtain ⟨hpos,hread⟩ :=
    h.outside y law W D γ r Y₀ z t κ hw hd hg hg' hr hz ht hs hq hb hp w
  refine ⟨hpos,?_⟩
  intro ops i m n
  exact runner (fun j => i.read W D γ (κ • (h.model y).terms j))
    _ _ (hread (fun _ => observe Unit Unit) i) ops m n
end Run

#print axioms Run.compact
#print axioms Run.outside
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
