import SixBirdsBH.Closure.Smoothness.RetimedSlots
import SixBirdsBH.Singularity.MatchedSourceCollar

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

/-- Each component is an actual scalar readout, with its sign.
The compact estimate is made on all rows simultaneously. -/
theorem point {g H : Form} {p : ℝ} (hc : 0 < c)
    (floor : ∀ v, c*dotProduct v v ≤ test (kinetic g H p) v)
    (E : Fin N → Form) (u : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ u i) (h : ∀ i, ∑ j, ∑ k, E i j k ^ 2 ≤ u i ^ 2)
    (hu : ∑ i, u i ≤ c/2)
    (s : Fin N → FactorizedCQStep I J) (j k : Fin 4) :
    Positive (kinetic g (H-∑ i, E i) p) ∧
    (∑ i, (slot (s i) (E i j k)).stressVal) ≤ c/2 ∧
    ∀ (b : Fin N → Bool) (ρ : Density (R × I)),
      ∑ i, slotUnconditionedStress (slot (s i) (E i j k)) (b i) ρ.matrix =
        ((∑ i, E i) j k : ℂ) := by
  refine ⟨compact_pad hc floor ⟨N,E,u,rfl,h,hp,hu⟩,?_,?_⟩
  · apply le_trans _ hu
    apply Finset.sum_le_sum
    intro i _
    change E i j k ≤ u i
    apply le_of_sq_le_sq _ (hp i)
    exact (Finset.single_le_sum (f:=fun a => E i j a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (f:=fun x => ∑ y, E i x y ^ 2)
          (fun x _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (h i))
  intro b ρ
  have he := (retimed_chronological_capture_inverse_replay_and_stress
    (Ref:=R) (Sys:=I) (Comp:=J) [] 0 [] 0
    (fun i => slot (s i) (E i j k)) ρ.matrix ρ.trace_one b b).2.2.1
  rw [he,Matrix.sum_apply,Complex.ofReal_sum]
  rfl
end Source

#print axioms Source.point
end SixBirdsBH.Closure.Smoothness.NarrowStation
