import SixBirdsBH.Closure.Smoothness.RetimedTensor
import SixBirdsBH.Closure.Smoothness.RetimedOccupied
import SixBirdsBH.Closure.Smoothness.GuardedRetimedBill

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

/-- The active operation can be any genuine represented CQ step.
Both masks are tested on the same component of the reached tensor. -/
def slot (s : FactorizedCQStep I J) (e : ℝ) : MatchedStressSlot I :=
  ⟨s.m,s.K,s.hK,e⟩

def book (W D γ : ℝ) (s : Fin N → FactorizedCQStep I J) (T : Fin N → Form)
    (j : Axis) (i : Fin N) := slot (s i) (j.read W D γ (T i))

theorem Axis.total (i : Axis) (W D γ : ℝ) (T : Fin N → Form) :
    ∑ k, i.read W D γ (T k) = i.read W D γ (∑ k, T k) := by
  have he : i.raw 0 = 0 := by
    have hh := i.linear 0 0
    rw [add_zero] at hh
    linarith
  have h (S : Finset (Fin N)) : ∑ k ∈ S, i.raw (T k) = i.raw (∑ k ∈ S, T k) := by
    induction S using Finset.induction_on with
    | empty => simp [he]
    | insert k l hk ih => rw [Finset.sum_insert hk,Finset.sum_insert hk,ih,i.linear]
  simp only [Axis.read,← Finset.sum_div,h]

theorem literal {T : Fin N → Form} {u : Fin N → ℝ}
    (hw : 0 < W) (hd : 0 ≤ D)
    (h : ∀ i, Bounds W (W+D) (angles γ W D) (u i) (T i))
    (hcost : ∑ i, u i ≤ c/64)
    (s : Fin N → FactorizedCQStep I J) (j : Axis) :
    (∑ i, (book W D γ s T j i).stressVal) ≤ c/64 ∧
    (∑ i, (book W D γ s T j i).stressVal) = j.read W D γ (∑ i, T i) ∧
    Bounds W (W+D) (angles γ W D) (∑ i, u i)
      (rev nullMetric4D nullMetric4D (∑ i, T i)) := by
  obtain ⟨hp,ht⟩ := scalar_and_tensor hw hd h j
  exact ⟨(Finset.sum_le_sum (fun i _ => le_abs_self (j.read W D γ (T i)))).trans
    (hp.trans hcost),j.total W D γ T,ht⟩

theorem reached (T : Fin N → Form) (s : Fin N → FactorizedCQStep I J)
    (ρ : Density (R × I)) (j : Axis) (b : Fin N → Bool) :
    ∑ i, slotUnconditionedStress (book W D γ s T j i) (b i) ρ.matrix =
      (j.read W D γ (∑ i, T i) : ℂ) := by
  have he := (retimed_chronological_capture_inverse_replay_and_stress
    (Ref:=R) (Sys:=I) (Comp:=J) [] 0 [] 0
    (book W D γ s T j) ρ.matrix ρ.trace_one b b).2.2.1
  rw [he,← j.total]
  simp only [book,slot,Complex.ofReal_sum]
end Source

#print axioms Source.Axis.total
#print axioms Source.literal
#print axioms Source.reached
end SixBirdsBH.Closure.Smoothness.NarrowStation
