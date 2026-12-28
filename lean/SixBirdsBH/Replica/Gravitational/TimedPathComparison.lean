import SixBirdsBH.Replica.Gravitational.TimedLocalSlope

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

namespace Run

variable {A : Run} {w : World} {n : ℕ} {t H : ℝ}

theorem Live.across (h : A.Live w) (hi : A.q ≤ A.x n w)
    (ht : t ∈ Icc (time n w) (time (n+1) w)) (hH : t ≤ H)
    (hstart : |A.x n w-A.M (time n w) w-A.y (time n w)| + worst A.M H w ≤
      A.pay (worst A.M H w) (time n w)) :
    |A.arc n w t| + worst A.M H w ≤ A.pay (worst A.M H w) t := by
  apply propagate (f := A.arc n w) (f' := A.drift n w) ht.1
    (time_nonneg n w) A.K_pos A.cost_pos.le
  · intro s hs
    exact (A.arc_slope n w ((time_nonneg n w).trans hs.1)).continuousAt.continuousWithinAt
  · intro s hs
    exact (A.arc_slope n w ((time_nonneg n w).trans hs.1)).hasDerivWithinAt
  · rw [A.arc_eq (show time n w ∈ Ico (time n w) (time (n+1) w) from ⟨le_rfl,h.next n⟩)]
    exact hstart
  · intro s hs
    exact h.slope hi ⟨hs.1, hs.2.trans_le ht.2⟩ (hs.2.le.trans hH)

theorem Live.restart (h : A.Live w) (hi : ∀ i < n, A.q ≤ A.x i w) (hH : time n w ≤ H) :
    |A.x n w-A.M (time n w) w-A.y (time n w)| + worst A.M H w ≤
      A.pay (worst A.M H w) (time n w) := by
  induction n with
  | zero =>
    rw [h.origin]
    simp [pay,time]
  | succ n ih =>
    rw [← h.joins (hi n n.lt_succ_self)]
    exact h.across (hi n n.lt_succ_self) ⟨(h.next n).le,le_rfl⟩ hH
      (ih (fun i hlt => hi i (Nat.lt_succ_of_lt hlt)) ((h.next n).le.trans hH))

theorem Live.restore (h : A.Live w) (ht : t ∈ Icc 0 H)
    (hf : |A.x n w-A.M t w-A.y t| + worst A.M H w ≤ A.pay (worst A.M H w) t) :
    |A.x n w-A.y t| ≤ A.pay (worst A.M H w) H := by
  have he := abs_add_le (A.x n w-A.M t w-A.y t) (A.M t w)
  rw [show A.x n w-A.M t w-A.y t+A.M t w = A.x n w-A.y t by ring] at he
  refine he.trans ((add_le_add_right ((h.good H).controls ht) _).trans (hf.trans ?_))
  exact A.pay_mono ((h.good H).range (ht.1.trans ht.2)).1 ht.1 ht.2

theorem Live.endpoint (h : A.Live w) (hi : ∀ i < n, A.q ≤ A.x i w)
    (hH : time n w ≤ H) :
    |A.x n w-A.y (time n w)| ≤ A.pay (worst A.M H w) H :=
  h.restore ⟨time_nonneg _ _,hH⟩ (h.restart hi hH)

theorem Live.inside (h : A.Live w) (hi : ∀ i ≤ n, A.q ≤ A.x i w)
    (ht : t ∈ Ico (time n w) (time (n+1) w)) (hH : t ≤ H) :
    |A.x n w-A.y t| ≤ A.pay (worst A.M H w) H := by
  apply h.restore ⟨(time_nonneg n w).trans ht.1,hH⟩
  rw [← A.arc_eq ht]
  exact h.across (hi n le_rfl) ⟨ht.1,ht.2.le⟩ hH
    (h.restart (fun i hil => hi i hil.le) (ht.1.trans hH))

end Run

#print axioms Run.Live.across
#print axioms Run.Live.restart
#print axioms Run.Live.restore
#print axioms Run.Live.endpoint
#print axioms Run.Live.inside
end SixBirdsBH.Replica.Gravitational.TimedDrops
